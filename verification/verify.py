"""Run the project's checks, record the evidence, and write a results page.

    python3 -B verification/verify.py list
    python3 -B verification/verify.py run resolution      one check, or several
    python3 -B verification/verify.py run all             whatever has not passed yet
    python3 -B verification/verify.py stopped <check> "why"  you ended it yourself
    python3 -B verification/verify.py report              rebuild the local page
    python3 -B verification/verify.py publish             redacted copy to share

Python 3.11+ on macOS or Linux, standard library only. Everything is written
below verification/runs, which Git ignores. See verification/README.md.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime
import getpass
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import time

import page

GB = 1e9
# The comparator exports these besides the theorems and axioms, in this order
# (Lake/CLI/Check.lean: builtinTargets, primitiveTargets).
QUOT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]
PRIMITIVES = [*("Nat." + n for n in ("add sub mul pow gcd div mod beq ble land lor xor "
                                      "shiftLeft shiftRight").split()),
              "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
              "Char", "optParam", "autoParam", "semiOutParam", "outParam"]
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»']+)", re.M)
BUILT = re.compile(r"^\S+ \[\d+/\d+\] Built (\S+?)(?::\S+)?(?: \(([^)]*)\))?\s*$")
PROBLEM = re.compile(r"^(error:|✖)")
UNITS = {"ms": 1e-3, "s": 1, "m": 60, "h": 3600}


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def write(path, text):
    """Replace a file in one step, so that a reader never sees half of it."""
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text)
    tmp.replace(path)


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def output(*cmd, cwd=None):
    try:
        return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=60).stdout.strip()
    except (OSError, subprocess.TimeoutExpired):
        return ""


def seconds(text):
    return sum(float(n) * UNITS[u] for n, u in re.findall(r"([\d.]+)(ms|s|m|h)", text or ""))


class Project:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.dir = self.root / "verification"
        self.runs = self.dir / "runs"
        self.runs.mkdir(parents=True, exist_ok=True)
        self.config = json.loads((self.dir / "checks.json").read_text())
        self.checks = {c["id"]: c for c in self.config["checks"]}

    # ---- What is being checked

    def fingerprint(self):
        """Identify the sources. Documentation and this folder cannot affect a proof."""
        files = output("git", "ls-files", "-co", "--exclude-standard", cwd=self.root).splitlines()
        h = hashlib.sha256()
        for name in sorted(files):
            path = self.root / name
            if name.startswith("verification/") or name.endswith(".md"):
                continue
            if path.is_symlink():  # Links into a submodule lead nowhere until it is downloaded.
                h.update(f"{name}\0-> {os.readlink(path)}\n".encode())
            elif path.is_file():
                h.update(f"{name}\0{sha256(path)}\n".encode())
        for sub in self.config.get("submodules", []):
            # The pinned commit counts, whether or not it has been downloaded yet.
            pin = output("git", "ls-files", "--stage", "--", sub, cwd=self.root).split()
            h.update(f"{sub}\0{pin[1] if len(pin) > 1 else ''}\n".encode())
        return h.hexdigest()

    def submodule_problem(self):
        for sub in self.config.get("submodules", []):
            path = self.root / sub
            pin = output("git", "ls-files", "--stage", "--", sub, cwd=self.root).split()
            if not (path / ".git").exists():
                return f"{sub} is not downloaded. Run the download check first."
            if output("git", "rev-parse", "HEAD", cwd=path) != pin[1]:
                return f"{sub} is not at the pinned commit."
            if output("git", "status", "--porcelain", cwd=path):
                return f"{sub} has local changes."

    def environment(self):
        if sys.platform == "darwin":
            cpu = output("sysctl", "-n", "machdep.cpu.brand_string")
        else:
            info = Path("/proc/cpuinfo")
            m = re.search(r"model name\s*: (.*)", info.read_text()) if info.exists() else None
            cpu = m[1] if m else platform.machine()
        return {"cpu": cpu, "cores": os.cpu_count(),
                "memory_gb": round(os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") / 2**30),
                "os": f"{platform.system()} {platform.release()} {platform.machine()}",
                # Not through "lake env", which would download Mathlib if it is missing.
                "lean": output("lean", "--version", cwd=self.root),
                "commit": output("git", "rev-parse", "HEAD", cwd=self.root),
                "uncommitted_changes": bool(output("git", "status", "--porcelain", "--ignore-submodules=all",
                                                   "--", ".", ":!verification", cwd=self.root))}

    # ---- Which modules a target needs

    def locate(self, module):
        for source in self.config["sources"]:
            prefix = source["prefix"]
            if not prefix or module == prefix or module.startswith(prefix + "."):
                rel = module.replace(".", "/")
                for d in source["dirs"]:
                    path = self.root / d / (rel + ".lean")
                    if path.is_file():
                        return path, self.root / source["build"] / "lib/lean" / rel
                return None

    def closure(self, targets):
        """Map every project module the targets import to its source size and output stem."""
        def read(module):
            found = self.locate(module)
            if not found:
                return module, None, []
            text = found[0].read_text(errors="replace")
            return module, (len(text), found[1]), IMPORT.findall(text)
        modules, seen, todo = {}, set(targets), list(targets)
        with ThreadPoolExecutor(16) as pool:
            while todo:
                level, todo = pool.map(read, todo), []
                for module, info, imports in level:
                    if info:
                        modules[module] = info
                        new = set(imports) - seen
                        seen |= new
                        todo += new
        return modules

    # ---- Past results

    def attempts(self, check_id):
        found = []
        for path in (self.runs / check_id).glob("*/record.json"):
            record = json.loads(path.read_text())
            record["dir"] = path.parent
            note = path.parent / "stopped.json"
            record["stopped_because"] = json.loads(note.read_text())["reason"] if note.is_file() else None
            found.append(record)
        return sorted(found, key=lambda r: int(r["dir"].name))

    def results(self):
        """The latest attempt of each check, or a note that there is none."""
        current, rows = self.fingerprint(), []
        for check in self.config["checks"]:
            source = check.get("part_of", check["id"])
            attempts = self.attempts(source)
            row = {"check": check, "source": source, "state": "not run", "record": None, "seconds": 0, "sessions": 0}
            if attempts:
                last = attempts[-1]
                same = [a for a in attempts if a["fingerprint"] == last["fingerprint"]]
                # A resumed build takes the time of all its sessions.
                if check["kind"] != "build":
                    same = [last]
                state, detail = last["state"], last["detail"]
                if check["kind"] in ("compare", "kernel"):
                    state, detail = comparison_part(check["kind"], last)
                elif state == "pass":
                    detail = check.get("detail", detail)
                if state == "fail" and last["stopped_because"] and check["kind"] != "compare":
                    state, detail = "stopped", last["stopped_because"]  # Never turns into a pass.
                if state == "not run":  # The comparator ended before it got to this part.
                    rows.append(row)
                    continue
                row.update(record=last, sessions=len(same), seconds=sum(a["seconds"] for a in same),
                           peak=max(a["peak_process_bytes"] for a in same), detail=detail,
                           # Sampling can miss a short process, but the total is never below the largest one.
                           total=max(max(a["peak_sampled_sum_bytes"], a["peak_process_bytes"]) for a in same),
                           state=state if last["fingerprint"] == current else "outdated")
            rows.append(row)
        return rows

    def level(self, rows):
        passed = {r["check"]["id"] for r in rows if r["state"] == "pass"}
        for level in self.config["levels"]:
            if passed >= set(level["needs"]):
                return level
        return {"label": "Not verified yet", "summary": ""}


# ---- Watching a process

def processes():
    """Each process's parent, resident bytes and command line."""
    table = {}
    for line in output("ps", "-Aww", "-o", "pid=,ppid=,rss=,command=").splitlines():
        parts = line.split(None, 3)
        if len(parts) == 4:
            table[int(parts[0])] = (int(parts[1]), int(parts[2]) * 1024, parts[3])
    return table


def descendants(root, table):
    children = {}
    for pid, (parent, _, _) in table.items():
        children.setdefault(parent, []).append(pid)
    found, todo = [], [root]
    while todo:
        pid = todo.pop()
        if pid in table:
            found.append(pid)
        todo += children.get(pid, [])
    return found


def free_memory():
    """Bytes the system can still hand out, counting reclaimable file caches."""
    if sys.platform == "darwin":
        text = output("vm_stat")
        size = int(re.search(r"page size of (\d+)", text)[1])
        # Free pages and file-backed ones, which hold compiled Lean files.
        pages = re.findall(r"(?:Pages free|File-backed pages|Pages purgeable):\s+(\d+)", text)
        return size * sum(map(int, pages))
    return int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) * 1024


def clean_setups(root, build_dirs, age=30):
    """Delete Lake's setup files of finished modules. Lake writes them again if needed.

    They hold the full list of transitive imports, several MB for each module of
    a large library. Only a module whose outputs are newer than its setup counts
    as finished. Returns the number of bytes freed.
    """
    freed, cutoff = 0, time.time() - age
    for build in build_dirs:
        ir, lib = root / build / "ir", root / build / "lib/lean"
        for folder, dirs, files in os.walk(ir, followlinks=False):
            for name in files:
                if not name.endswith(".setup.json"):
                    continue
                setup = Path(folder) / name
                stem = lib / setup.relative_to(ir).parent / name.removesuffix(".setup.json")
                try:
                    info = setup.lstat()
                    made = [Path(f"{stem}{ext}").lstat().st_mtime for ext in (".olean", ".trace")]
                    if all(info.st_mtime <= t <= cutoff for t in made):
                        setup.unlink()
                        freed += info.st_size
                except FileNotFoundError:
                    pass
    return freed


def sandbox(project, cmd, scratch):
    """On macOS, forbid network access, writes outside the project, and reading keys."""
    if sys.platform != "darwin" or not shutil.which("sandbox-exec"):
        return cmd
    home = Path.home()
    allowed = " ".join(f'(subpath {json.dumps(str(p))})' for p in (project.root, scratch))
    secret = " ".join(f'(subpath {json.dumps(str(home / p))})'
                      for p in (".ssh", ".aws", ".azure", ".gnupg", ".config/gh", "Library/Keychains"))
    return ["sandbox-exec", "-p",
            "(version 1)(allow default)(deny network*)(deny file-write*)"
            f'(allow file-write* {allowed} (literal "/dev/null") (literal "/dev/tty"))'
            f"(deny file-read* {secret})", *cmd]


class Watch:
    """Run one command, sampling progress and resources until it ends."""

    def __init__(self, project, options, folder, modules=None, stdout=None):
        self.project, self.options, self.folder = project, options, folder
        self.modules, self.stdout = modules or {}, stdout
        self.log = folder / "log.txt"
        self.module_time, self.module_memory, self.problems = {}, {}, []
        self.peak_total = self.peak_process = self.freed = 0
        self.lowest_free = None
        self.partial = b""
        self.stop_reason = None
        self.samples = []
        # Modules compiled earlier. Lake decides whether they are still valid.
        self.done = {m for m, (_, out) in self.modules.items()
                     if Path(f"{out}.olean").is_file() and Path(f"{out}.trace").is_file()}
        self.earlier = len(self.done)
        self.by_source = {}
        for m in self.modules:
            # Lake may name the same file through a link.
            self.by_source[os.path.realpath(project.locate(m)[0])] = m
        self.total_size = sum(size for size, _ in self.modules.values())
        self.start_size = self.size_done()

    def size_done(self):
        return sum(self.modules[m][0] for m in self.done if m in self.modules)

    def read_log(self, stream):
        *lines, self.partial = (self.partial + stream.read()).split(b"\n")
        for line in lines:
            line = line.decode(errors="replace")
            if m := BUILT.match(line):
                self.done.add(m[1])
                self.module_time[m[1]] = seconds(m[2])
            elif PROBLEM.match(line) and len(self.problems) < 50:
                self.problems.append(line.strip()[:300])

    def sample(self, pid, started):
        table = processes()
        family = descendants(pid, table)
        total = sum(table[p][1] for p in family)
        largest = max((table[p][1] for p in family), default=0)
        self.peak_total = max(self.peak_total, total)
        self.peak_process = max(self.peak_process, largest)
        for p in family:
            # Lake runs "/path/to/lean /path/to/Module.lean -o ...". Paths may contain spaces.
            if m := re.match(r"/.*? (/.*?\.lean) ", table[p][2]):
                module = self.by_source.get(os.path.realpath(m[1]))
                if module:
                    self.module_memory[module] = max(self.module_memory.get(module, 0), table[p][1])
        free, disk = free_memory(), shutil.disk_usage(self.project.root).free
        self.lowest_free = min(free, self.lowest_free or free)
        point = {"t": round(time.time() - started, 1), "done": len(self.done & self.modules.keys()),
                 "size": self.size_done(), "total_rss": total, "largest_rss": largest,
                 "free_memory": free, "free_disk": disk}
        if disk < self.options.min_disk * GB:
            self.stop_reason = f"Stopped: free disk space fell below {self.options.min_disk:g} GB."
        elif free < self.options.min_memory * GB:
            self.stop_reason = f"Stopped: free memory fell below {self.options.min_memory:g} GB."
        return point

    def status(self, check, started):
        elapsed = time.time() - started
        built = self.size_done() - self.start_size
        left = None
        # Source size stands in for compile time. Too early, the guess is worthless.
        if elapsed > self.options.eta_after and built > 0:
            left = (self.total_size - self.size_done()) * elapsed / built
        return {"check": check, "updated": now(), "elapsed": elapsed, "seconds_left": left,
                "modules": len(self.modules), "done": len(self.done & self.modules.keys()),
                "size_fraction": self.size_done() / self.total_size if self.total_size else None,
                "samples": self.samples, "problems": self.problems[:10], "freed_bytes": self.freed,
                "slowest": sorted(self.module_time.items(), key=lambda x: -x[1])[:10],
                "largest": sorted(self.module_memory.items(), key=lambda x: -x[1])[:10]}

    def run(self, check, cmd):
        env = dict(os.environ, LEAN_NUM_THREADS=str(self.options.threads))
        # The checkers ship with Lean but elan does not put them on the path.
        toolchain = output("lean", "--print-prefix", cwd=self.project.root)
        if not toolchain:
            raise SystemExit("Lean is not available. Install elan first.")
        env["PATH"] = f"{toolchain}/bin:{env['PATH']}"
        scratch = Path(tempfile.mkdtemp(prefix="verify-")).resolve()
        env["TMPDIR"] = str(scratch)
        if not check.get("network"):
            cmd = sandbox(self.project, cmd, scratch)
        started, stopping, killed = time.time(), None, False
        next_sample = next_clean = 0
        with open(self.log, "wb") as log, open(self.log, "rb") as tail, \
                open(self.stdout or os.devnull, "wb") as out, \
                open(self.folder / "samples.jsonl", "w") as samples:
            proc = subprocess.Popen(cmd, cwd=self.project.root, env=env, stdin=subprocess.DEVNULL,
                                    stdout=out if self.stdout else log, stderr=log, start_new_session=True)
            try:
                while True:
                    pid, code, usage = os.wait4(proc.pid, os.WNOHANG)
                    self.read_log(tail)
                    if pid:
                        break
                    if time.time() >= next_sample:
                        next_sample = time.time() + self.options.interval
                        point = self.sample(proc.pid, started)
                        samples.write(json.dumps(point) + "\n")
                        samples.flush()
                        self.samples.append(point)
                        if len(self.samples) > 600:  # The page needs the shape, the file has it all.
                            self.samples = self.samples[::2]
                        page.live(self.project, self.status(check, started))
                    if self.modules and time.time() >= next_clean:
                        self.freed += clean_setups(self.project.root, self.project.config["build_dirs"])
                        next_clean = time.time() + 60
                    if self.stop_reason and not stopping:
                        stopping = time.time()
                        os.killpg(proc.pid, signal.SIGTERM)
                    elif stopping and not killed and time.time() > stopping + 20:
                        killed = True
                        os.killpg(proc.pid, signal.SIGKILL)
                    time.sleep(min(0.2, self.options.interval))
            except BaseException:
                self.stop_reason = "Interrupted."
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                    _, code, usage = os.wait4(proc.pid, 0)
                except (ProcessLookupError, ChildProcessError):
                    raise SystemExit(self.stop_reason)
            proc.returncode = os.waitstatus_to_exitcode(code)
        shutil.rmtree(scratch, ignore_errors=True)
        if self.modules:
            self.freed += clean_setups(self.project.root, self.project.config["build_dirs"], age=0)
        # The kernel's own record covers every process that ended, with no sampling gaps.
        exact = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
        self.peak_process = max(self.peak_process, exact)
        self.elapsed = time.time() - started
        return proc.returncode


# ---- The kinds of check. Each returns (passed, one line for the results table).

def comparison_part(kind, record):
    """One comparator run answers two questions. Lean's kernel only starts once the statements match."""
    try:
        report = json.loads((record["dir"] / "report.json").read_text())["report"]
    except (OSError, ValueError):
        return record["state"], record["detail"]
    if kind == "compare":
        ok = all(report[k]["judgement"] == "success" for k in ("compare_statements", "check_axioms"))
        return ("pass", "The statements are identical and no other axioms are used.") if ok else ("fail", record["detail"])
    results = [r["judgement"] for r in report["kernel_reports"].values() if r["judgement"] != "skipped"]
    if not results:
        return "not run", ""
    if all(r == "success" for r in results):
        return "pass", "Lean's kernel accepts every declaration in the exported proof."
    return "fail", "Lean's kernel did not accept the exported proof."


def comparator_report(watch, folder):
    try:
        report = json.loads((folder / "report.json").read_text())
    except (OSError, ValueError):
        return False, "The comparator produced no report. See the log.", {}
    kernels = {k: v["judgement"] for k, v in report["report"]["kernel_reports"].items()}
    accepted = (report["judgement"] == "accepted" and "success" in kernels.values()
                and report["report"]["compare_statements"]["judgement"] == "success"
                and report["report"]["check_axioms"]["judgement"] == "success")
    names = ", ".join(k for k, v in kernels.items() if v == "success") or "none"
    return accepted, f"Judgement: {report['judgement']}. Accepting kernels: {names}.", report


def perform(project, options, check, folder):
    kind, runs = check["kind"], project.runs
    extra = {}
    if kind == "build":
        modules = project.closure(check["targets"])
        if not modules:
            raise SystemExit(f"No source files found for {check['targets']}.")
        watch = Watch(project, options, folder, modules)
        code = watch.run(check, ["lake", "build", *check["targets"]])
        built = len(watch.module_time)
        detail = (f"{len(modules):,} modules, zero errors." if code == 0 else
                  f"{len(watch.done & modules.keys()):,} of {len(modules):,} modules compiled.")
        extra = {"modules": len(modules), "built_this_time": built, "present_before": watch.earlier}
        return watch, code == 0, detail, extra
    if kind == "axioms":
        source = folder / "axioms.lean"
        source.write_text(f"import {check['module']}\n#print axioms {check['theorem']}\n")
        if "must_include" in check:  # The challenge is not part of the solution's build.
            prepare = Watch(project, options, folder, project.closure([check["module"]]))
            if prepare.run(check, ["lake", "build", check["module"]]):
                return prepare, False, f"{check['module']} did not compile.", {}
        watch = Watch(project, options, folder)
        code = watch.run(check, ["lake", "env", "lean", str(source)])
        text = watch.log.read_text()
        name = re.escape(check["theorem"])
        m = re.search(rf"'{name}' depends on axioms:\s*\[(.*?)\]", text, re.S)
        none = re.search(rf"'{name}' does not depend on any axioms", text)
        found = m[1].replace(",", " ").split() if m else []
        if code or not (m or none):
            return watch, False, "Lean could not report the axioms.", {}
        ok = (check["must_include"] in found if "must_include" in check
              else set(found) <= set(check["allowed"]))
        return watch, ok, f"Axioms: {', '.join(found) or 'none'}.", {"axioms": found}
    if kind == "export":
        config = json.loads((project.root / check["config"]).read_text())
        axioms = config["permitted_axioms"]
        names = ((QUOT if "Quot.sound" in axioms else []) + config["theorem_names"] + axioms + PRIMITIVES)
        target = runs / f"{check['id']}.ndjson"
        partial = target.with_suffix(".partial")
        target.unlink(missing_ok=True)
        watch = Watch(project, options, folder, stdout=partial)
        code = watch.run(check, ["lake", "env", "leanexport", config[check["side"] + "_module"], "--", *names])
        # The exporter exits with 0 even when a name is missing. It only prints a panic.
        if code or "PANIC" in watch.log.read_text() or not partial.stat().st_size:
            return watch, False, "The export is incomplete. See the log.", {}
        partial.replace(target)
        size, digest = target.stat().st_size, sha256(target)
        return watch, True, f"{size:,} bytes, sha256 {digest}", {"sha256": digest, "bytes": size}
    if kind in ("compare", "comparator"):
        cmd = ["lake", "comparator", "--json", "--config", check["config"]]
        if kind == "compare":
            exports = [runs / f"export-{side}.ndjson" for side in ("challenge", "solution")]
            if missing := [e.name for e in exports if not e.is_file()]:
                raise SystemExit(f"Run the export checks first. Missing: {', '.join(missing)}")
            # Nothing is built here. The kernels only read the two export files.
            cmd += ["--inadvisably-no-sandbox", "--challenge-from-export", str(exports[0]),
                    "--solution-from-export", str(exports[1])]
        elif sys.platform != "linux":
            raise SystemExit("The sandboxed comparator needs Linux with bubblewrap.")
        elif (project.root / ".lake").exists():
            raise SystemExit("The certifying run needs a fresh clone, without a .lake folder.")
        watch = Watch(project, options, folder, stdout=folder / "report.json")
        code = watch.run(check, cmd)
        ok, detail, report = comparator_report(watch, folder)
        if kind == "comparator" and report.get("sandboxed") is not True:
            ok, detail = False, "The run was not sandboxed."
        return watch, code == 0 and ok, detail, {"sandboxed": report.get("sandboxed")}
    if kind == "hashes":
        watch = Watch(project, options, folder)
        started = time.time()
        files = []
        for module, (_, stem) in sorted(project.closure(check["targets"]).items()):
            parts = sorted(stem.parent.glob(stem.name + ".olean*"))
            files += [p for p in parts if not p.name.endswith(".hash")]
            if not parts:
                return watch_done(watch, started), False, f"{module} is not compiled.", {}
        with ThreadPoolExecutor(8) as pool:
            lines = [f"{h}  {p.relative_to(project.root)}\n" for p, h in zip(files, pool.map(sha256, files))]
        (folder / "manifest.sha256").write_text("".join(lines))
        watch.log.write_text(f"{len(files)} files\n")
        digest = sha256(folder / "manifest.sha256")
        return watch_done(watch, started), True, f"{len(files):,} files, manifest sha256 {digest}", {"sha256": digest}
    watch = Watch(project, options, folder)
    code = watch.run(check, [part.replace("{runs}", str(runs)) for part in check["command"]])
    lines = [x for x in watch.log.read_text(errors="replace").splitlines() if x.strip()]
    return watch, code == 0, (lines[-1][:200] if lines else f"Exit code {code}."), {}


def watch_done(watch, started):
    watch.elapsed = time.time() - started
    return watch


def run_check(project, options, check):
    fingerprint = project.fingerprint()
    if check["id"] != "download" and (problem := project.submodule_problem()):
        raise SystemExit(problem)
    base = project.runs / check["id"]
    base.mkdir(exist_ok=True)
    number = 1 + max((int(p.name) for p in base.iterdir() if p.name.isdigit()), default=0)
    folder = base / str(number)
    folder.mkdir()
    print(f"{check['title']} ...", flush=True)
    environment, started = project.environment(), now()
    watch, passed, detail, extra = perform(project, options, check, folder)
    if watch.stop_reason:
        passed, detail = False, f"{watch.stop_reason} {detail}"
    if project.fingerprint() != fingerprint:
        passed, detail = False, f"The sources changed during the run. {detail}"
    record = {"check": check["id"], "state": "pass" if passed else "stopped" if watch.stop_reason else "fail",
              "detail": detail, "started": started, "finished": now(), "seconds": round(watch.elapsed, 1),
              "peak_process_bytes": watch.peak_process, "peak_sampled_sum_bytes": watch.peak_total,
              "lowest_free_memory_bytes": watch.lowest_free, "setup_bytes_removed": watch.freed,
              "threads": options.threads, "fingerprint": fingerprint, "environment": environment,
              "problems": watch.problems, "log_sha256": sha256(watch.log) if watch.log.exists() else None,
              "slowest_modules": sorted(watch.module_time.items(), key=lambda x: -x[1])[:25],
              "largest_modules": sorted(watch.module_memory.items(), key=lambda x: -x[1])[:25], **extra}
    write(folder / "record.json", json.dumps(record, indent=2) + "\n")
    page.report(project)
    print(f"  {record['state'].upper()}  {detail}", flush=True)
    return passed


def run(project, options):
    wanted = options.checks
    if unknown := [c for c in wanted if c != "all" and c not in project.checks]:
        raise SystemExit(f"Unknown check: {', '.join(unknown)}. See the list command.")
    if "all" in wanted:
        done = {r["check"]["id"] for r in project.results() if r["state"] == "pass"}
        # The certifying run starts from a fresh clone, so it is never part of "all".
        wanted = [c for c, v in project.checks.items() if c not in done and v["kind"] != "comparator"]
    wanted = list(dict.fromkeys(project.checks[c].get("part_of", c) for c in wanted))
    lock = project.runs / "lock"
    if lock.exists():
        try:
            os.kill(int(lock.read_text()), 0)
            raise SystemExit(f"Another run is active (process {lock.read_text()}).")
        except (ProcessLookupError, ValueError):
            pass
    lock.write_text(str(os.getpid()))
    awake = None
    if sys.platform == "darwin" and shutil.which("caffeinate"):
        awake = subprocess.Popen(["caffeinate", "-i", "-w", str(os.getpid())])
    signal.signal(signal.SIGTERM, lambda *_: sys.exit("Terminated."))
    try:
        for check_id in wanted:
            if not run_check(project, options, project.checks[check_id]):
                print(f"Stopped at {check_id}. Log: {project.runs / check_id}")
                return 1
        return 0
    finally:
        lock.unlink(missing_ok=True)
        if awake:
            awake.terminate()
            awake.wait()
        page.report(project)


def mark_stopped(project, check_id, reason):
    """Note that a person ended the latest attempt. The record itself stays as it is."""
    if check_id not in project.checks:
        raise SystemExit(f"Unknown check: {check_id}. See the list command.")
    attempts = project.attempts(project.checks[check_id].get("part_of", check_id))
    if not attempts or attempts[-1]["state"] == "pass":
        raise SystemExit(f"{check_id} has no unfinished attempt.")
    write(attempts[-1]["dir"] / "stopped.json", json.dumps({"reason": reason, "noted": now()}, indent=2) + "\n")
    page.report(project)


# ---- Sharing

def redact(text, project):
    for path, name in ((str(project.root), "<project>"), (str(Path.home()), "<home>")):
        text = text.replace(path, name)
    names = {getpass.getuser(), socket.gethostname(), socket.gethostname().split(".")[0]}
    for name in names - {"", "root", "localhost"}:
        text = re.sub(rf"(?<![\w-]){re.escape(name)}(?![\w-])", "<redacted>", text)
    return text


def publish(project):
    target = project.dir / "published"
    staging = project.dir / "published.new"
    shutil.rmtree(staging, ignore_errors=True)
    staging.mkdir()
    rows = project.results()
    for row in rows:
        if not row["record"]:
            continue
        source, name = row["record"]["dir"], row["source"]
        for file in ("record.json", "log.txt", "report.json", "manifest.sha256", "samples.jsonl",
                     "axioms.lean", "stopped.json"):
            if not (source / file).is_file():
                continue
            text = redact((source / file).read_text(errors="replace"), project)
            (staging / name).mkdir(exist_ok=True)
            if file == "record.json":  # Hash the log that is actually shared.
                record = json.loads(text)
                log = redact((source / "log.txt").read_text(errors="replace"), project) \
                    if (source / "log.txt").is_file() else ""
                record["log_sha256"] = hashlib.sha256(log.encode()).hexdigest()
                text = json.dumps(record, indent=2) + "\n"
            if len(text) > 2_000_000:
                (staging / name / (file + ".gz")).write_bytes(gzip.compress(text.encode(), mtime=0))
            else:
                (staging / name / file).write_text(text)
    (staging / "README.md").write_text(redact(page.markdown(project, rows, staging), project))
    (staging / "index.html").write_text(redact(page.html_report(project, rows, staging), project))
    files = sorted(p for p in staging.rglob("*") if p.is_file())
    (staging / "SHA256SUMS").write_text("".join(f"{sha256(p)}  {p.relative_to(staging)}\n" for p in files))
    if target.exists():
        shutil.rmtree(target)
    staging.rename(target)
    print(f"Written to {target}. Nothing has been committed or uploaded.")


def main(argv=None, root=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list", help="show every check and its state")
    p = sub.add_parser("run", help="run checks and record the evidence")
    p.add_argument("checks", nargs="+", help="check names, or all")
    p.add_argument("--threads", type=int, default=max(1, (os.cpu_count() or 2) - 4))
    p.add_argument("--min-disk", type=float, default=20, help="stop below this many GB of free disk")
    p.add_argument("--min-memory", type=float, default=2, help="stop below this many GB of free memory")
    p.add_argument("--interval", type=float, default=10, help="seconds between samples")
    p.add_argument("--eta-after", type=float, default=600, help="seconds before estimating the time left")
    p = sub.add_parser("stopped", help="note that you ended a check yourself, and why")
    p.add_argument("check")
    p.add_argument("reason")
    sub.add_parser("report", help="rebuild the local results page")
    sub.add_parser("publish", help="write a redacted copy of the results to share")
    options = parser.parse_args(argv)
    project = Project(root or Path(__file__).resolve().parents[1])
    if options.command == "run":
        return run(project, options)
    if options.command == "publish":
        publish(project)
    elif options.command == "stopped":
        mark_stopped(project, options.check, options.reason)
    elif options.command == "report":
        page.report(project)
        print(project.runs / "index.html")
    else:
        rows = project.results()
        for row in rows:
            print(f"{row['state']:9}  {row['check']['id']:17}  {row['check']['title']}")
        print(f"\n{project.level(rows)['label']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
