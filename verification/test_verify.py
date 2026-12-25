"""Run the tool on a tiny Lean project, above all on cases that must not pass.

    python3 -B verification/test_verify.py
"""
import contextlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify

GOOD = "import Toy.A\ntheorem main (n : Nat) : n + 0 = n ∧ 2 + 2 = 4 := ⟨dep n, a⟩\n"
FILES = {
    "lean-toolchain": (HERE.parent / "lean-toolchain").read_text(),
    ".gitignore": ".lake/\nruns/\n",
    "lakefile.toml": 'name = "Toy"\n[[require]]\nname = "Dep"\npath = "Dep"\n'
                     + "".join(f'[[lean_lib]]\nname = "{n}"\n' for n in ("Toy", "Challenge", "Slow")),
    "lake-manifest.json": json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages", "name": "Toy", "packages": [
        {"type": "path", "name": "Dep", "dir": "Dep", "manifestFile": "lake-manifest.json", "inherited": False,
         "configFile": "lakefile.toml", "scope": ""}]}),
    "Dep/lakefile.toml": 'name = "Dep"\nbuildDir = "../.lake/build-Dep"\n[[lean_lib]]\nname = "Dep"\n',
    "Dep/lake-manifest.json": json.dumps({"version": "1.1.0", "packagesDir": ".lake/packages", "name": "Dep", "packages": []}),
    "Dep/Upstream/Dep.lean": "theorem dep (n : Nat) : n + 0 = n := rfl\n#eval IO.sleep 1500\n",
    "Toy/A.lean": "import Dep\ntheorem a : 2 + 2 = 4 := by decide\n",
    "Toy.lean": GOOD,
    "Challenge.lean": "theorem main (n : Nat) : n + 0 = n ∧ 2 + 2 = 4 := by sorry\n",
    "Slow.lean": "import Toy\n#eval IO.sleep 6000\n",
    "comparator.json": json.dumps({"challenge_module": "Challenge", "solution_module": "Toy", "theorem_names": ["main"],
                                   "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}),
}
SOURCES = [{"prefix": "Dep", "dirs": ["Dep/Upstream"], "build": ".lake/build-Dep"},
           {"prefix": "", "dirs": ["."], "build": ".lake/build"}]
CHECKS = [
    dict(id="build", kind="build", targets=["Toy"]),
    dict(id="slow", kind="build", targets=["Slow"]),
    dict(id="axioms", kind="axioms", module="Toy", theorem="main", allowed=["propext", "Classical.choice", "Quot.sound"]),
    dict(id="negative", kind="axioms", module="Challenge", theorem="main", must_include="sorryAx"),
    dict(id="export-challenge", kind="export", config="comparator.json", side="challenge"),
    dict(id="export-solution", kind="export", config="comparator.json", side="solution"),
    dict(id="con-leche", kind="command", command=["con-leche", "{runs}/export-solution.ndjson"]),
    dict(id="statement", kind="compare", config="comparator.json"),
    dict(id="kernel", kind="kernel", part_of="statement"),
    dict(id="hashes", kind="hashes", targets=["Toy"]),
    dict(id="comparator", kind="comparator", config="comparator.json"),
    dict(id="shell", kind="command", command=["true"]),
]
EVIDENCE = ["build", "axioms", "negative", "export-challenge", "export-solution", "con-leche", "statement", "hashes"]  # The kernel's part comes with "statement".


class VerifyTest(unittest.TestCase):
    def setUp(self):
        base = Path(tempfile.mkdtemp(prefix="verify test ")).resolve()  # The real path has a space too.
        self.addCleanup(shutil.rmtree, base, ignore_errors=True)
        self.root = base / "toy project"
        for name, text in FILES.items():
            self.put(name, text)
        # Stacks is reached through links like this one.
        (self.root / "Dep/Dep.lean").symlink_to("Upstream/Dep.lean")
        self.put("verification/checks.json", json.dumps({
            "title": "Toy", "claim": "A toy.", "build_dirs": [".lake/build", ".lake/build-Dep"], "sources": SOURCES,
            "levels": [{"label": "Certified", "summary": "", "needs": ["comparator"]},
                       {"label": "Rechecked", "summary": "", "needs": [*EVIDENCE, "kernel"]}],
            "checks": [dict(title=c["id"], shows="", **c) for c in CHECKS]}))
        for cmd in (["init", "-q"], ["add", "-A"],
                    ["-c", "user.name=t", "-c", "user.email=t@example.com", "commit", "-qm", "toy"]):
            subprocess.run(["git", *cmd], cwd=self.root, check=True)

    def put(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def tool(self, *args):
        with contextlib.redirect_stdout(io.StringIO()):
            return verify.main([*args], root=self.root)

    def check(self, *names, extra=()):
        self.tool("run", *names, "--interval", "0.1", "--threads", "2", *extra)
        return self.last(names[-1])

    def last(self, name):
        return verify.Project(self.root).attempts(name)[-1]

    def states(self):
        project = verify.Project(self.root)
        rows = project.results()
        return {r["check"]["id"]: r["state"] for r in rows}, project.level(rows)["label"]

    def test_good_project_and_what_is_shared(self):
        self.check(*EVIDENCE)
        states, level = self.states()
        self.assertEqual({states[c] for c in EVIDENCE}, {"pass"})
        self.assertEqual(level, "Rechecked")
        build = self.last("build")
        self.assertEqual((build["modules"], build["built_this_time"]), (3, 3))
        self.assertGreater(build["setup_bytes_removed"], 0)
        self.assertIn("Dep", dict(build["largest_modules"]))
        self.assertFalse(list(self.root.glob(".lake/build*/ir/**/*.setup.json")))
        # Removing the setup files must not make Lake compile anything again.
        self.assertEqual(self.check("build")["built_this_time"], 0)
        report = json.loads((self.last("statement")["dir"] / "report.json").read_text())
        self.assertEqual(report["report"]["kernel_reports"]["Lean default"]["judgement"], "success")

        self.tool("publish")
        shared = self.root / "verification/published"
        subprocess.run(["shasum", "-a", "256", "-c", "SHA256SUMS"], cwd=shared, check=True, stdout=subprocess.DEVNULL)
        everything = "".join(p.read_text() for p in shared.rglob("*") if p.is_file())
        self.assertNotIn(str(self.root), everything)
        self.assertNotIn(str(Path.home()), everything)
        self.assertIn("Rechecked", (shared / "README.md").read_text())

        # Documentation cannot change a proof. Any other edit cancels the results.
        self.put("NOTES.md", "note")
        self.assertEqual(self.states()[0]["build"], "pass")
        self.put("Toy/A.lean", FILES["Toy/A.lean"] + "-- edit\n")
        self.assertEqual(self.states()[0]["build"], "outdated")
        self.assertEqual(self.states()[1], "Not verified yet")

    def test_downloading_a_link_target_is_not_an_edit(self):
        target, project = self.root / "Dep/Upstream/Dep.lean", verify.Project(self.root)
        subprocess.run(["git", "rm", "-q", "--cached", str(target)], cwd=self.root, check=True)
        self.put(".gitignore", FILES[".gitignore"] + "Dep/Upstream/\n")
        target.unlink()
        before = project.fingerprint()
        self.put("Dep/Upstream/Dep.lean", FILES["Dep/Upstream/Dep.lean"])
        self.assertEqual(project.fingerprint(), before)
        (self.root / "Dep/Dep.lean").unlink()
        (self.root / "Dep/Dep.lean").symlink_to("Other/Dep.lean")
        self.assertNotEqual(project.fingerprint(), before)

    def test_sorry_is_caught(self):
        self.put("Toy/A.lean", "import Dep\ntheorem a : 2 + 2 = 4 := by sorry\n")
        self.assertEqual(self.check("build")["state"], "pass")  # Lean only warns, so compiling is not enough.
        record = self.check("axioms")
        self.assertEqual((record["state"], record["axioms"]), ("fail", ["sorryAx"]))
        self.check("negative", "export-challenge", "export-solution")
        self.assertEqual(self.check("statement")["state"], "fail")

    def test_different_statement_is_caught(self):
        self.put("Toy.lean", GOOD.replace("n + 0 = n ∧ 2 + 2 = 4", "2 + 2 = 4 ∧ n + 0 = n").replace("⟨dep n, a⟩", "⟨a, dep n⟩"))
        self.check("build", "axioms", "negative", "export-challenge", "export-solution", "con-leche")
        self.assertEqual(self.states()[0]["con-leche"], "pass")
        self.assertEqual(self.check("statement")["state"], "fail")
        states, _ = self.states()
        self.assertEqual((states["statement"], states["kernel"]), ("fail", "not run"))

    def test_kernel_stopped_by_hand(self):
        self.check(*EVIDENCE)
        folder = self.last("statement")["dir"]
        with self.assertRaises(SystemExit):  # A finished check cannot be relabelled.
            self.tool("stopped", "kernel", "why")
        report, record = (json.loads((folder / n).read_text()) for n in ("report.json", "record.json"))
        report["report"]["kernel_reports"]["Lean default"]["judgement"] = "failure"
        record["state"] = "fail"
        (folder / "report.json").write_text(json.dumps(report))
        (folder / "record.json").write_text(json.dumps(record))
        self.assertEqual((self.states()[0]["statement"], self.states()[0]["kernel"]), ("pass", "fail"))
        self.tool("stopped", "kernel", "Out of memory.")
        states, level = self.states()
        self.assertEqual((states["statement"], states["kernel"]), ("pass", "stopped"))
        self.assertNotEqual(level, "Rechecked")
        self.tool("publish")
        shared = (self.root / "verification/published/README.md").read_text()
        self.assertIn("Out of memory.", shared)
        self.assertIn("[report](statement/report.json)", shared)

    def test_missing_theorem_and_compile_error(self):
        self.put("Toy.lean", GOOD.replace("main", "other"))
        self.assertEqual(self.check("build")["state"], "pass")
        self.assertEqual(self.check("axioms")["state"], "fail")
        self.assertEqual(self.check("export-solution")["state"], "fail")  # leanexport itself exits with 0.
        self.assertFalse((self.root / "verification/runs/export-solution.ndjson").exists())
        self.put("Toy.lean", "import Toy.A\ntheorem main : 1 = 2 := by decide\n")
        record = self.check("build")
        self.assertEqual(record["state"], "fail")
        self.assertTrue(any("Toy.lean:2" in p for p in record["problems"]))
        # "run all" must not go on after a failure.
        self.assertEqual(self.tool("run", "all", "--interval", "0.1"), 1)
        self.assertEqual(self.states()[0]["hashes"], "not run")

    def test_low_disk_stops_and_resumes(self):
        record = self.check("slow", extra=["--min-disk", "1e9"])
        self.assertEqual(record["state"], "stopped")
        self.assertIn("disk", record["detail"])
        self.assertEqual(self.check("slow")["state"], "pass")
        row = next(r for r in verify.Project(self.root).results() if r["check"]["id"] == "slow")
        self.assertEqual(row["sessions"], 2)
        self.assertGreater(row["seconds"], self.last("slow")["seconds"])

    def test_interrupt_kills_the_build(self):
        script = f"import sys;sys.path.insert(0,{str(HERE)!r});import verify;sys.exit(verify.main(sys.argv[1:],root={str(self.root)!r}))"
        proc = subprocess.Popen([sys.executable, "-B", "-c", script, "run", "slow", "--interval", "0.1"], stdout=subprocess.DEVNULL)
        self.addCleanup(lambda: proc.poll() is None and proc.terminate())
        module = str(self.root / "Slow.lean")
        running = lambda: any(module in command for _, _, command in verify.processes().values())
        deadline = time.time() + 30
        while not running() and time.time() < deadline:
            time.sleep(0.1)
        self.assertTrue(running())
        # Finished modules must show up while the last one is still compiling.
        read = lambda: json.loads((self.root / "verification/runs/status.json").read_text())
        while read()["done"] < 3 and running():
            time.sleep(0.1)
        self.assertTrue(running())
        self.assertEqual((read()["modules"], read()["done"]), (4, 3))
        self.assertIn("Slow", dict(read()["largest"]))
        self.assertIn("Running now", (self.root / "verification/runs/index.html").read_text())
        with self.assertRaises(SystemExit):  # Two runs must not share the build folder.
            self.tool("run", "build")
        proc.send_signal(signal.SIGTERM)
        self.assertEqual(proc.wait(30), 1)
        self.assertFalse(running())
        self.assertEqual(self.last("slow")["state"], "stopped")
        self.assertFalse((self.root / "verification/runs/lock").exists())

    def test_peak_memory_counts_short_grandchildren(self):
        hog = f"{sys.executable} -c 'x=b\"1\"*400_000_000'"
        CHECK = ["sh", "-c", f"sh -c \"$0\"; true", hog]
        config = self.root / "verification/checks.json"
        data = json.loads(config.read_text())
        next(c for c in data["checks"] if c["id"] == "shell")["command"] = CHECK
        config.write_text(json.dumps(data))
        record = self.check("shell", extra=["--interval", "60"])
        self.assertGreater(record["peak_process_bytes"], 400_000_000)
        self.assertLess(record["peak_process_bytes"], 700_000_000)
        # The sampler never saw this process, and the total must still not be below it.
        self.assertLess(record["peak_sampled_sum_bytes"], record["peak_process_bytes"])
        shown = re.escape(f"{record['peak_process_bytes'] / 1e9:.1f} GB")
        page = (self.root / "verification/runs/index.html").read_text()
        self.assertIn("Largest single process memory used", page)
        self.assertRegex(page, rf"<td class=n>{shown}<td class=n>{shown}<td class=n>")

    @unittest.skipUnless(sys.platform == "darwin", "macOS sandbox")
    def test_macos_sandbox(self):
        outside = Path.home() / f"verify-probe-{os.getpid()}"
        self.addCleanup(outside.unlink, missing_ok=True)
        config = self.root / "verification/checks.json"
        data = json.loads(config.read_text())
        next(c for c in data["checks"] if c["id"] == "shell")["command"] = [
            "sh", "-c", f"touch '{outside}'; touch .lake-inside && echo inside; nc -z -w 2 1.1.1.1 443 && echo network; true"]
        config.write_text(json.dumps(data))
        log = (self.check("shell")["dir"] / "log.txt").read_text()
        self.assertIn("inside", log)
        self.assertNotIn("network", log)
        self.assertFalse(outside.exists())

    def test_certifying_run_needs_a_fresh_linux_clone(self):
        (self.root / ".lake").mkdir(exist_ok=True)
        with self.assertRaises(SystemExit):
            self.check("comparator")
        self.assertNotEqual(self.states()[1], "Certified")


if __name__ == "__main__":
    unittest.main()
