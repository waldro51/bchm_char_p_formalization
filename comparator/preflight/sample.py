"""Check the pinned resolution sample. Only --compile invokes Lean. Never invokes Lake."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check_resolution.py"))
REV = CHECK["PINS"]["Resolution"][1]
URL = f"https://raw.githubusercontent.com/marcelolynch/resolutionOfSingularities/{REV}"
LOCAL = ["CanonicalRingChallenge.lean", "CanonicalRingUnconditional.lean", "ResolutionInterface.lean"]
STATEMENTS = "Desingularization/Statements.lean"


def stage(work, fetch):
    samples = []
    for line in (HERE / "sample.sha256").read_text().splitlines():
        digest, name = line.split()
        if not name.startswith("Desingularization/") or ".." in Path(name).parts:
            raise SystemExit(f"Invalid sample path: {name}")
        if fetch:
            with urlopen(f"{URL}/{name}", timeout=30) as response:
                data = response.read()
        else:
            src = ROOT / "Resolution/Upstream" / name
            if not src.is_file():
                raise SystemExit(f"Missing {src}. Use --fetch to read only the seven pinned files.")
            data = src.read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Source hash mismatch: {name}")
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        samples.append(name)

    if len(set(samples)) != 7 or len(samples) != 7 or STATEMENTS not in samples:
        raise SystemExit("Expected the statement and six distinct proof modules")
    samples.remove(STATEMENTS)
    for name in LOCAL + ["lean-toolchain"]:
        shutil.copyfile(ROOT / name, work / name)
    extract = runpy.run_path(str(ROOT / "comparator/resolution/scripts/extract_challenge.py"))
    if extract["build"]((work / STATEMENTS).read_text()).encode() != CHECK["CHALLENGE"].read_bytes():
        raise SystemExit("Pinned statement differs from the resolution challenge")
    print("OK  Seven pinned sources and all eleven challenge definitions")
    return [STATEMENTS, *LOCAL, *samples]


def cache_paths(packages):
    # No Lake build graph. Import only existing artifacts from the locked packages.
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise SystemExit(f"No prebuilt Mathlib in {packages}. Stopping before Lean.")
    paths = []
    for name, entry in CHECK["manifest"](ROOT).items():
        if entry["type"] != "git":
            continue
        repo = packages / name
        if not (repo / ".git").exists() or CHECK["git"](repo, "rev-parse", "HEAD") != entry["rev"]:
            raise SystemExit(f"Missing or wrong revision: {repo}")
        paths.append(repo / ".lake/build/lib/lean")
    return paths


def run_sample(work, files, paths):
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, *paths])))
    for i, name in enumerate(files, 1):
        print(f"[{i}/{len(files)}] {name}", flush=True)
        options = ["-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]
        if name in LOCAL:
            options += ["-DrelaxedAutoImplicit=false", "-Dpp.unicode.fun=true"]
        # Use elan's explicit toolchain selector. lean itself cannot build missing imports.
        subprocess.run(["lean", "+" + CHECK["LEAN"], "-j1", *options,
                        "-o", str(Path(name).with_suffix(".olean")), name],
                       env=env, cwd=work, check=True)
    print("OK  Interface and six proof modules elaborated. This does not certify resolution.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download seven source files instead of using the submodule")
    parser.add_argument("--compile", action="store_true", help="run Lean on ten files, one at a time")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="existing Lake packages directory containing prebuilt Mathlib")
    args = parser.parse_args()
    CHECK["check_pins"](True)
    CHECK["check_targets"]()
    paths = cache_paths(args.packages.resolve()) if args.compile else []
    with TemporaryDirectory(prefix="resolution-sample-") as directory:
        work = Path(directory)
        files = stage(work, args.fetch)
        if args.compile:
            run_sample(work, files, paths)
        else:
            print("Source checks only. No Lean or Lake invocation.")
