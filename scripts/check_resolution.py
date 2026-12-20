"""Check the unconditional setup as text, without invoking Lean, Lake or the network.

Run from a Git checkout with Python 3.11+. Use --pins-only before fetching submodules.
"""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LEAN = "leanprover/lean4:v4.37.0-rc1"
MATHLIB = "6b934b0b2183659763bd0716608b0d4dd9a81cb4"
PINS = {
    "Stacks": ("Stacks", "0fda22615cc667db43a1f335ab21abba659c976e"),
    "Resolution": ("Desingularization", "9d4634359c68bd8c3158acaa9c2e8a10d5d203b3"),
}
OVERRIDES = ["EffectiveCartierDivisorSum", "EffectiveCartierDivisorSumPullback"]
SPACES = Path("StacksFrontier/AlgebraicGeometry/Spaces")
CHALLENGE = ROOT / "comparator/resolution/Challenge.lean"


def require(condition, message):
    if not condition:
        raise SystemExit(f"ERROR: {message}")


def git(cwd, *args):
    return subprocess.check_output(["git", *args], cwd=cwd, text=True).strip()


def config(directory):
    return tomllib.loads((directory / "lakefile.toml").read_text())


def manifest(directory):
    data = json.loads((directory / "lake-manifest.json").read_text())
    entries = {p["name"]: p for p in data["packages"]}
    require(len(entries) == len(data["packages"]), f"duplicate package in {directory}")
    require(data["name"] == config(directory)["name"], f"package name in {directory}")
    return entries


def check_pins(pins_only):
    root = manifest(ROOT)
    require((ROOT / "lean-toolchain").read_text().strip() == LEAN, "root Lean pin")
    require(root["mathlib"]["rev"] == MATHLIB, "root Mathlib pin")
    deps = {d["name"]: d["path"] for d in config(ROOT)["require"]}
    require(deps == {pkg: folder for folder, (pkg, _) in PINS.items()}, "root dependencies")
    shared = {name: p for name, p in root.items() if name not in deps}
    for folder, (pkg, rev) in PINS.items():
        directory = ROOT / folder
        cfg = config(directory)
        require(cfg["name"] == pkg and root[pkg]["type"] == "path" and
                root[pkg]["dir"] == folder and not root[pkg]["copy"], f"{pkg} path")
        require(cfg["buildDir"] == f"../.lake/build-{pkg}", f"{pkg} sandbox output path")
        require((directory / "lean-toolchain").read_text().strip() == LEAN, f"{pkg} Lean pin")
        require(cfg["require"] == [{"name": "mathlib", "scope": "leanprover-community",
                                   "rev": MATHLIB}], f"{pkg} Mathlib requirement")
        locked = manifest(directory)
        require(not locked["mathlib"]["inherited"], f"{pkg} Mathlib must be direct")
        locked["mathlib"]["inherited"] = True
        require(locked == shared, f"{pkg} manifest differs from the root dependency set")
        path = f"{folder}/Upstream"
        index = git(ROOT, "ls-files", "--stage", "--", path)
        require(index.startswith(f"160000 {rev} 0\t"), f"{path} gitlink")
        if not pins_only:
            src = ROOT / path
            require((src / ".git").exists(), f"initialize {path} with git submodule update --init --depth 1")
            require(git(src, "rev-parse", "HEAD") == rev, f"{path} checkout")
            require(not git(src, "status", "--porcelain", "--untracked-files=normal"),
                    f"{path} has local changes")
    print(f"OK  {LEAN}, Mathlib {MATHLIB}, shared manifests and Git pins")


def check_targets():
    libs = {lib["name"]: lib for lib in config(ROOT)["lean_lib"]}
    require(libs["Challenge"]["srcDir"] == "comparator/resolution", "resolution challenge directory")
    targets = [
        ("comparator-resolution.json", "Challenge", "ResolutionProof",
         "Desingularization.logResolutionFFiniteField"),
        ("comparator-unconditional.json", "CanonicalRingUnconditional",
         "CanonicalRingUnconditionalSolved", "CanonicalRingUnconditional"),
    ]
    for file, challenge, solution, theorem in targets:
        cfg = json.loads((ROOT / file).read_text())
        require(cfg == dict(challenge_module=challenge, solution_module=solution,
                            theorem_names=[theorem],
                            permitted_axioms=["propext", "Quot.sound", "Classical.choice"]), file)
        for mod in [challenge, solution]:
            require((ROOT / libs[mod].get("srcDir", ".") / f"{mod}.lean").is_file(), mod)
    conditional = (ROOT / "CanonicalRingChallenge.lean").read_text()
    unconditional = (ROOT / "CanonicalRingUnconditional.lean").read_text()
    hypothesis = "  CanonicalResolution.LogResolutionFFiniteField.{u} →\n"
    body = conditional.split("theorem CanonicalRingChallenge :\n", 1)[1]
    require(body.startswith(hypothesis) and body.removeprefix(hypothesis) ==
            unconditional.split("theorem CanonicalRingUnconditional :\n", 1)[1],
            "canonical challenge changed beyond removing resolution")
    wiring = (ROOT / "CanonicalRingUnconditionalSolved.lean").read_text()
    application = "CanonicalRingChallenge.{u} Desingularization.logResolutionFFiniteField.{u}"
    require(wiring.rstrip().endswith(f"theorem CanonicalRingUnconditional :\n"
                                    f"    type_of% ({application}) :=\n  {application}"),
            "unconditional proof application")
    imports = [line for line in wiring.splitlines() if line.startswith("import ")]
    require(imports == ["import CanonicalRingChallengeSolved", "import ResolutionProof"],
            "unconditional solution imports")
    print("OK  comparator targets, axiom lists, unconditional statement and application")


def check_sources(resolution, stacks):
    extract = runpy.run_path(str(CHALLENGE.parent / "scripts/extract_challenge.py"))
    upstream = resolution / "Desingularization"
    statement = (upstream / "Statements.lean").read_text()
    require(extract["build"](statement).encode() == CHALLENGE.read_bytes(),
            "resolution challenge differs from pinned upstream")
    definitions = [b for b in extract["blocks"](statement)
                   if extract["declared_name"](b) in extract["NEEDED"]]
    for name in ["CanonicalRingChallenge", "CanonicalRingChallengeSolved"]:
        text = (ROOT / f"{name}.lean").read_text()
        require(all(b in text for b in definitions), f"{name} resolution definitions")
    proof = (ROOT / "ResolutionProof.lean").read_text()
    corollary = proof.split("namespace Desingularization\n\n", 1)[1].split("\n\nend ", 1)[0]
    require(corollary.startswith("theorem logResolutionFFiniteField :") and
            corollary in (upstream / "Main.lean").read_text(), "upstream corollary")
    base = "LogResolution/ResolutionOverIntegers/ResolutionInt"
    imports = [line for line in proof.splitlines() if line.startswith("import ")]
    require(imports == ["import Desingularization." + base.replace("/", ".")] and
            "theorem strictLogResolutionTheorem :" in (upstream / f"{base}.lean").read_text(),
            "strict resolution import")
    overrides = config(ROOT / "Stacks")["lean_lib"][-1]
    require(overrides["srcDir"] == "Overrides" and overrides["roots"] ==
            [f"{SPACES.as_posix().replace('/', '.')}.{n}" for n in OVERRIDES], "Stacks overrides")
    for name, count in zip(OVERRIDES, [2, 1]):
        path = SPACES / f"{name}.lean"
        original = (stacks / path).read_bytes()
        edited = (ROOT / "Stacks/Overrides" / path).read_bytes()
        old = b".ofIdealTop_mul"
        require(original.count(old) == count and edited.startswith(b"/-\n") and
                edited.partition(b"-/\n")[2] == original.replace(old, old + b"_stacks"),
                f"unexpected change to {path}")
    print("OK  11 definitions, upstream corollary, strict resolution import and Stacks renames")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins-only", action="store_true", help="skip upstream checkout checks")
    args = parser.parse_args()
    check_pins(args.pins_only)
    check_targets()
    if not args.pins_only:
        check_sources(ROOT / "Resolution/Upstream", ROOT / "Stacks/Upstream")
    print("Source checks only. Lean and the comparator have not been run.")
