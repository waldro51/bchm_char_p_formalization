"""Exercise the sandbox and comparator on Lean core alone, without the project dependencies."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
CASES = {
    "valid": None,
    "admitted": ("check_axioms", "Illegal axiom detected: 'sorryAx'"),
    "changed": ("compare_statements", "theorem statement do not match: 'smoke'"),
}


def prepare(work, case):
    # A module supplies a conditional theorem. A legacy file imports that module
    # and a local package, then applies the theorem using type_of% as in BCHM.
    shutil.copyfile(ROOT / "lean-toolchain", work / "lean-toolchain")
    (work / "lakefile.toml").write_text('''name = "Smoke"
allowNonModules = true

[[require]]
name = "Input"
path = "Input"

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Conditional"

[[lean_lib]]
name = "Solution"
''')
    package = work / "Input"
    (package / "Upstream").mkdir(parents=True)
    (package / "lakefile.toml").write_text('''name = "Input"
buildDir = "../.lake/build-Input"

[[lean_lib]]
name = "Input"
srcDir = "Upstream"
''')
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    dep = next(p for p in lock["packages"] if p["name"] == "Desingularization")
    lock.update(name="Smoke", packages=[dict(dep, name="Input", dir="Input")])
    (work / "lake-manifest.json").write_text(json.dumps(lock))
    (package / "lake-manifest.json").write_text(json.dumps(dict(lock, name="Input", packages=[])))
    config = json.loads((ROOT / "comparator-unconditional.json").read_text())
    config.update(challenge_module="Challenge", solution_module="Solution", theorem_names=["smoke"])
    (work / "comparator.json").write_text(json.dumps(config))
    prop = "∀ n : Nat, n = n"
    (work / "Challenge.lean").write_text(f"module\npublic theorem smoke : {prop} := by sorry\n")
    (work / "Conditional.lean").write_text(
        f"module\npublic theorem useInput : ({prop}) → {prop} := fun h => h\n")
    proof = "by sorry" if case == "admitted" else "fun _ => rfl"
    (package / "Upstream/Input.lean").write_text(f"theorem supplied : {prop} := {proof}\n")
    statement = ("True := True.intro" if case == "changed" else
                 "type_of% (useInput supplied) := useInput supplied")
    (work / "Solution.lean").write_text(f"import Conditional\nimport Input\ntheorem smoke : {statement}\n")


def expected(case, status, result):
    if not isinstance(result, dict) or result.get("sandboxed") is not True:
        return False
    report = result["report"]
    if case == "valid":
        return (status == 0 and result["judgement"] == "accepted" and
                report["kernel_reports"]["Lean default"]["judgement"] == "success")
    if case == "admitted" and report["compare_statements"]["judgement"] != "success":
        return False
    step, reason = CASES[case]
    return (status == 1 and result["judgement"] == "failure" and
            report[step]["judgement"] == "failure" and reason in report[step]["output"]["str"]["string"])


def run():
    for case in CASES:
        with TemporaryDirectory(prefix="comparator-smoke-") as tmp:
            prepare(Path(tmp), case)
            proc = subprocess.run(["lake", "comparator", "--json"], cwd=tmp,
                                  stdout=subprocess.PIPE, text=True)
            try:
                ok = expected(case, proc.returncode, json.loads(proc.stdout))
            except (ValueError, KeyError, TypeError):
                ok = False
            if not ok:
                raise SystemExit(f"Unexpected comparator result for {case} (exit {proc.returncode})\n{proc.stdout}")
            print(f"OK  {case}: {CASES[case][1] if CASES[case] else 'kernel accepted'}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", action="store_true", required=True,
                        help="compile three tiny cases with the sandboxed comparator")
    parser.parse_args()
    run()
