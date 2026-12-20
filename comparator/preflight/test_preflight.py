"""Offline checks of the preflight runners. No Lean, Lake or network access."""
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import tomllib
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sample = runpy.run_path(str(HERE / "sample.py"))
smoke = runpy.run_path(str(HERE / "smoke.py"))


class PreflightTests(unittest.TestCase):
    def test_isolated_projects(self):
        for case in smoke["CASES"]:
            with self.subTest(case=case), TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                smoke["prepare"](root, case)
                cfg = tomllib.loads((root / "lakefile.toml").read_text())
                self.assertEqual(cfg["require"], [{"name": "Input", "path": "Input"}])
                lock = json.loads((root / "lake-manifest.json").read_text())
                self.assertEqual([p["type"] for p in lock["packages"]], ["path"])
                dependency = root / lock["packages"][0]["dir"]
                local = tomllib.loads((dependency / "lakefile.toml").read_text())
                self.assertEqual((dependency / local["buildDir"]).resolve(), root / ".lake/build-Input")
                supplied = (dependency / "Upstream/Input.lean").read_text()
                self.assertEqual("sorry" in supplied, case == "admitted")
                self.assertEqual("True.intro" in (root / "Solution.lean").read_text(), case == "changed")

    def test_positive_requires_kernel_and_sandbox(self):
        ok = smoke["expected"]
        kernel = {"judgement": "success"}
        result = {"sandboxed": True, "judgement": "accepted",
                  "report": {"kernel_reports": {"Lean default": kernel}}}
        self.assertTrue(ok("valid", 0, result))
        self.assertFalse(ok("valid", 0, dict(result, sandboxed=False)))
        kernel["judgement"] = "skipped"
        self.assertFalse(ok("valid", 0, result))

    def test_control_rejects_unrelated_errors(self):
        for case, step, message in [
            ("changed", "compare_statements", "Challenge and solution theorem statement do not match: 'smoke'"),
            ("admitted", "check_axioms", "Illegal axiom detected: 'sorryAx'"),
        ]:
            output = {"string": message}
            result = {"sandboxed": True, "judgement": "failure", "report": {
                step: {"judgement": "failure", "output": {"str": output}}}}
            if case == "admitted":
                result["report"]["compare_statements"] = {"judgement": "success"}
            self.assertTrue(smoke["expected"](case, 1, result))
            output["string"] = "build failed"
            self.assertFalse(smoke["expected"](case, 1, result))

    def test_no_cache_stops_before_compiler(self):
        with TemporaryDirectory() as tmp, patch("subprocess.run") as command:
            with self.assertRaisesRegex(SystemExit, "No prebuilt Mathlib"):
                sample["cache_paths"](Path(tmp))
            command.assert_not_called()

    def test_sample_plan(self):
        paths = [line.split()[1] for line in (HERE / "sample.sha256").read_text().splitlines()]
        paths.remove(sample["STATEMENTS"])
        files = [sample["STATEMENTS"], *sample["LOCAL"], *paths]
        self.assertEqual(len(set(files)), 10)
        with TemporaryDirectory() as tmp, patch("subprocess.run") as command:
            with patch("builtins.print"):
                sample["run_sample"](Path(tmp), files, [])
            self.assertEqual(command.call_count, 10)
            for call in command.call_args_list:
                argv = call.args[0]
                self.assertEqual(argv[0], "lean")
                self.assertIn("-j1", argv)
                self.assertTrue(call.kwargs["check"])


if __name__ == "__main__":
    unittest.main()
