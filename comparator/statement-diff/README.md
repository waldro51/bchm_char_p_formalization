# Statement diff across Lean versions

Measures whether the resolution statement
`Desingularization.LogResolutionFFiniteField` is the same, all the way down
as kernel terms, under the resolution library's Lean 4.33.1 and under this
repository's Lean 4.37.0-rc1. It is not. The finding and what follows from it are in
[REPORT.md](REPORT.md).

It also checks, inside Lean 4.37 alone, how the unconditional solution file
has to state its theorem to get the same term as the challenge.

| File | What it is |
|---|---|
| `REPORT.md` | The result, what changed, the options, and how far to trust it. |
| `run.sh` | Reproduces the measurement from scratch. Builds the exporter for Lean 4.33.1 and compiles five small files against prebuilt Mathlib; builds no library. |
| `closure_diff.py` | The comparison tool. Reads two kernel exports and classifies every constant the statement depends on. Standard library only. |
| `SPEC.md` | The specification the tool was written from. `--spec-literal` follows it to the letter; the default goes beyond it in the places listed under `beyond_spec` in the tool's JSON output. |
| `tests/` | The tool's unit tests: `python3 -I -m unittest discover -s tests`. |
| `old/` | Lake project for Lean 4.33.1 with the library's Mathlib. |
| `new/` | Lake project for Lean 4.37.0-rc1 with this repository's Mathlib. |
| `new/WiringProbe.lean` | Stand-in for the unconditional solution file, used by the wiring check. |

The statement file is `../resolution/Challenge.lean` in both environments.
