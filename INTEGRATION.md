# BCHM proof integration

The Lean 4.37.0-rc1 build of 19 December 2026 passed. The statement of
[BCHM.theorem_1_2](Main.lean) and its [shared definitions](BCHM/Definitions.lean)
match the pre-integration source. Moving the definitions to a separate module
lets the earlier files use them without importing the final proof.

The result depends on one external input,
[ResolutionInput.logResolutionFFiniteField](BCHM/Session2/ResolutionExternal.lean#L68).
The file records the attribution to [Bhargav Bhatt’s resolution project](https://www.math.ias.edu/~bhatt/resolutions/).
The project proves its specialization in [Resolution](BCHM/Resolution.lean).
The external theorem itself remains admitted.

## Corrections and applications

The five session reports retain the original counterexamples under their historical headings.
The 28 flagged intermediate statements have corrected versions in the build.

| Session | Items | What the proofs now use |
| --- | --- | --- |
| [1](SESSION_1_PROGRESS.md) | 69, 70, 72, 77, 121, 126, 137, 158–160 | Nonvanishing of a section, normality and integrality where required, smooth pullback, and a sharp Cartier operator on the generic fibre. |
| [2](SESSION_2_PROGRESS.md) | 114, 180 | A marking compatible with the pencil map and normality for the transfer to jets. |
| [3](SESSION_3_PROGRESS.md) | 25 | Regularity of the pullback on the normal source, as characterized by the order bound. |
| [4](SESSION_4_PROGRESS.md) | 35, 76, 77, 88, 117, 128, 129, 143, 144 | A perfect field, an adjoint representative at the scaling endpoint, a reduced transverse cut, effectivity, positive quotient dimension and quasi-compactness in the respective arguments. |
| [5](SESSION_5_PROGRESS.md) | 7, 16, 89, 126, 131, 132 | The domain criterion for the generic member, normality near the fibre, a real Cartier trace, projectivity, algebraic closure and the strict coefficient bounds away from the distinguished prime. |

Session 4 item 34 retains the previously adopted nonpositive-error stopping criterion.
The stronger assertion about nefness of the full floor is not used.

[FloorComparisons](BCHM/Session3/FloorComparisons.lean) assembles the comparison
results from the lower-dimensional program. [InductionBound](BCHM/Session4/InductionBound.lean)
distinguishes the current prime-floor step from the program available in strictly
smaller dimensions. [InductionSteps](BCHM/InductionSteps.lean) and
[Induction](BCHM/Induction.lean) construct these inputs during dimension induction.
No additional hypothesis is passed to the main theorem.

Eight [local Stacks proofs](Stacks/Overrides/StacksFrontier) are selected by
[Stacks/lakefile.toml](Stacks/lakefile.toml). They prove identities in a general
setting before specializing them, to reduce the kernel's time and memory use.
Four of them compiled upstream but did not finish when Lean's kernel rechecked
the exported proof, where the definitions that modules hide from each other are
visible. No statement changes, and no axiom is added.
The shared Stacks checkout is unchanged.

## Verification

Run these commands in the project root after any changes.

```sh
lake build
lean --run scripts/audit_proofs.lean
lake env lean -j1 scripts/audit_main.lean
```

The default targets include Main and all BCHM modules. Lake completed 58,345 jobs.
The [compiled proof audit](scripts/audit_proofs.lean) inspected 36,006 declarations
in 2,345 modules, including files outside the imports of Main. It found one direct
use of `sorryAx` in the resolution theorem and no new axiom declarations.
A source scan also covered the 17,649 Stacks modules imported by the project.

The [main theorem audit](scripts/audit_main.lean) followed the compiled proof
across package boundaries. It reached 284,032 declarations with no missing
references. Only `ResolutionInput.logResolutionFFiniteField` directly used
`sorryAx`.

Lean’s `#print axioms BCHM.theorem_1_2` reports `propext`, `sorryAx`,
`Classical.choice` and `Quot.sound`. These checks concern the formal statements
and their proofs. They do not independently validate the translation of the
manuscript into Lean.
