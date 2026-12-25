# Unconditional canonical ring comparator

**Status: certified by the sandboxed comparator.** On 2026-12-25 it accepted a
fresh clone of commit `10b2f60` on Linux, with everything compiled from source,
Mathlib included. The statement matches the challenge, the final proof uses only
the three standard axioms, and Lean's kernel accepted the whole exported proof.
A separate build on a Mac passed the same checks without the sandbox, and there
`con-leche` accepted the whole proof too. See the
[results](verification/published/README.md).

The target is finite generation of the canonical ring of a smooth projective
integral variety of general type over an algebraically closed field of
characteristic `p > max(5, dim X)`. The [challenge](CanonicalRingUnconditional.lean)
uses Mathlib alone. Compared with [the conditional challenge](CanonicalRingChallenge.lean),
the theorem drops exactly its first premise, strict log resolution over
F-finite fields.

## One Lean and Mathlib environment

Run all commands from the repository root. The two source submodules are
pinned by Git. Local Lake packages select the sources to use.

| Input | Revision |
| --- | --- |
| [Lean](lean-toolchain) | `leanprover/lean4:v4.37.0-rc1` |
| [Mathlib](lake-manifest.json) | `6b934b0b2183659763bd0716608b0d4dd9a81cb4` |
| [Stacks](https://github.com/AxiomMath/Stacks/tree/0fda22615cc667db43a1f335ab21abba659c976e) | `0fda22615cc667db43a1f335ab21abba659c976e` |
| [Resolution port](https://github.com/marcelolynch/resolutionOfSingularities/tree/9d4634359c68bd8c3158acaa9c2e8a10d5d203b3) | `9d4634359c68bd8c3158acaa9c2e8a10d5d203b3` |

The [resolution wrapper](Resolution/lakefile.toml) reads the Lean sources of
[PR #10](https://github.com/CBirkbeck/resolutionOfSingularities/pull/10) under
BCHM's pins. It ignores the upstream package configuration, which targets
Lean 4.37.0-rc2 and Mathlib `0c200c9b`. That Mathlib is
[15 commits ahead](https://github.com/leanprover-community/mathlib4/compare/6b934b0b2183659763bd0716608b0d4dd9a81cb4...0c200c9b54fe785fbaeea52be8f47c60245788bc)
of the Stacks pin. The earlier rc1 port predates Mathlib's changes to
`AlgEquiv` already present here. This choice keeps BCHM and Stacks on
their original toolchain and takes the later proof repairs. No further source
changes were needed. Do not use upstream rc2 compiled artifacts.

Both local packages put their outputs under the root `.lake/`, the directory
the pinned comparator makes writable during builds. The resolution files
use legacy imports, so the two solution files that import them do too.

## Source checks only

Python 3.11+ and Git suffice. This sequence fetches source and runs no Lean
or Lake commands. The submodules are large. Use just the first command to
check the local configuration before fetching them.

```sh
python3 -I -B scripts/check_resolution.py --pins-only
git submodule update --init --depth 1
python3 -I -B scripts/check_resolution.py
```

The [script](scripts/check_resolution.py) checks the Git pins, toolchains,
shared dependency manifests, comparator targets, axiom lists and the
change to the theorem statement. With the submodules present it also
checks their revisions and cleanliness, regenerates the resolution
challenge in memory, checks the eleven definitions in both conditional
files, and compares the corollary and the Stacks overrides to upstream.
These are text checks. Only Lean can check elaboration and the proof.

## Small checks before the full run

See [preflight tests](comparator/preflight/README.md) for a source check
that downloads only seven files, a Lean-core comparator test with positive
and negative controls, and a ten-file test against prebuilt Mathlib.
The latter checks the interface and six actual proof files changed in the
resolution port. Neither compiler test has been run. The full build has.

## What the solution imports

1. [ResolutionProof.lean](ResolutionProof.lean) imports upstream
   [ResolutionInt.lean](https://github.com/marcelolynch/resolutionOfSingularities/blob/9d4634359c68bd8c3158acaa9c2e8a10d5d203b3/Desingularization/LogResolution/ResolutionOverIntegers/ResolutionInt.lean).
   That module proves `strictLogResolutionTheorem`. The two lines from
   [Main.lean](https://github.com/marcelolynch/resolutionOfSingularities/blob/9d4634359c68bd8c3158acaa9c2e8a10d5d203b3/Desingularization/Main.lean#L62-L63)
   specialize it to `logResolutionFFiniteField`. A source import scan
   reached 13,295 resolution modules. Importing the full upstream Main
   would also redeclare the corollary.
2. [CanonicalRingChallengeSolved.lean](CanonicalRingChallengeSolved.lean)
   proves the conditional theorem. Its proof passes resolution through
   the BCHM argument as a hypothesis. The separate development of
   `BCHM.theorem_1_2` still contains the admitted input under
   `ResolutionInput`. The comparator must reject any dependence of the
   final proof on that admission.
3. [CanonicalRingUnconditionalSolved.lean](CanonicalRingUnconditionalSolved.lean)
   applies the conditional theorem to the actual resolution proof.
   `type_of%` retains the conditional theorem's choice of instances.
   Re-elaborating the same statement after importing all Mathlib can select
   different instances, as measured in the [earlier report](comparator/statement-diff/REPORT.md).

The [Stacks package](Stacks/lakefile.toml) selects two additional source
overrides. Stacks and resolution both declare
`AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_mul`. Resolution assumes
affineness and reverses the equality. The Stacks copies rename its lemma
and both uses to `ofIdealTop_mul_stacks`. No proof steps change.
The final build found no other conflicts.

## Certifying run on a build machine

[verification/](verification/README.md) runs these steps with progress monitoring and
records the results. The run of 2026-12-25 took under 10 hours in a virtual machine
with 10 cores and 48 GB of memory. All processes together used up to 40 GB.

Use an isolated non-root Linux environment with `bubblewrap`, no credentials,
and a clean checkout with initialized submodules. The code can run tactics
and metaprograms during compilation. The commands below can consume
substantial resources. Use a fresh checkout for each independent comparator
run to exclude artifacts from prior experiments.

| Command from the root | What it checks |
| --- | --- |
| `lake build ResolutionInterface` | Optional early check that the resolution propositions and the resulting canonical ring statement agree by `rfl`. Imports Mathlib and the statements, without the two large proof trees. A cold Mathlib build can still be expensive. |
| `lake comparator --config comparator-resolution.json` | Checks precisely `Desingularization.logResolutionFFiniteField` against the [standalone challenge](comparator/resolution/Challenge.lean) using the shared root toolchain. |
| `lake comparator --config comparator.json` | Checks the [conditional result](COMPARATOR.md) independently. |
| `lake comparator --config comparator-unconditional.json` | Checks the complete proof against the Mathlib-only unconditional statement. |

Only the last run certifies the combined result. Each comparator configuration
allows only `propext`, `Quot.sound` and `Classical.choice`. The optional
[interface test](ResolutionInterface.lean) imports a challenge with a
placeholder proof and is outside the solution imports.

The historical [resolution-only project](comparator/resolution/README.md)
still targets the original release under Lean 4.33.1. Its Lake configuration
is independent. The root comparator reuses only its challenge source.
