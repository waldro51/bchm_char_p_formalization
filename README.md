# Finite generation in positive characteristic

This Lean project studies the canonical ring of a smooth projective integral
variety of general type over an algebraically closed field of characteristic
`p > max(5, dim X)`, and proves that it is finitely generated. There are two
versions. The conditional theorem assumes strict log resolution over fields with
finite Frobenius. The unconditional theorem replaces that assumption with a
[formal proof of it](UNCONDITIONAL.md).

## Verification status

Both versions compile with Lean 4.37.0-rc1. The unconditional proof is
**certified by the sandboxed comparator**: on 25 December 2026 it accepted a
build from scratch on Linux, Mathlib included, of commit `10b2f60`.

| Check of the unconditional theorem | Result | Details |
|---|---|---|
| The whole proof compiles (33,192 modules) | ✅ pass | [resolution](verification/published/resolution/log.txt.gz), [conditional](verification/published/conditional/log.txt), [unconditional](verification/published/unconditional/log.txt.gz) |
| Only the three standard axioms, no `sorry` used | ✅ pass | [log](verification/published/axioms/log.txt) |
| It proves exactly the challenge statement | ✅ pass | [report](verification/published/statement/report.json) |
| A second checker, con-leche, accepts the whole proof | ✅ pass | [log](verification/published/con-leche/log.txt) |
| Full recheck by Lean's own kernel | ✅ pass | [report](verification/published/statement/report.json) |
| Official sandboxed check on Linux | ✅ pass | [record](verification/published/comparator/record.json), [report](verification/published/comparator/report.json.gz) |

**[Full results](verification/published/README.md)**: every check with its time, memory, log and
machine. To repeat them, see [verification/](verification/README.md).

## The conditional theorem

- [CanonicalRingChallenge.lean](CanonicalRingChallenge.lean) states the
  challenge using mathlib and includes the resolution hypothesis explicitly.
  Its proof is intentionally left as `sorry`.
- [CanonicalRingChallengeSolved.lean](CanonicalRingChallengeSolved.lean) proves
  the same theorem. Both files declare `CanonicalRingChallenge`, so import
  them separately.
- [CanonicalProof/Conditional.lean](CanonicalProof/Conditional.lean) passes
  the resolution hypothesis through the relevant BCHM proof terms and
  submits the resulting declarations to Lean's kernel.

## The unconditional theorem

[CanonicalRingUnconditionalSolved.lean](CanonicalRingUnconditionalSolved.lean)
applies the conditional theorem to a pinned source port of strict log
resolution. Its statement is in
[CanonicalRingUnconditional.lean](CanonicalRingUnconditional.lean).
[UNCONDITIONAL.md](UNCONDITIONAL.md) describes the setup and the comparator
targets. To repeat the build and the checks, see
[verification/](verification/README.md).

## Build and verify the conditional result

Install [elan](https://github.com/leanprover/elan) and use the Lean version
pinned in [lean-toolchain](lean-toolchain). From the project root run

```sh
git submodule update --init --depth 1
lake exe cache get
lake build CanonicalRingChallenge CanonicalRingChallengeSolved
lean --run scripts/compare_canonical.lean
lake env lean -j1 scripts/audit_canonical.lean
```

The submodules pin [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks)
and the [resolution port](Resolution/lakefile.toml). The local
[Stacks configuration](Stacks/lakefile.toml) selects eight proof overrides
and two files that rename a conflicting lemma. The first build of the
solution compiles a large part of Stacks.

The comparison checks the theorem statements and resolution definitions.
The audit traverses the solution's compiled proof dependencies and allows
only `propext`, `Classical.choice`, and `Quot.sound`.

## BCHM development

[Main.lean](Main.lean) contains the broader positive-characteristic analogue
of BCHM Theorem 1.2. Its original proof uses an admitted external resolution
theorem. See [INTEGRATION.md](INTEGRATION.md) for that development's build
and audit instructions.
