# Finite generation in positive characteristic

This Lean project studies the canonical ring of a smooth projective integral
variety of general type over an algebraically closed field of characteristic
`p > max(5, dim X)`, and proves that it is finitely generated. There are two
versions. The conditional theorem assumes strict log resolution over fields with
finite Frobenius. The unconditional theorem replaces that assumption with a
[formal proof of it](UNCONDITIONAL.md).

**Status:** both versions compile with Lean 4.37.0-rc1, without errors and with only
the three standard axioms. A second checker, `con-leche`, accepted the whole
unconditional proof. It has not yet been certified by the sandboxed comparator.
See the [results](verification/published/README.md).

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
[Stacks configuration](Stacks/lakefile.toml) selects four proof overrides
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
