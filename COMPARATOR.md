# Comparator test, conditional on resolution

A successful run of `comparator.json` certifies the canonical ring
theorem **assuming** resolution of singularities:

> If strict log resolution holds over fields with finite Frobenius, then the
> canonical ring of a smooth projective variety of general type over an
> algebraically closed field of characteristic `p > max(5, dim X)` is
> finitely generated.

Resolution is a hypothesis written into the statement. It is not proved and
it is not an axiom.

| | File |
|---|---|
| Challenge (trusted, read by a person) | `CanonicalRingChallenge.lean`: Mathlib only, 122 lines, proof is `sorry` |
| Solution (not trusted) | `CanonicalRingChallengeSolved.lean` and everything it imports |
| Config | `comparator.json` |

## What a pass means

1. The theorem `CanonicalRingChallenge` in the solution has the same type as
   in the challenge, and every definition that type mentions, down into
   Mathlib, is identical in both.
2. The proof uses only `propext`, `Quot.sound`, `Classical.choice`. In
   particular no `sorry`, and not the admitted resolution theorem in
   `BCHM/Session2/ResolutionExternal.lean`.
3. The Lean kernel rechecks the proof from an export.

## Running it

Linux with `bubblewrap`, not as root, from a fresh clone with no `.lake`:

```sh
git submodule update --init --depth 1
lake comparator
```

`lake comparator` is built into the pinned Lean 4.37.0-rc1 and reads
`comparator.json`. Add `--paranoid` to also run the external checkers that
ship with Lean.

## Cost

It builds from source, without the Mathlib download cache: the part of
Mathlib the project uses, 17,649 Stacks modules, and 2,248 modules of this
project. This needs a large machine.

## Status

The proof compiles. See the [results](verification/published/README.md). The
sandboxed comparator has not been run for this target.

## What this does not give

The theorem stays conditional. See [UNCONDITIONAL.md](UNCONDITIONAL.md) for
the separate run that supplies a proof of resolution.
