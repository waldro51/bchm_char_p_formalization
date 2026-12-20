# Comparator test, unconditional

This branch adds the resolution-of-singularities library to the project so
that the canonical ring theorem can be certified with no hypothesis:

> The canonical ring of a smooth projective variety of general type over an
> algebraically closed field of characteristic `p > max(5, dim X)` is
> finitely generated.

**It does not build yet, and nothing on this branch has been built.** The
library is written for Lean 4.33.1. This project is on Lean 4.37.0-rc1. The
library has to be ported before the run below can succeed.

## What is on this branch

| | |
|---|---|
| Challenge (trusted) | `CanonicalRingUnconditional.lean`. It is `CanonicalRingChallenge.lean` with the resolution hypothesis deleted and nothing else changed. Mathlib only. It no longer mentions resolution. |
| Solution (not trusted) | `CanonicalRingUnconditionalSolved.lean`. One line: the conditional theorem applied to the library's resolution theorem. |
| Config | `comparator-unconditional.json` |
| The library | Added to `lakefile.toml` and `lake-manifest.json` at its published commit `f9d0f3ea45aa`. |
| A rename | The project's stand-in copy of the resolution statement moved from namespace `Desingularization` to `ResolutionInput` (7 lines in 3 Lean files, plus the audit scripts). The library uses the name `Desingularization` itself, and the two cannot be imported together otherwise. |
| Resolution alone | `comparator/resolution/`: a separate project that certifies the library's theorem under its own Lean 4.33.1. Independent of the port. |

Intended run, once it builds, on Linux with `bubblewrap`, from a fresh clone:

```sh
git submodule update --init --depth 1
lake comparator --config comparator-unconditional.json
```

## What was tested

Small probes in scratch copies, under this project's Lean 4.37.0-rc1 and
Mathlib. None of them is a build of this project or of the library.

| Question | Answer |
|---|---|
| Does the library's `Statements.lean` compile unchanged? | Yes. |
| Is the hypothesis of the conditional theorem the library's statement? | Yes: `CanonicalResolution.LogResolutionFFiniteField = Desingularization.LogResolutionFFiniteField` holds by `rfl`. |
| Can a `module` file of this project import the library? | No: `cannot import non-module ... from module`. So the solution file is not a `module`, and the stand-in in `BCHM/Session2/ResolutionExternal.lean` cannot simply be replaced by an import. |
| Can the conditional proof and the library be imported into one file? | Not while both define `Desingularization.*`: `environment already contains 'Desingularization.LogResolutionOver'`. Hence the rename. The rename itself has not been compiled. |
| Do the library's proofs compile? | Not all. Of the first 126 modules tried, all of them files that depend only on Mathlib, 102 compiled and 24 failed (19%). Typical errors: `Unknown constant Polynomial.coeff`, changed `TFAE` syntax, type mismatches from Mathlib changes. Stopped there. |

## What remains

1. **Port the library.** 13,291 of its modules are needed for this one
   theorem. A fifth of the first layer fails, and every failure blocks the
   files above it, so the amount of work is unknown until it is tried. The
   port belongs in a fork of the library; then point the `require` in
   `lakefile.toml` at the fork.
2. **Build and fix the wiring.** Untested points: the rename, and whether
   the statement in the solution file elaborates to exactly the same term as
   in the challenge, since the solution sees more of Mathlib.
3. **Run the comparator.**

All three need a machine far larger than a laptop.

## Without a port

Two separate certificates are possible today, given hardware: the
conditional theorem (branch `conditional-comparator`, Lean 4.37.0-rc1) and
resolution alone (`comparator/resolution/`, Lean 4.33.1). They are checked
under two different versions of Lean and Mathlib. What joins them would be
the matching text of eleven definitions, read by a person, and not a kernel
check. That is weaker than the unconditional test this branch aims at.
