# Comparator test: resolution of singularities, on its own

This directory is step one towards an unconditional comparator test of the
canonical ring theorem. It tests the one statement our proof assumes, and
nothing of ours:

```lean
theorem Desingularization.logResolutionFFiniteField : LogResolutionFFiniteField
```

In words: over a field `k` of characteristic `p` whose Frobenius is finite,
every reduced, separated, finite type `k`-scheme has a strict log resolution
along any nowhere dense closed set containing its singular locus.

It is a separate Lake project because the resolution library is on
Lean 4.33.1 and a different Mathlib from the rest of this repository
(Lean 4.37.0-rc1). The two cannot be imported into one build yet.

## What a pass would mean

The comparator accepts only if all three hold:

1. **Same statement.** The theorem in `Solution` has the same name and type
   as the one in `Challenge.lean`, and every definition that type mentions,
   all the way down into Mathlib, is identical in both as a kernel term.
2. **No extra axioms.** The proof uses only `propext`, `Quot.sound`,
   `Classical.choice`.
3. **Kernel replay.** The proof and everything it depends on is rechecked by
   the Lean kernel from an export, without loading the solution's `.olean`
   files.

## What is trusted and what is not

| | |
|---|---|
| Trusted, to be read by a person | `Challenge.lean`: 11 definitions and one theorem statement |
| Trusted, standard | Lean 4.33.1, Mathlib at `0df444a360ea`, the comparator, `lakefile.toml`, `lake-manifest.json` |
| **Not** trusted | The resolution library itself (38,410 files, anonymous author), `Solution.lean`, `SolutionUpstream.lean` |

`Challenge.lean` imports Mathlib only. It is generated, not hand written:
`scripts/extract_challenge.py` cuts the file header and the 11 definitions
byte for byte out of upstream `Desingularization/Statements.lean`. Because of
point 1 above, the comparator then confirms on its own that these 11
definitions are the ones the library's proof is about.

The same 11 definitions appear, with the same text, as the hypothesis
`CanonicalResolution.LogResolutionFFiniteField` in
`CanonicalRingChallenge.lean` at the top of this repository.

## Files

| File | Role |
|---|---|
| `Challenge.lean` | The statement, with `sorry`. The only file a reviewer has to read. |
| `Solution.lean` | Proof, slim: imports only what this result needs (13,291 upstream modules) and repeats the three lines of upstream `Main.lean` that derive it. |
| `SolutionUpstream.lean` | Proof, as shipped: `import Desingularization.Main` and nothing else (27,455 upstream modules). |
| `NegativeControl.lean` | A `sorry` proof stated with upstream's own definitions. Must be rejected. |
| `comparator.json` | Config for `Solution`. |
| `comparator-upstream.json` | Config for `SolutionUpstream`. |
| `comparator-control.json` | Config for `NegativeControl`. |
| `run.sh` | Builds the comparator, fetches dependencies, checks the challenge against upstream, runs. |
| `scripts/extract_challenge.py` | Generates and checks `Challenge.lean`. |

Pins: resolution library
`CBirkbeck/resolutionOfSingularities@f9d0f3ea45aac15c4ff1b89bf742a005a3d52b92`;
comparator `leanprover/comparator@3927ad383f20` (tag `v4.33.0`), built with
Lean 4.33.1. Lean 4.33.1 is older than the built-in `lake comparator`
(v4.35.0), so the standalone tool is used.

## Running it

Needs Linux with [`landrun`](https://github.com/Zouuup/landrun), `git`,
`elan`, `python3`, and no existing `.lake` directory here.

```sh
./run.sh comparator-control.json     # minutes. Must print CONTROL OK.
./run.sh                             # the real run, slim solution
./run.sh comparator-upstream.json    # optional: upstream Main.lean, about twice the build
```

Run the control first. It costs minutes and checks that the challenge
matches upstream and that the harness rejects a bad proof, before days of
compute are spent.

The slim and upstream runs certify the same theorem. The comparator does not
trust either solution file, and the kernel replays the same proof in both.
The upstream variant only adds the fact that the declaration at
`Desingularization/Main.lean:71` is itself the accepted one.

On macOS there is no sandbox. `./run.sh comparator-control.json --no-sandbox`
exercises the harness and proves nothing.

## Status

**The real run has not been done.** Neither solution has been built or
judged. What has been done, on 2026-12-19, on macOS arm64, with Lean 4.33.1
and **no sandbox**:

| Check | Result |
|---|---|
| `lake update` resolves; the nine inherited pins equal the resolution library's own manifest | yes |
| Comparator `v4.33.0` and `lean4export` build with Lean 4.33.1 | yes |
| `Challenge.lean` is byte for byte what the pinned upstream file generates | yes |
| `Challenge.lean` compiles (one warning: `sorry`) | yes |
| Negative control: statement check passes, proof rejected with `Illegal axiom detected: 'sorryAx'` | yes |
| Tamper test: dropping the `¬` in `singularLocus` in a scratch copy of the challenge gives `Const does not match between challenge and target 'Desingularization.singularLocus'` | yes |

So the statement in `Challenge.lean` is, as kernel terms, the statement the
library claims to prove, and the harness tells good from bad on this project.
Whether the library's proof is accepted is what the real run decides.

Not exercised: `landrun`, the `systemd-run` branch of `run.sh`, and
`lake exe cache get` from a completely empty checkout (the dependencies here
were fetched by `lake update`).

## Known risks for the real run

- **Build size.** 13,291 modules, about 1.49 million lines, of machine
  written Lean. Build time and peak memory are unknown.
- **Export size.** This comparator version holds the whole export of the
  proof as one in-memory string and then replays it. For a proof this large
  that may need a lot of RAM, or fail. Not measured.
- **`Solution.lean` has not been compiled.** If it fails, it fails at the
  very end, after the upstream modules are built. `SolutionUpstream.lean`
  avoids that risk at twice the build.
- **Sandbox.** The solution build executes whatever the library's files
  elaborate. Run it on a disposable machine without credentials, even with
  `landrun`.

## What this does not yet give

A pass here certifies resolution under Lean 4.33.1 and Mathlib
`0df444a360ea`. The canonical ring theorem is checked under
Lean 4.37.0-rc1 and Mathlib `6b934b0b2183`. The definitions have the same
text, but nothing here proves they are the same terms across the two Mathlib
versions. Closing that needs one build containing both, which means porting
one side. That is the next step on this branch.
