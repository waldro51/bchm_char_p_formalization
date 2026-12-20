# Is the resolution statement the same in both Lean versions?

**No.** The statement has the same source text in both versions, and each of
its eleven definitions elaborates to the same expression. But that
expression refers to Mathlib and Lean definitions by name, and those were
restructured in between: `Set`, the basic algebra classes, and `Decidable`.
Sets, topology, rings, ideals and schemes all sit above those. The
comparator compares all the way down.

Consequences:

- The library's finished proof cannot be handed to the comparator under the
  new version as it stands. It proves the old statement, and the comparator
  would not accept that as the new one.
- This holds for any theorem, not only this one. The comparator always
  compares a fixed list of kernel primitives, and six of them differ between
  the two Lean versions. See "Result".
- No change that was read alters mathematical content. They are changes of
  representation. About 120 of roughly 800 changed constants were read;
  this is a reading, not a machine check.
- No route to a single machine check of the unconditional theorem is known
  to be smaller than porting the library's source. One untested alternative
  is described under route 3.

What to do next:

1. Run the resolution check under Lean 4.33.1 (`../resolution/`). It has
   never been run, and every route below assumes it passes. It is not a
   small step: it builds 13,291 library files on Linux and replays the
   proof, and its time and memory are unknown. It is also one half of the
   two-certificate option.
2. Choose between porting the library (the same 13,291 files) for one
   machine check, and two separate certificates joined by a person.

Side finding, already applied: the unconditional solution file must not
type the statement again. See "Wiring check".

Measured on 2026-12-20. Reproduce with `./run.sh`.

All programs and reviews mentioned in this report were produced by AI agents
in one working session. No person has reviewed the tool or the conclusion.

## Terms

| Term | Meaning |
|---|---|
| The library | The resolution-of-singularities library, at commit `f9d0f3ea`. Lean 4.33.1. |
| The statement | `Desingularization.LogResolutionFFiniteField` from the library's `Statements.lean`. It is built from ten other definitions in that file. "The eleven definitions" means these ten and the statement. |
| Conditional theorem | `CanonicalRingChallenge`: finite generation of the canonical ring, with the statement as its first hypothesis. Its challenge file is `CanonicalRingChallenge.lean`, which restates the eleven definitions in its own namespace `CanonicalResolution`. Lean 4.37.0-rc1. |
| Unconditional theorem | The same with the hypothesis deleted. Challenge `CanonicalRingUnconditional.lean`, solution `CanonicalRingUnconditionalSolved.lean`. Needs the library under Lean 4.37. |
| Comparator | `lake comparator`, built into Lean from v4.35.0. It accepts a solution if its theorem has the challenge's name, universe parameters and type; every constant below the theorem's statement, and below a fixed list of kernel primitives such as `Nat.div` and `String`, is equal in both; only permitted axioms are used; and the proof passes the kernel. Under Lean 4.33.1 the standalone `leanprover/comparator` (tag v4.33.0) is used instead. |

## The question

The library is published as a proof of the statement under Lean 4.33.1 and
Mathlib `0df444a3` (master of 10 August 2026 plus a toolchain bump). This
project has not yet built or checked that proof. This repository assumes the
same statement under Lean 4.37.0-rc1 and Mathlib `6b934b0b` (2 December
2026, 3,020 commits later). The library's source does not all compile under
the newer version.

One way around that would be to never recompile it. Lean 4.37 provides
`lake comparator --solution-from-export`, for a solution that was built
elsewhere and exported as kernel terms. The library's proof could be built
and exported under Lean 4.33.1 and handed over that way, as the solution to
a challenge for resolution alone (`../resolution/Challenge.lean` compiled
under Lean 4.37). The comparator would then require the statement, and
every constant it is defined from, to be equal in that export and in that
challenge. This directory measures whether they are.

That is the least that has to hold. A single check of the unconditional
theorem would need the old export and the conditional proof in one export,
so every constant the two share would have to be equal as well.

## Method

1. Compile one file, `../resolution/Challenge.lean` (the eleven definitions,
   byte for byte from the library), in each version. No library is built.
2. Export the statement and everything it depends on as kernel terms, with
   the exporter of each version. The export files hold more than that:
   25,577 and 26,111 constants, proofs included.
3. Compare with `closure_diff.py`. It takes the closure of the statement:
   every constant it mentions, every constant those mention, and so on.
   Definitions count with their bodies, theorems with their statements only.
   Each constant gets one of five verdicts.

| Verdict | Meaning |
|---|---|
| identical | Same name, same term, and everything below it is the same. |
| renamed | Same term, all the way down, under another name. |
| root | Its own term differs from the constant of the same name. |
| derived | Its own term is the same; something below it changed. |
| only | No constant of that name in the other closure. It may still exist unchanged in the other version, outside the closure. |

The comparison is syntactic: two terms that are different but
definitionally equal count as different.

The tool ignores binder names, binder annotations, metadata, the names of
universe parameters (it compares them by position) and reducibility hints.
None of these changes what a term means. The comparator is stricter: below
the statement it also compares universe parameter names, hints and the
proofs of theorems. So a "different" here is a "different" for the
comparator, and `identical` here is an upper bound for it. One reviewer
counted 53 of the 1,094 `identical` constants that differ in universe
parameter names.

The verdicts are defined precisely in `SPEC.md`.

## Result

| | Old (Lean 4.33.1) | New (Lean 4.37.0-rc1) |
|---|---:|---:|
| Constants in the statement's closure | 4,895 | 4,877 |
| identical | 1,094 | 1,094 |
| renamed | 16 | 14 |
| derived | 2,981 | 2,981 |
| root | 652 | 652 |
| only | 152 | 136 |
| Statement is the same all the way down | no | no |

All eleven definitions, the statement among them, are `derived`, and so are
the three auxiliary theorems Lean generates for them. Their own terms are
the same in both versions. They differ only through what lies below them.

For the comparator only the last row matters, and it is a plain no. The
other rows say how much of what the statement is built from is shared:

| Measure, old side | Share |
|---|---:|
| Own term unchanged (identical, renamed or derived) | 84% (4,091 of 4,895) |
| Unchanged all the way down (identical) | 22% (1,094 of 4,895) |

Part of the change is incidental. One reviewer's script recomputed
"unchanged all the way down" after erasing two kinds of side material. Its
own figure for the row above is 23%.

| Erased before comparing | Closure shrinks to | Unchanged all the way down |
|---|---:|---:|
| The tactic scripts stored in `autoParam` fields | 4,714 | 34% (1,616) |
| Also `optParam` default values and proof terms inside definitions | 2,797 | 42% (1,187) |

Even on that last reading more than half changed, and that half contains
sets, the algebra classes, topology and everything about schemes.

**The kernel primitives differ too.** Whatever the theorem, the comparator
compares a fixed list of constants the kernel treats specially, with
everything below them (`primitiveTargets` in Lean's `Lake/CLI/Check.lean`).
Fifteen of them are in the measured closure. Nine are identical: `Nat`,
`List`, `Char`, `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.beq`,
`Nat.ble`. Six are `derived`: `Nat.div`, `Nat.mod`, `Nat.gcd`, `String`,
`String.ofList`, `Char.ofNat`. Their own terms are unchanged; they sit above
constants that changed in Lean itself, `Decidable` among them. So no export
built under Lean 4.33.1 can pass a challenge built under Lean 4.37, whatever
it proves.

## What changed at the bottom

Reach is the number of constants in the old closure that depend on the
constant, counting its own constructors and recursor. "Old terms still fit"
says whether a term written against the August form would typecheck against
the December form. It was judged by reading the two forms. No kernel was run.

These eight have nothing changed below them:

| What | August form | December form | Source | Reach | Old terms still fit |
|---|---|---|---|---:|---|
| `Set` | definition `α → Prop` | structure with one field, constructor `Set.ofPred` | Mathlib #41506, 13 Oct | 1,833 | no |
| `AddZeroClass`, `MulOneClass` | extend `AddZero` / `MulOne`; 3 fields | extend `Zero` and `Add` / `One` and `Mul` directly; 4 fields | Mathlib #42599, 24 Aug | 1,418 / 1,384 | no |
| `Distrib` | two equations as fields | extends `LeftDistribClass`, `RightDistribClass` | Mathlib #46710, 29 Nov | 987 | no |
| `∩` and `∪` on sets | `Inter.inter`, `Union.union` | `Min.min`, `Max.max` | Mathlib #42316, 31 Oct | 778 / 489 | no: the old instances `Set.instInter`, `Set.instUnion` are gone |
| `Decidable` | two constructors `isFalse`, `isTrue` | one constructor `intro (decide : Bool) (reflects_decide)` | Lean #8309, merged 20 Aug, first in v4.35.0-rc1 | 3,283 (see below) | no |
| `WithTop` order | defined through `WithBot`'s `<` | its own inductive types | Mathlib #42622, 4 Sep | 71 (`WithBot.LT`) | no |
| `WellFoundedLT` | structure `IsWellFounded` | plain `WellFounded` | Mathlib #42351, 11 Sep | 24 (`IsWellFounded`) | no |
| `WellFounded.fixF` | recursion on `Acc` | through `FixGraph` and choice | Lean #14892, 14 Oct, first in v4.37.0-rc1 | 39 | no |

These four sit above other changes:

| What | August form | December form | Source | Reach | Old terms still fit |
|---|---|---|---|---:|---|
| `Monoid`, `AddMonoid` | 7 fields, with parent `toSemigroup` | 8 fields: `toOne`, `toMul`, `mul_assoc` directly, no `toSemigroup` | Mathlib #42599, 24 Aug | 1,310 / 1,664 | no |
| `≤` on set-like types | `LE.ofSetLike` | `LE.ofMembership` | Mathlib #42666, 15 Sep | 537 | no |
| `TopCat.Presheaf` | definition with its own category instance | abbreviation; the instance is deleted | Mathlib #46623, 30 Nov | 327 (the instance), 284 (`stalk`) | no where the old instance is named; unclear for `stalk` |
| Morphism types `TopCat.Hom`, `CommRingCat.Hom` | private constructor `mk` | constructor `_mkInternal` | Mathlib #42877, 3 Sep | 371 / 323 | no |

The tool's full list of changed constants with nothing changed below them
has 61 entries on the old side and 40 on the new side.

**`Decidable` reaches further on paper than in substance.** Its count of
3,283 comes almost entirely from tactic text. A structure field with a
default proof stores the tactic as syntax, syntax contains strings, and
string handling uses `Decidable`. With that text erased, 321 constants
depend on `Decidable` (one reviewer's count). The changes that carry the
mathematics are `Set` and the algebra classes.

**Many of the 652 `root` verdicts overstate.** `root` means the term
differs, not that anyone edited the source:

- `Ring`, `CommRing` and `Field` have byte-identical source in both
  versions. They are `root` because their fields are reached by a different
  path (`Monoid.toMul m` where it was `Semigroup.toMul (Monoid.toSemigroup m)`).
- `TopologicalSpace` and `Filter` have byte-identical source. They are
  `root` because `s ∩ t` now elaborates to `Min.min`.
- `Semiring` has byte-identical source. Its fields changed because its
  parents `Monoid` and `Distrib` did.
- 325 of the 652 are auto-numbered auxiliaries such as `X._proof_3`, some of
  which merely changed number.
- Of the 42 `root` inductive types, 7 changed their number of constructors
  or fields: `AddMonoid`, `AddZeroClass`, `AlgHom`,
  `ConditionallyCompleteLinearOrderBot`, `Decidable`, `Monoid`,
  `MulOneClass`.

One reviewer's script finds 282 of the 652 (43%) become equal once renames,
instance paths and the `∩`/`∪` change are normalised away. A hand reading of
60 sampled constants put the overstated share at 53%.

## The notions the statement is about

| Verdict | Notions |
|---|---|
| identical | `Nat`, `Eq`, `Bool`, `List`, `Quot`, `Subtype`, `Membership`, `Finset`, `Multiset`, `Fact`, `WithBot`, `ENat`, `Quiver`, `CategoryStruct`, `Classical.choice` |
| root, source changed | `Set`, `Decidable`, `AddZeroClass`, `MulOneClass`, `Monoid`, `AddMonoid`, `Distrib` |
| root, source unchanged, fields changed through its parents | `Semiring` |
| root, source unchanged, only instance paths or `∩` differ | `Ring`, `CommRing`, `Field`, `TopologicalSpace`, `Filter` |
| derived | `Category`, `Functor`, `Iso`, `TopCat`, `CommRingCat`, `Module`, `Algebra`, `Submodule`, `Ideal`, `Ideal.span`, `IsLocalRing`, `IsRegularLocalRing`, `ringKrullDim`, `Opens`, `IsOpen`, `IsClosed`, `LocallyRingedSpace`, `Scheme`, `Scheme.Hom`, `Spec`, `IsOpenImmersion`, `IsClosedImmersion`, `IsProper`, `IdealSheafData`, `CharP` |

No constant in the `AlgebraicGeometry` namespace is identical. There is no
part of the closure that is both unchanged and enough to state the theorem.

## Control: the same statement typed twice in one version

`CanonicalRingChallenge.lean`, the conditional challenge, restates the
eleven definitions. Compared with `Challenge.lean` in the same Lean 4.37
environment:

| | `Challenge.lean` | `CanonicalRingChallenge.lean` |
|---|---:|---:|
| Constants in the closure | 4,877 | 4,867 |
| identical | 4,853 | 4,853 |
| Same term under the other namespace | 8 | 8 |
| No counterpart | 16 | 6 |
| Statement is the same all the way down | no | no |

Six of the eleven definitions are the same term in both files. Five differ:
`idealAt`, `IsBlowup`, `IsStrictLogResolution`, `LogResolutionOver` and
`LogResolutionFFiniteField`.

The five differ only in which type-class instance the elaborator picked.
`Challenge.lean` takes the supremum of ideals in `idealAt` through
`CompletePartialOrder`, and the arrows of the category of schemes in
`IsBlowup` through `ReflQuiver`. `CanonicalRingChallenge.lean` uses neither.
The two statements are still equal by `rfl`. That was checked in a separate
probe under Lean 4.37 and is not part of `run.sh`.

The two file headers differ in their imports (all of Mathlib against
thirteen modules), in `module` and `@[expose] public section`, and in what
they open. Which of these causes the different instances was not
established, here or in the next section: the stand-in there differs from
its challenge in imports, `module` and `@[expose] public section` at once.
The next section shows that the mismatch occurs in a file shaped like the
solution, which is what matters for the plan.

## Wiring check: the unconditional solution must not retype the statement

The unconditional challenge has thirteen imports. Its solution imports
13,291 files of the library, and through them all of Mathlib (the library's
`Statements.lean` begins with `import Mathlib`). `new/WiringProbe.lean`
stands in for that solution: it imports all of Mathlib and states the
theorem in two ways. Each was compared with the challenge's theorem, in
Lean 4.37.

| How the stand-in states the theorem | Same term as the challenge |
|---|---|
| The statement typed again | no |
| `type_of%` of the conditional theorem applied to resolution | yes: the same type, and the other 6,595 constants of its closure identical |

Typed again, the arrows of the category of schemes go through `ReflQuiver`,
as in the control. By the comparator's rule that solution would be rejected
although its source text is identical. For the second row, a reviewer
checked that the two types also agree in universe parameter names and
binder annotations, which the tool ignores. The comparator itself was not
run.

`CanonicalRingUnconditionalSolved.lean` was written the first way. It now
uses `type_of%`.

Limits of this check:

- It was made on a stand-in. The solution file itself cannot be compiled
  before the library is ported.
- The stand-in uses `sorry` for the conditional proof and for resolution.
  Its resolution has exactly the type the conditional theorem expects. The
  real one has the library's type, a different term that is accepted by
  unfolding. If that step failed the file would not compile; it cannot
  change the theorem's type.
- The stand-in reads the type from the conditional challenge. The solution
  reads it from the conditional solution, `CanonicalRingChallengeSolved.lean`.
  The result carries over if those two state the theorem as the same term.
  The project's `scripts/compare_canonical.lean` checks that. It needs a
  build and has not been run on this branch.

## What this means for the plan

Before anything else: run `../resolution/` under Lean 4.33.1. It tests
whether the library's proof passes the kernel with the three standard
axioms. It has not been run, and every route assumes it.

Options, in order of preference.

| | Route | Machine-checked at the end | Size |
|---|---|---|---|
| 1 | Port the library's source to Lean 4.37. Then run the unconditional comparator test on branch `unconditional-comparator`. | Everything, in one check. | 13,291 of the library's 38,410 files, 1.49 million lines. A trial build was stopped after 126 files, of which 24 failed (19%). 106 of them are among the 264 that depend only on Mathlib (22 failed); the other 20 sit just above (2 failed). They were not chosen at random. Almost nothing is known about the layers above. |
| 2 | Two certificates: the conditional theorem under Lean 4.37, resolution alone under Lean 4.33.1 (`../resolution/`). A person certifies that the hypothesis of one is the conclusion of the other. | Each half. The link is not. | Hardware only. Neither half has been run yet. The two come from two comparator programs (built-in and standalone). The eleven definitions have the same text, byte for byte, in the library, in `../resolution/Challenge.lean` and in `CanonicalRingChallenge.lean`. The reader must also trust that the 225 definitions and 48 inductive types below them whose own term changed, or which have no counterpart, kept their meaning. |
| 3 | Replay with substitution: re-check the old proof terms against the new definitions, taking the new definition wherever a name exists in both versions. | Everything, if it works. | Unknown. The judge exists (`--solution-from-export`). No translator is known, and none was searched for. `Set` is the likely obstacle: an old term that uses a set as a function does not typecheck against the new `Set`. |
| 4 | Load the old world under a prefix and prove a bridge to the new statement. | Everything. | A second formalization. 150 changed inductive types that carry data would each need an equivalence. 457 changed constants depend on `Classical.choice`, schemes among them (stalks are chosen colimits), so the two copies of scheme theory agree only up to isomorphism. |

On route 1:

- The library's author is anonymous. Asking for a port means asking the
  people who distribute it.
- A port can be staged at Mathlib's toolchain bumps (v4.34.0, v4.35.0,
  v4.36.0), one group of changes per stage, at one full build per stage.
- The target moves. This project is pinned to a release candidate. Stacks
  upstream moved to Lean v4.37.0 on 16 December 2026.
- The library and Stacks both declare
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_mul`, with different
  statements, and the solution imports both. Lean refuses such an import.
  One side has to rename it. Found by a text scan; see `UNCONDITIONAL.md`.
- No time or hardware estimate exists for any route.

On route 3, the two reviewers who were asked to refute the conclusion
differ. One judged it blocked at `Set` and harder than the port. The other
judged that the measurement does not rule it out and counted few visibly
affected terms: of the 25,577 old constants, 7 visibly use a set as a
function, and 387 (1.5%) visibly use a constructor, recursor or projection
whose shape changed. Both counts are lower bounds. (In August `Set.ofPred`
already existed, as an ordinary function that returns its argument, and
Mathlib built sets through it. In December the same name is the
structure's constructor.)

Route 3 has a test that needs no compilation, only a script to match names
and a kernel run. Nobody has written or run it. The old export holds 16,315
Mathlib theorem proofs. By one reviewer's count 12,752 of them (78%) are
already the new proof term once constants are matched by name. The test is
about the other 3,563: how many typecheck against the new definitions. A
good result would say nothing yet about the library's own proofs, which are
not in the export.

Not pursued:

- **Handing over the old export unchanged.** This is what the measurement
  rules out.
- **Meeting at an intermediate Mathlib.** The changes that break old terms
  land from 24 August to 30 November, and smaller changes to the closure
  start on 11 August, one day after the library's Mathlib. Every
  intermediate commit leaves work on both sides.
- **Moving this project back to Lean 4.33.1.** Not examined beyond this:
  the project builds on Stacks (17,649 modules used, plus 2,248 of its own),
  and Stacks was first published on 4 November 2026 on Lean v4.34.0-rc2. It
  never existed on Lean 4.33.1, so it would have to be moved back as well.
- **Restating the theorem within Mathlib's vocabulary to avoid the changed
  notions.** It needs schemes, and schemes need `Set` and rings. A statement
  in raw terms, without schemes, could be the same in both versions. That
  would still not let the old export through, because of the kernel
  primitives ("Result"), and connecting such a statement needs two new
  formalizations. One reviewer proposed this; its size is a guess.

## How far to trust the measurement

What supports it:

- The exports come from the exporter of each version: `lean4export` at
  `15f6055e` for Lean 4.33.1, and the `leanexport` shipped with Lean 4.37.
- `closure_diff.py` has 128 unit tests. Diffing a file against itself gives
  all identical. Mutating one constant is detected at that constant.
- A second program was written from `SPEC.md` without sight of the first.
  With the tool in letter-of-the-spec mode (`--spec-literal`) the two agree
  on the verdict of every constant, on all four pairs of files. On 1,500
  generated cases none gave a different result (1,406 agree, 85 are rejected
  by both as malformed, 9 by the tool alone).
- The tool's default mode, which produced the numbers above, goes beyond the
  specification in a few places (support constants for numeric and string
  literals, a stricter treatment of types that look alike). There the two
  programs differ slightly: 4,895 against 4,885 constants, 1,094 against
  1,087 identical. The default numbers were recomputed by a third program.
- The third program recomputed the result, reach and control tables, and a
  fourth pass recomputed them again from the final run's output.
- Three adversarial reviews of the tool found ten defects. All were fixed
  before the final run.
- Two reviewers were asked to refute the conclusion. Both answered that
  handing over the old proof unchanged is ruled out. They differ on route 3.
- Pull request numbers, titles and dates were checked against the public
  repositories.

What limits it:

- The comparison is syntactic. It shows the terms differ. It does not show
  how much of the difference a kernel would see through.
- No kernel was run on old terms against new definitions. The column "old
  terms still fit" is a judgment from reading.
- "No change alters mathematical content" rests on about 60 bottom-level
  changes traced to their pull requests and 60 of the 652 `root` constants
  inspected by hand. The rest were classified by script only.
- Equality is by 160-bit hash. Every pair the hashes call equal is then
  compared term by term.
- These figures each come from one reviewer's own script and were not
  recomputed: 34%, 42%, 53 universe-name differences, 321, 282, 150, 457,
  7, 387, 78%, the 264 first-layer files, and the split of the 126 trial
  files into 106 and 20.
- The library's own proofs are not in the exports. Only the statement's
  closure was measured.
- The second and third programs are not in this directory.
- `run.sh` in its final form was run once, on macOS (arm64), in an empty
  directory with an empty download cache. Its three exports for the
  measurement and the control are byte for byte those of the first, manual
  run. It has not been run on Linux.

## Reproduce

```sh
./run.sh                                   # needs elan, git, python3
python3 -I -m unittest discover -s tests   # the tool's own tests
```

`run.sh` clones Mathlib twice, downloads the prebuilt Mathlib for each
version (about 0.5 GB each, 15 GB of disk once unpacked), builds two small
tools (the exporter for Lean 4.33.1 and Mathlib's cache fetcher) and
compiles five small files. It stops if Mathlib would have to be compiled
from source. The comparison takes about 15 seconds and 1.2 GB of memory.

To look at one constant in an export:

```sh
python3 -I closure_diff.py show work/out/old.ndjson Set
```
