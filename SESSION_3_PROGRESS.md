# Session 3 · Divisors, valuations and flips

## Integration on 19 December

[25](BCHM/Valuations.lean) now uses regularity of the pullback on
the normal source, by the criterion proved there. The six early applications
listed below have been revised to use induction inputs. [FloorComparisons](BCHM/Session3/FloorComparisons.lean)
assembles finite generation and the systems estimates before the program
advances to the next dimension.
The [integrated build and proof audit](INTEGRATION.md) passed. The only admission is the external log resolution theorem.

## Historical session report

[Assignment](sessions/3.md) · Lean 4.37.0-rc1 · 195 statements

**194 of 195 statements have proof bodies. The one exception is false.**
The only direct admission in the six assigned files and BCHM/Session3 is
[25, regularOrderBound](BCHM/ValuationsSteps.lean#L102). There are no other
unfilled assignments. A full build and a final transitive axiom audit depend
on Sessions 2 and 4 updating the six calls below.

## Statement 25

The hypothesis tests Weil order on a possibly nonnormal base. It can miss a
pole on a branch. For the affine node y² − xy − x³ = 0, write x = t(t−1)
and y = tx on its normalization. Both quotients by y and by y−x give
k[x]/(x³). The function y/(y−x) = t/(t−1) has order 3−3 = 0 downstairs
and is a unit off the node. Its orders on the two branches are 1 and −1.
With zero boundary on the smooth normalization, the latter prime has
discrepancy 1, contradicting the asserted nonnegativity.

[Graphs.Nodal.counterexample](BCHM/Session3/ValNodal.lean#L339) uses the
equivalent subring of functions with equal values at 0 and 1, and the
negative of that rational function. Lean checked the counterexample
standalone and in a combined test. Both audits found only `propext`,
`Classical.choice` and `Quot.sound`.

The exact replacement for the faulty hypothesis is
`IsSection (0 : Divisor X) ⊤ 1 (a.pull f)` on the normal source. The
[proved equivalence](BCHM/Valuations.lean#L59) shows this condition
is necessary and sufficient. Two other sufficient hypotheses are
[a global regular section](BCHM/Session3/ValOrder.lean#L172) or
[normality of W](BCHM/Session3/ValOrder.lean#L196). Both sufficient conditions have
proofs. The original statement is unchanged. The compactness argument uses
[rational_order_bound](BCHM/Session3/ValOrder.lean#L159) for a function and
its inverse, independently of 25.

## Six calls to adapt in Sessions 2 and 4

The unconditional theorems now come after the induction. These are the six uses still present in the 05:58 source scan. For the earlier proofs, let `n` be the current ambient dimension, `dim` the corresponding dimension equality, and `ih : Through.{u} p (n-1)` the smaller-dimensional program. Pass these inputs through the callers. Importing the unconditional declarations back into these modules would create a cycle.

| Caller | Earlier result to use |
|---|---|
| [Session 2, ResolutionFan.semiOfZero](BCHM/Session2/ResolutionFan.lean#L77) | Replace the generation prefix by `Graphs.generateFloorOfThrough hp hd D.factorial dim ih`. Keep the arguments from `D.f.f` onward. |
| [Session 2, WallNumbers.contract](BCHM/Session2/ComparisonWall.lean#L40) | Use `Graphs.generateFloorOfThrough hp range A.factorial dim ih` with the arguments starting at `A.π.f`. |
| [Session 2, ResolutionWallExists.source](BCHM/Session2/ResolutionWallExists.lean#L48) | Use `Graphs.generateFloorOfThrough hp hd T.fac dim ih` with the arguments starting at `A.g.f`. |
| [Session 4, source_floor](BCHM/Session4/DirSpread.lean#L22) | Use [source_floor_of_through](BCHM/Session4/DirSpreadCore.lean#L132) with `hp r hr ih dim hc hu hd ha`. Its callback is `fun D hd he _ _ _ t hc d => D.stratum_of_through hp ih hd (he.trans dim) t hc d`. This replaces the induction on `d`. |
| [Session 4, floorWallAtThreshold](BCHM/Session4/ExRayWallCore.lean#L29) | Use `Graphs.contractFloorOfThrough hp hr s.fac dim ih` followed by the arguments from `s.π`. Use `Graphs.floorLengthOfThrough hp hr dim ih s.fac` for the length bound. [markedWallOfThrough](BCHM/Session4/ExFloorModification.lean#L33) already uses both. |
| [Session 4, flipAlongFloor](BCHM/Session4/ExFloorFlip.lean#L39) | Pass `F : Graphs.FloorsAt k p n` from the current step. Use `(F.prime hr dim a S K H hFloor v hv hreg hdom).2` with the same point-base isomorphism. This produces the [PrimeFloorAt](BCHM/Session4/ExFloorModification.lean#L28) input for `flipAlongFloorOfPrime`. |

Use `BCHM.Session3.GStepsFloor` for all three Session 2 calls. Session 4 has separated early proofs in DirSpreadCore and ExFloorModification. Their inputs come from `BCHM.Session3.GStepsHorizontalThrough`, `GStepsContract` and `GStepsLengthBelow`. Build the comparison from the previous program and current generation before supplying `FloorsAt` from `DimensionStep`. Keep unconditional wrappers downstream of the induction, or thread the indicated inputs through any remaining early uses. Session 3 did not edit the callers.

## Dimension induction

- [GStepsGeneration](BCHM/Session3/GStepsGeneration.lean#L24) uses the smaller-dimensional program on the normalization of the floor. The presence of a prime rules out dimension zero.
- [FloorConclusions](BCHM/Session3/FloorConclusions.lean#L105) derives stratum avoidance using factorializations and finiteness on the lower-dimensional strata. Its [prime-floor result](BCHM/Session3/FloorConclusions.lean#L169) uses descending induction on the smooth base dimension with total dimension fixed. Larger bases give isolation in the generic fibre.
- [DimensionStep](BCHM/Session3/DimensionStep.lean#L68) constructs the current floor results before advancing the program. The comparison takes the previous program and generation in the current dimension. [previous_program](BCHM/Session3/GMainFloorLemmas.lean#L31) uses the induction steps only in dimensions below the ambient one.
- GStepsFloor, GStepsContract and GStepsHorizontalThrough import none of the six callers. DimensionStep depends on ResolutionFan and DirSpread, so the changes there precede the use of FloorsAt in ExFloorFlip.

## Where the proofs moved

- GraphsSpread has 23. Valuations has 26–30, 32, 40, 43 and 45. ValGeometry has 33 and 38, ValEtale has 34–35 and ValResidual has 36.
- GraphsSteps has 136. Graphs has 77, 90, 98 and 109. AvoidZeroFloor has 115 and RankDescent has 127.
- GMainFloorLemmas now has 75, 133, 135, 145, 146, 160, 162, 163, 173 and 185. GStepsDescendants has 94–97, 108 and 175–176. GenericFailure has 134.
- GStepsGeneration has 68. FloorConclusions has 73, 125, 138–140, 190 and 195. Their theorem headers match the earlier source, including the original hypotheses.
- Graphs was restored from source reads and patches after a failed write. All 60 declarations were compared with the original before moving 136.

## Verification

The 05:58 source scan on 19 December found all 419 local modules among the 2,271 project modules reachable from the [audit entry point](BCHM/Session3/Assigned.lean). It found no import cycle. All 195 assigned names were located. An acyclic source graph alone does not check elaboration.

The table groups the 194 added proof bodies by original assignment. Targeted Lean tests covered the deductions, some in earlier snapshots and some with unavailable prerequisites supplied as local arguments. Those tests check the implications from the supplied inputs. The additional arguments occur only in temporary tests. Compilation of all final files together and the final `#print axioms` audit remain outstanding.

| Original file | Assigned | Proofs added |
|---|---|---|
| Divisors | 1–24 | 1–24 |
| ValuationsSteps | 25–49 | 26–49 |
| Valuations | 50–65 | 50–65 |
| GraphsSteps | 66–110 | 66–110 |
| GraphsSpread | 111–135 | 111–135 |
| Graphs | 136–195 | 136–195 |

- The live `lake build BCHM.Divisors` succeeded. The moved statement 23 also passed. Statement 23 uses Bridge.semiampleAlgebra. The resolution inputs for 20 and 21 include commonModel and simultaneousResolution.
- All 40 valuation proofs passed standalone. The pinned axiom audit found only standard axioms for 30–31, 33, 37–39, 41–44, 46–49, 53, 57 and 64. The other 23 had inherited admissions. None used 25.
- Earlier graph checks found standard axioms for 69, 76, 78, 102, 106, 107, 153 and 180–181. The checks of 79, 136 and 148 found inherited admissions. Statements 80 and 110 use simultaneousResolution. These results predate the final import changes.
- For 74 the Stacks connectedness proof passed with standard axioms, and its application in 74 passed with inherited admissions. The final GraphsSteps batch passed, including 68 and 94–97 with downstream inputs supplied. For 115 the avoidance deduction passed with crossing, connectedness and rank-one descent as inputs. For 127 the rank comparison passed with the Stacks fibre neighbourhood statement as input, including proofs of field-extension descent. The Stacks import for this last test still lacked 492 built dependencies at 21:51 on 18 December.
- For 94–97, the marked-tree estimates passed with standard axioms. The marked subtree records the centre of a bad character. Failure of a global flip by itself does not specify that centre.
- The final deductions for 125 and 195 passed with the earlier dimension results and unavailable comparison inputs supplied. The retained-step and restart checks passed, as did the explicit comparison proof for points.
- For 134 the generic reduction passed with preliminary comparisons supplied. Lean accepted the final deduction under a temporary name, plus `no_nef_at` and `first_over`. That combined test exited with an error because it included `negative_extremal` twice. The project has [one declaration](BCHM/Session3/GStepsUpper.lean#L23).
- For 145, 160, 163 and 185 the endpoint and transition deductions passed a combined check with unavailable inputs supplied. The simultaneous induction and the induction over larger bases also passed in this form.
- The generic marked prime and weighted resolution passed, including the initiation of the marked program with its program input supplied. The two marked programs and their restriction to smaller open sets passed a combined check with inherited admissions. The composition lemma for sections pulled back through two dominant maps passed with only the three standard axioms. The full generic-chart argument has not been rebuilt with the final composition lemma.
- Both uses of [mark removal](BCHM/Session3/MarkRemoval.lean) passed. The generic tower restart used only the three standard axioms. The residual exclusion and its application still had inherited `sorryAx` in the combined test.
