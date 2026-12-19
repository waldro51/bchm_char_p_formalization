# Five parallel proof sessions

Each of the **946 proofs** belongs to one session. Open a session for the full Lean names, source links, recommended models and effort levels.

| Session | Proofs | Low | Medium | Sol high | Astra high | Xhigh | Points |
|---|---:|---:|---:|---:|---:|---:|---:|
| [1 · Numerical geometry, boundedness and short curves](sessions/1.md) | 187 | 2 | 32 | 83 | 58 | 12 | 842 |
| [2 · Resolution, adjunction and comparison](sessions/2.md) | 190 | 3 | 38 | 86 | 53 | 10 | 821 |
| [3 · Divisors, valuations and flips](sessions/3.md) | 195 | 5 | 39 | 85 | 56 | 10 | 839 |
| [4 · Directed termination, effective models and base point freeness](sessions/4.md) | 183 | 1 | 27 | 79 | 61 | 15 | 857 |
| [5 · Nef reduction, nonvanishing and final assembly](sessions/5.md) | 191 | 6 | 32 | 86 | 57 | 10 | 836 |

The five effort columns follow the [proof plan](PROOF_PLAN.md#model-and-effort-recommendations). Reading left to right, the columns carry 1, 2, 4, 6 and 8 points per statement. The points estimate relative workload.

## File ownership

Names below refer to whole files in `BCHM/`, except for `Main.lean` at the project root.

1. `Cone`, `Numerical`, `Intersection`, `BoundedSteps`, `Bounded`, `SystemsSteps`, `Systems`, `GenericFibreSteps`, `GenericFibre`, `BendBreakSteps`, `BendBreak`, `ShortCurve`.
2. `Resolution`, `Foundations`, `Adjunction`, `Dilution`, `ComparisonStages`, `Comparison`.
3. `Divisors`, `ValuationsSteps`, `Valuations`, `GraphsSteps`, `GraphsSpread`, `Graphs`.
4. `Applications`, `GeographySteps`, `DirectedSteps`, `ExceptionalSteps`, `Steps`, `Directed`, `Strata`, `Scaling`, `Effective`, `BasePointFreeStages`, `BasePointFree`.
5. `NefReductionSteps`, `Moving`, `FibreSeparation`, `Quotient`, `NefReduction`, `NumericalDescent`, `FixedParts`, `LimitSteps`, `DropBase`, `Nonvanishing`, `Bridge`, `InductionSteps`, `Induction`, `Main`.

## Coordination

- All 581 recorded support links stay within a session. Other mathematical dependencies cross sessions. Coordinate changes to shared definitions in [Basic](BCHM/Basic.lean) and [Types](BCHM/Types).
- Session 5 should prioritize the identity quotient for Session 1’s short-curve argument. Keep it independent of nonvanishing.
- Session 5 owns the final proof in [Main.lean](Main.lean). Keep the target frozen during parallel work and use the [integration plan](PROOF_PLAN.md#order-of-work) after merging.

Regenerate the lists with `python3 -B scripts/proof_sessions.py`. Add `--check` to verify them.
