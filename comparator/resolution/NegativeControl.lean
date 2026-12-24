/-
Negative control: a solution the comparator MUST reject.

It states the theorem with upstream's own definitions, by importing upstream
`Statements.lean`, and proves it with `sorry`. Running the comparator on it
takes minutes and tests two things before the real run is paid for:

1. the statement check passes, so the eleven definitions in `Challenge.lean`
   are, as elaborated kernel terms, identical to upstream's;
2. the axiom check fails on `sorryAx`, so the harness does reject bad proofs.
-/
import Desingularization.Statements

universe u

namespace Desingularization

theorem logResolutionFFiniteField : LogResolutionFFiniteField.{u} := by
  sorry

end Desingularization
