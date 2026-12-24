/-
Optional interface test, separate from both comparator solutions.
Both challenges contain placeholder proofs. Only definitions and types are tested.
-/
import CanonicalRingChallenge
import CanonicalRingUnconditional
import Desingularization.Statements

universe u

example : CanonicalResolution.LogResolutionFFiniteField.{u} =
    Desingularization.LogResolutionFFiniteField.{u} := rfl

-- Exercise the same application as the solution with resolution as a variable.
-- Definitional equality here is weaker than the comparator's statement check.
example (h : Desingularization.LogResolutionFFiniteField.{u}) :
    (type_of% (CanonicalRingChallenge.{u} h)) =
      (type_of% CanonicalRingUnconditional.{u}) := rfl
