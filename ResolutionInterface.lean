/-
Optional interface test, separate from both comparator solutions.
The challenge contains a placeholder proof. Only its definitions are used here.
-/
import CanonicalRingChallenge
import Desingularization.Statements

universe u

example : CanonicalResolution.LogResolutionFFiniteField.{u} =
    Desingularization.LogResolutionFFiniteField.{u} := rfl
