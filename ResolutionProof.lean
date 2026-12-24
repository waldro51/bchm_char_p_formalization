/-
The upstream ResolutionInt module provides strictLogResolutionTheorem.
Use its F-finite field corollary exactly as in Desingularization/Main.lean.
Importing Main as well would redeclare this theorem.
-/
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionInt

universe u

namespace Desingularization

theorem logResolutionFFiniteField : LogResolutionFFiniteField.{u} :=
  logResolutionFFiniteField_of_strictLogResolution strictLogResolutionTheorem

end Desingularization
