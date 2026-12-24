/-
Comparator solution, slim variant: only the modules this one result needs.

Upstream `Desingularization/Main.lean` imports the whole library and proves
some sixty headline theorems. `logResolutionFFiniteField` uses three of its
lines. Those three lines are repeated here unchanged, on top of only the four
upstream modules that define what they mention (plus `Statements`), which
cuts the build from 27,455 upstream modules to 13,291.

Nothing in this file is trusted. The comparator checks the result.
-/
import Desingularization.Statements
import Desingularization.EquivalentForms.StrictLogResolutionOfProperBlowup
import Desingularization.EquivalentForms.QuasiExcellenceAndResolutionCorollaries
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.FrobeniusFiniteBoundary

universe u

namespace Desingularization

theorem blowupProperTheorem : BlowupProperTheorem.{u} :=
  fun _ _ _ _ _ hπ => Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hπ

theorem strictLogResolutionTheorem : StrictLogResolutionTheorem.{u} :=
  strictLogResolutionTheorem_of_strictLogResolutionOfFFiniteBoundary Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.strictLogResolutionOfFFiniteBoundary blowupProperTheorem

theorem logResolutionFFiniteField : LogResolutionFFiniteField.{u} :=
  logResolutionFFiniteField_of_strictLogResolution strictLogResolutionTheorem

end Desingularization
