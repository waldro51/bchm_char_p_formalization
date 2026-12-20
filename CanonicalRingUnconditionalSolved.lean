/-
Solution to `CanonicalRingUnconditional`: the conditional theorem applied to
the resolution theorem of the resolution-of-singularities library.

This file is deliberately not a `module`. The library's files are not
modules, and a `module` cannot import them.

Three pieces meet here.
1. `CanonicalRingChallenge` from `CanonicalRingChallengeSolved.lean`: the
   canonical ring theorem with resolution as a hypothesis.
2. `Desingularization.logResolutionFFiniteField`: resolution, derived below
   by the same three lines as in the library's `Main.lean`, on top of only
   the library modules this one result needs.
3. The hypothesis of 1 and the statement of 2 are two copies of the same
   eleven definitions, so 2 is accepted where 1 expects its hypothesis.

Nothing in this file is trusted. The comparator checks the result.
-/
import CanonicalRingChallengeSolved
import Desingularization.Statements
import Desingularization.EquivalentForms.StrictLogResolutionOfProperBlowup
import Desingularization.EquivalentForms.QuasiExcellenceAndResolutionCorollaries
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.FrobeniusFiniteBoundary

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem blowupProperTheorem : BlowupProperTheorem.{u} :=
  fun _ _ _ _ _ hπ => Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hπ

theorem strictLogResolutionTheorem : StrictLogResolutionTheorem.{u} :=
  strictLogResolutionTheorem_of_strictLogResolutionOfFFiniteBoundary Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.strictLogResolutionOfFFiniteBoundary blowupProperTheorem

theorem logResolutionFFiniteField : LogResolutionFFiniteField.{u} :=
  logResolutionFFiniteField_of_strictLogResolution strictLogResolutionTheorem

end Desingularization

/-- The full canonical ring in all nonnegative degrees, with general type
expressed by maximal transcendence degree.

The statement is not typed again here. It is read off the conditional
theorem with `type_of%`. This file imports all of Mathlib through the
library, and the challenge has thirteen imports. In a stand-in file that
imports all of Mathlib, the same text typed again picked other type-class
instances (the arrows of the category of schemes went through `ReflQuiver`).
That is a different kernel term, and the comparator compares kernel terms.
Read off with `type_of%`, it was the same term. This file itself has not
been compiled. Measured in `comparator/statement-diff/REPORT.md`. -/
theorem CanonicalRingUnconditional :
    type_of% (CanonicalRingChallenge.{u} Desingularization.logResolutionFFiniteField.{u}) :=
  CanonicalRingChallenge.{u} Desingularization.logResolutionFFiniteField.{u}
