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
expressed by maximal transcendence degree. -/
theorem CanonicalRingUnconditional :
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p n : ℕ) [CharP k p],
  p.Prime → max 5 n < p →
  ∀ (X : Scheme.{u}) [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of k)),
  SmoothOfRelativeDimension n π →
  -- A closed immersion into projective space over k.
  (∃ N : ℕ,
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
    letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
    ∃ i : X ⟶ Proj A, IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0))) = π) →
  let F := ↥X.functionField
  letI : Algebra k F := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  -- Trivialize the generic fibre of the canonical bundle.
  ∀ e : (⋀[F]^n Ω[F⁄k]) ≃ₗ[F] F,
  -- L x is the image of the regular top forms at x in the function field.
  let L (x : X) : Submodule (X.presheaf.stalk x) F :=
    let ι := algebraMap (X.presheaf.stalk x) F
    Submodule.span (X.presheaf.stalk x) (Set.range fun t : Fin n → X.presheaf.stalk x =>
      e (exteriorPower.ιMulti F n fun i => KaehlerDifferential.D k F (ι (t i))))
  -- The coefficient of T^m must be regular as an m-canonical form at every point.
  -- These polynomials already form a k-subalgebra since (L x)^a (L x)^b = (L x)^(a+b).
  let R := Algebra.adjoin k {q : Polynomial F | ∀ (m : ℕ) (x : X), q.coeff m ∈ L x ^ m}
  Algebra.trdeg k R = n + 1 → R.FG :=
  CanonicalRingChallenge.{u} Desingularization.logResolutionFFiniteField.{u}
