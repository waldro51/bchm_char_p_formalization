module

public import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.AffineSections
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
public import StacksFrontier.AlgebraicGeometry.CoherentDevissage.HigherRankIrreducibleCriterion
public import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
public import StacksFrontier.AlgebraicGeometry.Frobenius
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.SimpleModule.Basic

/-! At a point where the target has length one, a nonzero source of
finite type has a simple quotient isomorphic to the target. Over an
affine neighbourhood we can clear the denominators of this map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.Frobenius Stacks.Algebraization
open Stacks.ModuleStalkSpecialization
open Stacks.AlgebraicGeometry.HigherRankIrreducibleDevissage
open scoped Classical TensorProduct
universe u
namespace BCHM.Comparison.Keeler

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.Hom

theorem simpleQuotient (A P Q : Type u) [CommRing A] [IsLocalRing A]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Nontrivial P]
    [AddCommGroup Q] [Module A Q] (hs : IsSimpleModule A Q) :
    ∃ f : P →ₗ[A] Q, Function.Surjective f := by
  obtain ⟨K,hK,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A P)).resolve_left bot_ne_top
  have hs' : IsSimpleModule A (P ⧸ K) := isSimpleModule_iff_isCoatom.mpr hK
  obtain ⟨I,hI,⟨u⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs'
  obtain ⟨J,hJ,⟨v⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
  have he : I = J := (IsLocalRing.eq_maximalIdeal hI).trans (IsLocalRing.eq_maximalIdeal hJ).symm
  subst J
  exact ⟨(u.trans v.symm).toLinearMap.comp K.mkQ,
    (u.trans v.symm).surjective.comp K.mkQ_surjective⟩

theorem localizedPair {R A P Q U V : Type u}
    [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]
    [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
    [Module.Finite A P] [Nontrivial P]
    [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]
    [AddCommGroup U] [Module R U] [Module.FinitePresentation R U]
    [AddCommGroup V] [Module R V]
    (S : Submonoid R) (a : U →ₗ[R] P) (b : V →ₗ[R] Q)
    [IsLocalizedModule S a] [IsLocalizedModule S b] (hs : IsSimpleModule A Q) :
    ∃ (f : U →ₗ[R] V) (u : U), b (f u) ≠ 0 := by
  obtain ⟨g,hg⟩ := simpleQuotient A P Q hs
  let q := (g.restrictScalars R).comp a
  obtain ⟨f,t,ht⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S b q
  have := IsSimpleModule.nontrivial A Q
  obtain ⟨z,hz⟩ := exists_ne (0 : Q)
  obtain ⟨p,rfl⟩ := hg z
  obtain ⟨⟨u,r⟩,hu⟩ := IsLocalizedModule.surj S a p
  refine ⟨f,u,?_⟩
  have nz (s : S) {v : Q} (hv : v ≠ 0) : s.val • v ≠ 0 := by
    intro h
    apply hv
    apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units b s)).injective
    simpa using h
  have he : b (f u) = t.val • (g.restrictScalars R) (a u) := LinearMap.congr_fun ht u
  rw [he,← hu]
  change t.val • (g.restrictScalars R) (r.val • p) ≠ 0
  rw [map_smul]
  exact nz t (nz r hz)

variable {X : Scheme.{u}} [IsNoetherian X]

theorem localWitness (P Q : X.Modules) [P.IsQuasicoherent] [P.IsFiniteType]
    [Q.IsQuasicoherent] (x : X) (hx : x ∈ SheafOfModules.supp P)
    (hs : letI := stalkModule Q x
          IsSimpleModule (X.presheaf.stalk x) (Q.presheaf.stalk x)) :
    ∃ (U : X.Opens) (hxU : x ∈ U) (f : Γ((sheafHomFunctor X P).obj Q, U)) (p : Γ(P,U)),
      Q.presheaf.germ U x hxU (internalHomEvaluation P Q U f p) ≠ 0 := by
  obtain ⟨U,hU,hxU,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let S := (hU.primeIdealOf ⟨x,hxU⟩).asIdeal.primeCompl
  letI := (X.presheaf.germ U x hxU).hom.toAlgebra
  letI := stalkModule P x
  letI := stalkModule Q x
  letI := sectionsStalkModule P hxU
  letI := sectionsStalkModule Q hxU
  have := isScalarTower_sectionsStalk P hxU
  have := isScalarTower_sectionsStalk Q hxU
  have : IsLocalizedModule S (germₗ P hxU) := isLocalizedModule_germₗ P hU hxU
  have : IsLocalizedModule S (germₗ Q hxU) := isLocalizedModule_germₗ Q hU hxU
  have : Nontrivial (P.presheaf.stalk x) :=
    (SheafOfModules.mem_supp_iff_nontrivial_stalk P x).mp hx
  have : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  have := Stacks.AlgebraicGeometry.CoherentFinite.finite_sections P hU
  have := Module.finitePresentation_of_finite Γ(X,U) Γ(P,U)
  have : IsLocalization S (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x,hxU⟩
  have : Module.Finite (X.presheaf.stalk x) (P.presheaf.stalk x) :=
    Module.Finite.of_isLocalizedModule S (germₗ P hxU)
  obtain ⟨f,u,h⟩ := localizedPair (A := X.presheaf.stalk x) S (germₗ P hxU) (germₗ Q hxU) hs
  obtain ⟨t,rfl⟩ := (internalHomEvaluation_bijective P Q ⟨U,hU⟩).surjective f
  exact ⟨U,hxU,t,u,h⟩

end BCHM.Comparison.Keeler
end
