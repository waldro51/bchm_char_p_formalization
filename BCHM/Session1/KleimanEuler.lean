module

public import BCHM.Session1.KleimanSheaf
public import BCHM.Session1.KleimanPencil
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.AmpleCohomologicalCriterion.Twist
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian
import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase
import Mathlib.Tactic.Linarith

/-! Section counts for rational sheaves and their high twists. Work with
the alternating sum directly to avoid dependence on the proof of coherence
when comparing twists. The computation in degree zero follows the
rational frame in Session2.FoundationsFormula. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open Stacks.HProjective Stacks.Ample Stacks.Cohomology Stacks.Cohomology.AffineBase
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S) (D : Divisor X)
attribute [local instance] Variety.scalars

theorem coherent (hc : Cartier D) : (sheaf hx D).IsCoherent :=
  have := invertible hx D hc
  Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X.S (sheaf hx D)

abbrev scalarMap (X : Variety k) : k →+* Γ(X.S,⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom

abbrev globals := (ModuleCat.restrictScalars (scalarMap X)).obj
  ((moduleGlobalSections X.S).obj (sheaf hx D))

def sectionValue : (globals hx D) →ₗ[k] X.F where
  toFun z := (show space hx D ⊤ from z).val ⟨inferInstance⟩
  map_add' _ _ := rfl
  map_smul' c _ := (Algebra.smul_def c _).symm

def rationalH0 : (cohomologyOverField k X.toSpec (sheaf hx D) 0) ≃ₗ[k] (sections D 1) := by
  let F := ModuleCat.restrictScalars.{u} (scalarMap X)
  let e := (eqToIso (cohomologyOverField_eq_restrictScalars_appTop k X.toSpec (sheaf hx D) 0)) ≪≫
    F.mapIso ((moduleGlobalSections X.S).rightDerivedZeroIsoSelf.app (sheaf hx D))
  let L := sectionValue hx D
  have hi : Function.Injective L := fun a b h => Subtype.ext (funext fun _ => h)
  have hr : L.range = sections D 1 := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro z ⟨a,rfl⟩
      exact Submodule.subset_span ((show space hx D ⊤ from a).property ⟨inferInstance⟩)
    · intro z hz
      exact ⟨(⟨fun _ => z, fun _ => hz⟩ : space hx D ⊤),rfl⟩
  exact e.toLinearEquiv.trans ((LinearEquiv.ofInjective L hi).trans
    (LinearEquiv.ofEq L.range (sections D 1) hr))

include hx in
theorem finite_spaces (hp : IsHProjective X.toSpec) : FiniteSpaces X := by
  intro E he
  have := isProper_of_isProjectiveMorphism _ hp
  have := coherent hx E he
  have := finiteDimensional_cohomologyOverField_of_isProper k X.toSpec (sheaf hx E) 0
  exact Module.Finite.of_surjective (rationalH0 hx E).toLinearMap (rationalH0 hx E).surjective

section
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))

def euler (F : Y.Modules) : ℤ :=
  ∑ᶠ p : ℕ, (-1 : ℤ)^p * (Module.finrank k (cohomologyOverField k f F p) : ℤ)

theorem euler_iso {F G : Y.Modules} (e : F ≅ G) : euler f F = euler f G := by
  simp only [euler,finrank_cohomologyOverField_eq_of_iso k f e]

abbrev times (F P : Y.Modules) : Y.Modules := Scheme.Modules.tensorObj (X := Y) F P

variable [IsProper f]

theorem euler_twist_add {F G : Y.Modules} [F.IsCoherent] [G.IsCoherent] (g : F ⟶ G)
    [hg : Mono g] (P : Y.Modules) [IsInvertibleModule Y P] :
    euler f (times G P) = euler f (times F P) + euler f (times (cokernel g) P) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have := isCoherent_cokernel g
  have hS : (ShortComplex.cokernelSequence g).ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact g) (inferInstanceAs (Mono g)) inferInstance
  have hT := Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight Y P hS
  have : AlgebraicGeometry.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property P :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp inferInstance
  have h₁ := AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible Y F P
  have h₂ := AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible Y G P
  have h₃ := AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible Y (cokernel g) P
  have : (times (Y := Y) F P).IsCoherent := h₁
  have : (times (Y := Y) (cokernel g) P).IsCoherent := h₃
  have h := @eulerCharacteristic_add_of_shortExact_of_finiteDimensional k _ Y f _ _ hT h₁ h₂ h₃
    (finiteDimensional_cohomologyOverField_of_isProper k f (times F P))
    (finiteDimensional_cohomologyOverField_of_isProper k f (times (cokernel g) P))
  exact h

theorem eventual_euler (F P : Y.Modules) [F.IsCoherent] [IsInvertibleModule Y P]
    (hP : Stacks.Ample.IsAmple Y P) :
    ∀ᶠ m : ℕ in atTop, euler f (times F (tensorPowModule Y P (m : ℤ))) =
      Module.finrank k (cohomologyOverField k f (times F (tensorPowModule Y P (m : ℤ))) 0) := by
  obtain ⟨N,hN⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f F P hP
  filter_upwards [eventually_ge_atTop N] with m hm
  let M := times F (tensorPowModule Y P (m : ℤ))
  have h (p : ℕ) (hp : 0 < p) : Module.finrank k (cohomologyOverField k f M p) = 0 := by
    have h0 := isZero_cohomologyOverField_of_isZero_Hgroup k f M p (hN m p hm hp)
    have := ModuleCat.subsingleton_of_isZero h0
    exact Module.finrank_zero_of_subsingleton
  rw [euler,finsum_eq_sum_of_support_subset
    (f := fun p : ℕ => (-1 : ℤ)^p * (Module.finrank k (cohomologyOverField k f M p) : ℤ))
    (s := {0}) fun p hp => ?_]
  · simp [M]
  · show p ∈ ({0} : Finset ℕ)
    by_contra hp'
    have h0 : 0 < p := Nat.pos_of_ne_zero (by simpa using hp')
    simp [h p h0] at hp
end

theorem eventual_size [IsProper X.toSpec] (hd : Cartier D) {T : Divisor X}
    (ht : Cartier T) [IsInvertibleModule X.S (sheaf hx T)]
    (hp : Stacks.Ample.IsAmple X.S (sheaf hx T)) :
    ∀ᶠ m : ℕ in atTop, euler X.toSpec (sheaf hx (D + m • T)) = size (D + m • T) := by
  have := coherent hx D hd
  filter_upwards [eventually_gt_atTop 0,eventual_euler X.toSpec (sheaf hx D) (sheaf hx T) hp]
    with m hm he
  let e := tensorCongr (Y := X.S) (Iso.refl (sheaf hx D)) (powerIso hx T ht m hm) ≪≫
    tensorIso hx D _ hd (multiple_cartier T ht m)
  rw [← euler_iso X.toSpec e,he,finrank_cohomologyOverField_eq_of_iso k X.toSpec e]
  exact congrArg Nat.cast (rationalH0 hx (D + m • T)).finrank_eq

end BCHM.Session1.Kleiman
end
