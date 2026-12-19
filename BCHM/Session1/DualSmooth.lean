module

public import BCHM.Session1.DualPairing
public import BCHM.Divisors
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Localization.BaseChange
import StacksFrontier.RingTheory.GeometricallyRegular.FieldExtension
import StacksFrontier.RingTheory.Smooth.RegularRing
import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-! Smooth targets remain regular in the generic and codimension-one
calculations after extending the field of constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


attribute [local instance] Variety.scalars
variable (C : Type u) [Field C] [Algebra k C]

theorem smooth_localization {A B : Type u} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth k A]
    (M : Submonoid A) [IsLocalization M B] :
    IsRegularRing (B ⊗[k] C) := by
  have : Algebra.Smooth C (C ⊗[k] A) := Algebra.Smooth.baseChange k A C
  have : IsRegularRing (C ⊗[k] A) := Algebra.isRegularRing_of_smooth C _
  have : IsRegularRing (A ⊗[k] C) :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k C A).toRingEquiv
  let f : A ⊗[k] C →ₐ[k] B ⊗[k] C :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k C)
  letI := f.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[k] C) (B ⊗[k] C) := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change _ = f _
    simp [f]
  have h : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[k] C) M) (B ⊗[k] C) :=
    IsLocalization.tensorProduct_tensorProduct k C M B
      (by ext c; simp [RingHom.algebraMap_toAlgebra, f])
  exact IsRegularRing.of_isLocalization (Algebra.algebraMapSubmonoid (A ⊗[k] C) M) _

abbrev stalkBase (P : Variety k) (x : P.S) : Algebra k (P.S.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ P.toSpec.appTop ≫
    P.S.presheaf.germ ⊤ x (Opens.mem_top x)).hom.toAlgebra

theorem chart_smooth (hs : Smooth P.toSpec) (x : P.S) :
    letI := stalkBase P x
    IsRegularRing (P.S.presheaf.stalk x ⊗[k] C) := by
  letI := stalkBase P x
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := P.toSpec.appLE ⊤ U le_top
  letI : Algebra k Γ(P.S,U) := (a.hom.comp e.hom).toAlgebra
  have sm : (a.hom.comp e.hom).Smooth :=
    RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      ((Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.bijective))
      (P.toSpec.smooth_appLE (isAffineOpen_top _) hu le_top)
  have : Algebra.Smooth k Γ(P.S,U) := sm.toAlgebra
  let R := P.S.presheaf.stalk x
  letI : Algebra Γ(P.S,U) R := P.S.presheaf.algebra_section_stalk ⟨x,hx⟩
  have hc (z : k) : (P.S.presheaf.germ U x hx).hom (algebraMap k Γ(P.S,U) z) =
      algebraMap k R z := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have : IsScalarTower k Γ(P.S,U) R := IsScalarTower.of_algebraMap_eq fun z => (hc z).symm
  let M := (hu.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  have : IsLocalization M R := hu.isLocalization_stalk ⟨x,hx⟩
  exact smooth_localization (k := k) (B := R) C M

theorem smooth_generic (hs : Smooth P.toSpec) : IsRegularRing (P.F ⊗[k] C) :=
  chart_smooth C hs (genericPoint P.S)

theorem stalk_tower (x : P.S) :
    letI := stalkBase P x
    IsScalarTower k (P.S.presheaf.stalk x) P.S.functionField := by
  letI := stalkBase P x
  exact IsScalarTower.of_algebraMap_eq fun _ =>
    (P.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm


end BCHM.Session1.Duality
end
