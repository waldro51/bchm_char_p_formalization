module

public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Algebraic.Integral
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GoingDownNormal
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint

/-! Prime transport along a dominant integral morphism of normal varieties.
The fields of constants on the two sides may be different. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}
  {f : Y.S ⟶ X.S} {i : X.F →+* Y.F}

theorem integral_constant_change {Z : Scheme.{u}} (b : Z ⟶ X.S)
    (c : Z ⟶ Spec (CommRingCat.of L)) (j : Y.S ⟶ Z) (i₀ : k →+* L)
    (ha : letI := i₀.toAlgebra; Algebra.IsAlgebraic k L)
    (hs : IsPullback b c X.toSpec (Spec.map (CommRingCat.ofHom i₀)))
    (hj : AlgebraicGeometry.IsFinite j) :
    IsIntegralHom (j ≫ b) := by
  have hi : IsIntegralHom (Spec.map (CommRingCat.ofHom i₀)) := by
    let := i₀.toAlgebra
    have : Algebra.IsAlgebraic k L := ha
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral k L)
  have hb : IsIntegralHom b := MorphismProperty.of_isPullback hs.flip hi
  infer_instance

theorem generic_image (h : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S)) :
    f (genericPoint Y.S) = genericPoint X.S := by
  let g : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom i
  have e := congrArg (fun m : Spec (Y.S.presheaf.stalk (genericPoint Y.S)) ⟶ X.S =>
    m (IsLocalRing.closedPoint (Y.S.presheaf.stalk (genericPoint Y.S)))) h
  dsimp only at e
  erw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at e
  have he : Spec.map g (IsLocalRing.closedPoint (Y.S.presheaf.stalk (genericPoint Y.S))) =
      IsLocalRing.closedPoint (X.S.presheaf.stalk (genericPoint X.S)) :=
    Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _
  exact e.trans ((congrArg (fun z => X.S.fromSpecStalk (genericPoint X.S) z) he).trans
    Scheme.fromSpecStalk_closedPoint)

theorem compatible_stalk (h : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (y : Y.S) (t : X.S.presheaf.stalk (f y)) :
    algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (f.stalkMap y t) =
      i (algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField t) := by
  have hy : genericPoint Y.S ⤳ y := (genericPoint_spec Y.S).specializes trivial
  have hx : genericPoint X.S ⤳ f y := (genericPoint_spec X.S).specializes trivial
  have e (φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S))
      (hφ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
        Spec.map φ ≫ X.S.fromSpecStalk (genericPoint X.S)) :
      f.stalkMap y ≫ Y.S.presheaf.stalkSpecializes hy =
        X.S.presheaf.stalkSpecializes hx ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (f y))]
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hφ]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (e _ h)) t

theorem integral_coheight_one (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : IsIntegralHom f) (hg : f (genericPoint Y.S) = genericPoint X.S)
    (Q : Prime Y) : Order.coheight (f Q.val) = 1 := by
  have hgen : GeneralizingMap f.base :=
    generalizingMap_base_of_isIntegralHom_of_isNormal f (by
      rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint Y.S)
      exact hg)
  have hq : genericPoint Y.S ⤳ Q.val := (genericPoint_spec Y.S).specializes trivial
  have hgenmax : IsMax (genericPoint Y.S) :=
    fun y _ => Scheme.le_iff_specializes.mpr ((genericPoint_spec Y.S).specializes trivial)
  have hlt : f Q.val < f (genericPoint Y.S) := by
    refine ⟨Scheme.le_iff_specializes.mpr (hq.map f.continuous), fun hh => ?_⟩
    have he := eq_of_specializes_of_base_eq_of_isIntegralHom f hq
      ((hq.map f.continuous).antisymm (Scheme.le_iff_specializes.mp hh)).eq
    have h0 := Q.property
    rw [← he, Order.coheight_eq_zero.mpr hgenmax] at h0
    exact zero_ne_one h0
  refine le_antisymm ?_ ?_
  · change Order.coheight (f Q.val) ≤ ((1 : ℕ) : ℕ∞)
    rw [Order.coheight_le_coe_iff]
    intro y hy'
    obtain ⟨z,hz,hze⟩ := hgen (Scheme.le_iff_specializes.mp hy'.le)
    have hqz : Q.val < z := by
      refine ⟨Scheme.le_iff_specializes.mpr hz, fun hh => hy'.not_ge ?_⟩
      rw [← hze]
      exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hh).map f.continuous)
    have hz0 := Order.coheight_strictAnti hqz
      ((Order.coheight_anti hqz.le).trans_lt (by simp [Q.property]))
    rw [Q.property] at hz0
    have hm : IsMax z := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hz0)
    have hez : z = genericPoint Y.S := by
      have hs : z ≤ genericPoint Y.S := Scheme.le_iff_specializes.mpr
        ((genericPoint_spec Y.S).specializes trivial)
      exact (Scheme.le_iff_specializes.mp (hm hs)).antisymm
        (Scheme.le_iff_specializes.mp hs) |>.eq
    have hey : y = genericPoint X.S := by rw [← hze, hez]; exact hg
    have hm' : IsMax (genericPoint X.S) :=
      fun x _ => Scheme.le_iff_specializes.mpr ((genericPoint_spec X.S).specializes trivial)
    rw [hey, Order.coheight_eq_zero.mpr hm']
    simp
  · exact le_trans (le_add_self : (1 : ℕ∞) ≤ Order.coheight (f (genericPoint Y.S)) + 1)
      (Order.coheight_add_one_le hlt)

/-- The image of a uniformizer has positive order. Its order is the
ramification index on every nonzero element of the fraction field. -/
theorem ramification_index (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (Q : Prime Y) (hq : Order.coheight (f Q.val) = 1) :
    ∃ e : ℕ, 0 < e ∧ ∀ z : X.F, z ≠ 0 →
      Scheme.ord (i z) Q.val = (e : ℤ) * Scheme.ord z (f Q.val) := by
  have := primeStalkDVR hy Q
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (f Q.val)) :=
    primeStalkDVR hx ⟨_,hq⟩
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk (f Q.val))
  have ht' : f.stalkMap Q.val t ≠ 0 := by
    intro he
    have hn := (map_ne_zero_iff i i.injective).mpr (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)
    apply hn
    rw [← compatible_stalk h, he, map_zero]
  have hp := (Scheme.mem_maximalIdeal_iff_one_le_ord ht').mp
    (map_nonunit (f.stalkMap Q.val).hom t ht.not_isUnit)
  let e := Scheme.ord (algebraMap (Y.S.presheaf.stalk Q.val) Y.S.functionField
    (f.stalkMap Q.val t)) Q.val
  change 1 ≤ e at hp
  refine ⟨e.toNat, by omega, fun z hz => ?_⟩
  obtain ⟨m,u,rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht hz
  have hu : IsUnit (f.stalkMap Q.val u.val) := u.isUnit.map (f.stalkMap Q.val).hom
  rw [Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀,
    ← compatible_stalk h, ← compatible_stalk h,
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero hu.ne_zero)
      (zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht')),
    Scheme.ord_mul (Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero)
      (zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero ht.ne_zero)),
    Scheme.ord_algebraMap_eq_zero_of_isUnit hu, Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,
    Scheme.ord_zpow_algebraMap_irreducible ht, Scheme.ord_zpow,
    Int.toNat_of_nonneg (le_trans zero_le_one hp), zero_add, zero_add]
  exact mul_comm _ _
end BCHM.Session1
end
