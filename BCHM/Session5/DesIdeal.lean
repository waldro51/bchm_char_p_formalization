module

public import BCHM.Session5.DesGenerated
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The ideal of an effective Cartier divisor by local order conditions.
Localizing at a principal open amounts to clearing the finitely many extra
orders required on the complement. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X : Variety k}

def orderIdeal (hx : IsNormal X.S) (D : Divisor X) (U : X.S.affineOpens) :
    Ideal Γ(X.S, U.val) where
  carrier := {f | ∀ (_ : Nonempty U.val), f ≠ 0 → ∀ P : Prime X, P.val ∈ U.val →
    D P ≤ (ord P (X.S.germToFunctionField U.val f) : ℝ)}
  zero_mem' _ h := (h rfl).elim
  add_mem' {a b} ha hb hU h P hP := by
    by_cases ha0 : a = 0
    · subst a; simpa using hb hU (by simpa using h) P hP
    by_cases hb0 : b = 0
    · subst b; simpa using ha hU (by simpa using h) P hP
    have := primeStalkDVR hx P
    have hne := (map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr h
    rw [map_add] at hne
    rw [map_add]
    rcases inf_le_iff.mp (Scheme.ord_add (x := P.val) hne) with hle | hle
    · exact (ha hU ha0 P hP).trans (Int.cast_le.mpr hle)
    · exact (hb hU hb0 P hP).trans (Int.cast_le.mpr hle)
  smul_mem' a b hb hU h P hP := by
    change a * b ≠ 0 at h
    have ha : a ≠ 0 := left_ne_zero_of_mul h
    have hb0 : b ≠ 0 := right_ne_zero_of_mul h
    have hf {z : Γ(X.S, U.val)} := map_ne_zero_iff (x := z) _ (X.S.germToFunctionField_injective U.val)
    have ha' := Scheme.ord_algebraMap_section_nonneg ⟨P.val,hP⟩ ha
    rw [smul_eq_mul, map_mul, ord, Scheme.ord_mul (hf.mpr ha) (hf.mpr hb0), Int.cast_add]
    exact (hb hU hb0 P hP).trans (le_add_of_nonneg_left (Int.cast_nonneg ha'))

lemma orderIdealMap (hx : IsNormal X.S) (D : Divisor X)
    (U : X.S.affineOpens) (f : Γ(X.S, U.val)) :
    (orderIdeal hx D U).map (X.S.presheaf.map (homOfLE (X.S.basicOpen_le f)).op).hom =
      orderIdeal hx D (X.S.affineBasicOpen f) := by
  let V := X.S.basicOpen f
  let r := (X.S.presheaf.map (homOfLE (X.S.basicOpen_le f)).op).hom
  have hres [Nonempty U.val] [Nonempty V] (a : Γ(X.S, U.val)) :
      X.S.germToFunctionField V (r a) = X.S.germToFunctionField U.val a :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha hV ha0 P hP
    have : Nonempty V := hV
    have : Nonempty U.val := ⟨⟨P.val, X.S.basicOpen_le f hP⟩⟩
    have h0 : a ≠ 0 := by
      intro e
      exact ha0 (show r a = 0 by rw [e, map_zero])
    change D P ≤ (ord P (X.S.germToFunctionField V (r a)) : ℝ)
    rw [hres]
    exact ha this h0 P (X.S.basicOpen_le f hP)
  intro z hz
  by_cases hv : V = ⊥
  · have : Subsingleton Γ(X.S, V) := by rw [hv]; infer_instance
    exact (Subsingleton.elim (0 : Γ(X.S, V)) z) ▸ Ideal.zero_mem _
  have : Nonempty V := (Set.ne_empty_iff_nonempty.mp (show (V : Set X.S) ≠ ∅
    from fun e => hv (Opens.ext e))).to_subtype
  have : Nonempty U.val := by
    obtain ⟨x,hx⟩ := Classical.choice (show Nonempty V from inferInstance)
    exact ⟨⟨x, X.S.basicOpen_le f hx⟩⟩
  have hf : f ≠ 0 := fun e => hv (by simp [V,e])
  have hf' := (map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr hf
  have inst := U.property.isLocalization_basicOpen f
  change z ∈ (orderIdeal hx D U).map (algebraMap Γ(X.S, U.val) Γ(X.S, V))
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (.powers f) z
  have ha : r a ∈ orderIdeal hx D (X.S.affineBasicOpen f) := by
    change algebraMap Γ(X.S, U.val) Γ(X.S, V) a ∈ _
    rw [← IsLocalization.mk'_spec' _ _ s]
    exact Ideal.mul_mem_left _ _ hz
  obtain ⟨b, hb⟩ := (D.support.finite_toSet.image D).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt b
  apply (IsLocalization.mk'_mem_map_algebraMap_iff (.powers f) _ _ _ _).mpr
  refine ⟨f^N, ⟨N,rfl⟩, ?_⟩
  intro hU hne P hP
  have ha0 := right_ne_zero_of_mul hne
  have ha' := (map_ne_zero_iff _ (X.S.germToFunctionField_injective U.val)).mpr ha0
  have h := primeStalkDVR hx P
  rw [map_mul, map_pow, ord, Scheme.ord_mul (pow_ne_zero _ hf') ha', Scheme.ord_pow,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]
  by_cases hmem : P.val ∈ V
  · have h0 : r a ≠ 0 := by
      intro e
      apply ha'
      rw [← hres, e, map_zero]
    have ht : D P ≤ (ord P (X.S.germToFunctionField V (r a)) : ℝ) :=
      ha (show Nonempty V from inferInstance) h0 P hmem
    rw [hres] at ht
    have hf0 : Scheme.ord (X.S.germToFunctionField U.val f) P.val = 0 :=
      Scheme.ord_eq_zero_of_mem_basicOpen ⟨P.val,hP⟩ hmem
    rw [hf0, Int.cast_zero, mul_zero, zero_add]
    exact ht
  have hbound : D P ≤ N := by
    by_cases hp : P ∈ D.support
    · exact (hb (Set.mem_image_of_mem _ hp)).trans hN.le
    rw [Finsupp.notMem_support_iff.mp hp]
    exact Nat.cast_nonneg _
  have hf1 : 1 ≤ Scheme.ord (X.S.germToFunctionField U.val f) P.val :=
    (Scheme.one_le_ord_iff_notMem_basicOpen ⟨P.val,hP⟩ hf).mpr hmem
  exact hbound.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hf1)).trans
    (le_add_of_nonneg_right (Int.cast_nonneg
      (Scheme.ord_algebraMap_section_nonneg ⟨P.val,hP⟩ ha0))))

def vanishingSheaf (hx : IsNormal X.S) (D : Divisor X) : X.S.IdealSheafData where
  ideal := orderIdeal hx D
  map_ideal_basicOpen := orderIdealMap hx D

lemma vanishingStalk (hx : IsNormal X.S) {D : Divisor X} (hd : 0 ≤ D) {x : X.S}
    {t : X.F} (ht : LocalEquation D x t) :
    ∃ z : X.S.presheaf.stalk x, algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t ∧
      IdealSheafData.stalk (vanishingSheaf hx D) x = Ideal.span {z} := by
  obtain ⟨O, ho, ht0, he⟩ := ht
  obtain ⟨U, hU, hm, hle⟩ := exists_isAffineOpen_mem_and_subset ho
  have : Nonempty U := ⟨⟨x,hm⟩⟩
  have hp (P : Prime X) (h : P.val ∈ U) : 0 ≤ ord P t :=
    Int.cast_nonneg_iff (R := ℝ) |>.mp ((show 0 ≤ D P from hd P).trans_eq (he P (hle h)))
  obtain ⟨s, hs, _⟩ := regularInCodimensionOne hx U t hp
  let z := X.S.presheaf.germ U x hm s
  have hz : algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t :=
    (X.S.algebraMap_germ_eq_germToFunctionField hm _).trans hs
  refine ⟨z, hz, ?_⟩
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U,hU⟩ hm]
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    by_cases h0 : a = 0
    · subst a
      exact Ideal.zero_mem _
    let r := X.S.germToFunctionField U a
    have hr : r ≠ 0 := (map_ne_zero_iff _ (X.S.germToFunctionField_injective U)).mpr h0
    have hn (P : Prime X) (h : P.val ∈ U) : 0 ≤ ord P (r / t) := by
      have hi := ha inferInstance h0 P h
      rw [he P (hle h)] at hi
      rw [ord, Scheme.ord_div _ hr ht0, sub_nonneg]
      exact Int.cast_le.mp hi
    obtain ⟨b, hb⟩ := Session1.germ_of_order_nonneg hx hm _ hn
    refine Ideal.mem_span_singleton.mpr ⟨b, ?_⟩
    apply FaithfulSMul.algebraMap_injective _ X.S.functionField
    change algebraMap (X.S.presheaf.stalk x) X.S.functionField (X.S.presheaf.germ U x hm a) = _
    rw [X.S.algebraMap_germ_eq_germToFunctionField hm, map_mul, hz, hb, mul_div_cancel₀ _ ht0]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Ideal.mem_map_of_mem
    intro _ _ P hP
    exact (he P (hle hP)).trans_le (by rw [← hs])

lemma stalkSup {ι : Type*} (I : ι → X.S.IdealSheafData) (x : X.S) :
    IdealSheafData.stalk (⨆ i, I i) x = ⨆ i, IdealSheafData.stalk (I i) x := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  simp only [IdealSheafData.stalk_eq_map_germ _ x ⟨U,hU⟩ hx, Scheme.IdealSheafData.ideal_iSup,
    iSup_apply, Ideal.map_iSup]

end BCHM.NV
end
end
