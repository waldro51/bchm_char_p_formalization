module

public import BCHM.Session5.MovFieldTranscendence
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Monomials of bounded exponent in the differences of a transcendence
basis span the jets, up to a fixed multiplicative factor for the
finite algebraic extension. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

open Submodule

section
variable {A : Type u} [CommRing A] [Algebra Ω A]

lemma adjoinStable [Algebra K A] [IsScalarTower K Ω A] (M : Submodule Ω A) [Module.Finite Ω M] (u : R →ₐ[K] A)
    {T : Set R} (hT : ∀ t ∈ T, ∀ a ∈ M, u t * a ∈ M)
    {s : R} (hs : s ∈ IntermediateField.adjoin K T) :
    ∀ a ∈ M, u s * a ∈ M := by
  induction hs using IntermediateField.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap b =>
    intro a ha
    rw [u.commutes,IsScalarTower.algebraMap_apply K Ω A,← Algebra.smul_def]
    exact M.smul_mem _ ha
  | add x y _ _ hx hy =>
    intro a ha
    rw [map_add,add_mul]
    exact M.add_mem (hx _ ha) (hy _ ha)
  | mul x y _ _ hx hy =>
    intro a ha
    rw [map_mul,mul_assoc]
    exact hx _ (hy _ ha)
  | inv x _ hx =>
    by_cases h : x = 0
    · simp [h]
    let g : M →ₗ[Ω] M := {
      toFun a := ⟨u x * a.val,hx _ a.property⟩
      map_add' a b := Subtype.ext (mul_add _ _ _)
      map_smul' a b := Subtype.ext (mul_smul_comm _ _ _) }
    have hc (a : M) : u x⁻¹ * (g a).val = a.val := by
      change u _ * (u _ * a.val) = _
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ h,map_one,one_mul]
    have hi : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      rw [← hc a,hab,hc]
    intro a ha
    obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective hi ⟨a,ha⟩
    have he : (g b).val = a := congrArg Subtype.val hb
    rw [← he,hc]
    exact b.property

lemma mulMonomial {ι : Type u} [Fintype ι] {m : ℕ}
    (z : ι → A) (hz : ∀ i, z i ^ m = 0) (i : ι) (a : ι → Fin m) :
    z i * (∏ j, z j ^ (a j).val) = 0 ∨
    ∃ b : ι → Fin m, z i * (∏ j, z j ^ (a j).val) = ∏ j, z j ^ (b j).val := by
  rw [← Finset.mul_prod_erase _ (fun j => z j ^ (a j).val) (Finset.mem_univ i),
    ← mul_assoc,← pow_succ']
  by_cases h : (a i).val + 1 < m
  · right
    let b := Function.update a i (⟨_,h⟩ : Fin m)
    refine ⟨b,?_⟩
    rw [← Finset.mul_prod_erase _ (fun j => z j ^ (b j).val) (Finset.mem_univ i)]
    congr 1
    · simp [b]
    exact Finset.prod_congr rfl fun j hj => by
      rw [show b j = a j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  left
  rw [show (a i).val+1=m by omega,hz,zero_mul]

end

def jet (x : R →ₐ[K] Ω) (m : ℕ) : R →ₐ[K] (Ω ⊗[K] R) ⧸ (ideal x ^ m) :=
  ((Ideal.Quotient.mkₐ Ω (ideal x ^ m)).restrictScalars K).comp
    Algebra.TensorProduct.includeRight

lemma jet_span {ι : Type u} [Fintype ι] {t : ι → R} (ht : IsTranscendenceBasis K t)
    [Algebra.EssFiniteType K R] (x : R →ₐ[K] Ω) {m : ℕ} (hm : 0 < m) :
    let L := IntermediateField.adjoin K (Set.range t)
    ∃ z : ((ι → Fin m) × Fin (Module.finrank L R)) →
      (Ω ⊗[K] R) ⧸ (ideal x ^ m), ∀ r, jet x m r ∈ span Ω (Set.range z) := by
  intro L
  have : Algebra.IsAlgebraic L R := ht.isAlgebraic_field
  have : Algebra.EssFiniteType L R := Algebra.EssFiniteType.of_comp K L R
  have : FiniteDimensional L R := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let b := Module.finBasis L R
  let A := (Ω ⊗[K] R) ⧸ (ideal x ^ m)
  let u := jet x m
  let z (i : ι) := u (t i) - algebraMap Ω A (x (t i))
  have hz (i : ι) : z i ^ m = 0 := by
    change (Ideal.Quotient.mk (ideal x ^ m) _ - Ideal.Quotient.mk (ideal x ^ m) _) ^ m = 0
    rw [← map_sub,← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (delta_mem x _) m)
  let f (v : (ι → Fin m) × Fin (Module.finrank L R)) : A :=
    (∏ i, z i ^ (v.1 i).val) * u (b v.2)
  let M := span Ω (Set.range f)
  have : Module.Finite Ω M := Module.Finite.span_of_finite Ω (Set.finite_range f)
  have hmem (a : ι → Fin m) (j) : (∏ i, z i ^ (a i : Fin m).val) * u (b j) ∈ M :=
    subset_span (Set.mem_range_self (a,j))
  have ht' (s) (hs : s ∈ Set.range t) (a) (ha : a ∈ M) : u s * a ∈ M := by
    obtain ⟨i,rfl⟩ := hs
    have hd : z i * a ∈ M := by
      induction ha using Submodule.span_induction with
      | mem a h =>
        obtain ⟨⟨e,j⟩,rfl⟩ := h
        change z i * ((∏ j, z j ^ (e j).val) * u (b j)) ∈ M
        rw [← mul_assoc]
        rcases mulMonomial z hz i e with he | ⟨e',he⟩
        · rw [he,zero_mul]; exact M.zero_mem
        rw [he]
        exact hmem _ _
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact M.add_mem h₁ h₂
      | smul r v _ hv => rw [mul_smul_comm]; exact M.smul_mem r hv
    have h' := M.add_mem hd (M.smul_mem (x (t i)) ha)
    simpa only [z,sub_mul,Algebra.smul_def,sub_add_cancel] using h'
  refine ⟨f,fun r => ?_⟩
  rw [← b.sum_repr r]
  rw [map_sum]
  refine M.sum_mem fun j _ => ?_
  rw [Algebra.smul_def,map_mul]
  refine adjoinStable M u ht' ((b.repr r j).property) _ ?_
  simpa using hmem (fun _ => ⟨0,hm⟩) j

theorem jet_size [Algebra.EssFiniteType K R] (x : R →ₐ[K] Ω) {n : ℕ}
    (hn : Algebra.trdeg K R = n) :
    ∃ a : ℕ, ∀ m : ℕ, 0 < m → ∀ {ι : Type*} [Fintype ι] (v : ι → R),
      LinearIndependent Ω (fun i => jet x m (v i)) → Fintype.card ι ≤ m^n * a := by
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K R
  have := finite_of_isTranscendenceBasis ht
  let _ := Fintype.ofFinite t
  let L := IntermediateField.adjoin K (Set.range (Subtype.val : t → R))
  have he : Fintype.card t = n := by
    have hh := ht.cardinalMk_eq_trdeg.trans hn
    rw [Cardinal.mk_fintype] at hh
    exact_mod_cast hh
  refine ⟨Module.finrank L R,fun m hm ι _ v hv => ?_⟩
  obtain ⟨f,hf⟩ := jet_span ht x hm
  have hb : span Ω (Set.range fun i => jet x m (v i)) ≤ span Ω (Set.range f) :=
    span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf _)
  have := Module.Finite.span_of_finite Ω (Set.finite_range f)
  rw [((linearIndependent_iff_card_eq_finrank_span).mp hv)]
  exact (Submodule.finrank_mono hb).trans ((finrank_range_le_card f).trans_eq (by
    simp [Fintype.card_fun,he,L]))

end BCHM.NV.FieldJet
end

