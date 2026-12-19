module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Minimal generators of an ideal from a given spanning set and the
length of the corresponding successive quotient. -/
@[expose] public noncomputable section
open Module IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session1.Loss
variable {R : Type u} [CommRing R] [IsLocalRing R] {d : ℕ}

omit [IsLocalRing R] in
private theorem select (s : Finset R) :
    ∃ t : Finset R, t ⊆ s ∧ Ideal.span (↑t : Set R) = Ideal.span (↑s : Set R) ∧
      ∀ x ∈ t, x ∉ Ideal.span (↑(t.erase x) : Set R) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∀ x ∈ s, x ∉ Ideal.span (↑(s.erase x) : Set R)
    · exact ⟨s,Finset.Subset.refl _,rfl,h⟩
    push Not at h
    obtain ⟨x,hx,h⟩ := h
    obtain ⟨t,ht,he,hh⟩ := ih _ (Finset.erase_ssubset hx)
    refine ⟨t,ht.trans (Finset.erase_subset ..),he.trans ?_,hh⟩
    apply le_antisymm (Ideal.span_mono (Finset.coe_subset.mpr (Finset.erase_subset ..)))
    apply Ideal.span_le.mpr
    intro y hy
    by_cases hxy : y = x
    · exact hxy.symm ▸ h
    exact Ideal.subset_span (Finset.mem_erase.mpr ⟨hxy,hy⟩)

def Independent (b : Fin d → R) (J : Ideal R) : Prop :=
  ∀ c : Fin d → R, ∑ i, c i*b i ∈ maximalIdeal R * J → ∀ i, c i ∈ maximalIdeal R

private lemma minimal {s : Finset R} (hs : ∀ x ∈ s, x ∉ Ideal.span (↑(s.erase x) : Set R))
    (e : Fin d ≃ s) :
    Independent (fun i => (e i).val) (Ideal.span (↑s : Set R)) := by
  intro c hc i
  let b := fun j => (e j).val
  let I := Ideal.span (↑(s.erase (b i)) : Set R)
  have hi : b i ∉ I := hs _ (e i).property
  have he : Ideal.span (↑s : Set R) = Ideal.span {b i} ⊔ I := by
    unfold I
    rw [← Ideal.span_insert,← Finset.coe_insert,Finset.insert_erase (e i).property]
  rw [he,Ideal.mul_sup] at hc
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hc
  obtain ⟨a,ha,rfl⟩ := Ideal.mem_mul_span_singleton.mp hx
  have hmem : (c i-a)*b i ∈ I := by
    let S := Finset.univ.erase i
    have hsum : ∑ j ∈ S, c j*b j ∈ I := by
      apply Submodule.sum_mem
      intro j hj
      have hne : b j ≠ b i :=
        fun h => (Finset.mem_erase.mp hj).1 (e.injective (Subtype.ext h))
      exact Ideal.mul_mem_left I _ (Ideal.subset_span
        (Finset.mem_erase.mpr ⟨hne,(e j).property⟩))
    change a*b i + y = ∑ j, c j*b j at hxy
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hxy
    have hh : (c i-a)*b i = y-∑ j ∈ S, c j*b j := by
      unfold S
      rw [sub_mul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm y]; exact hxy.symm)
    rw [hh]
    exact sub_mem (Ideal.mul_le_right hy) hsum
  by_contra h
  have hu : IsUnit (c i-a) := notMem_maximalIdeal.mp (fun h' =>
    h (by simpa using add_mem h' ha))
  exact hi ((Ideal.unit_mul_mem_iff_mem I hu).mp hmem)

theorem generators [IsNoetherianRing R] (W : Set R) :
    ∃ (d : ℕ) (b : Fin d → R), (∀ i, b i ∈ W) ∧ Ideal.span (Set.range b) = Ideal.span W ∧
      Independent b (Ideal.span W) := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) W).mp
    (Ideal.span W).fg_of_isNoetherianRing
  obtain ⟨t,ht,he',hm⟩ := select s
  have heq : Ideal.span W = Ideal.span (↑t : Set R) := he.trans he'.symm
  let e := t.equivFin.symm
  have hr : Set.range (fun i => (e i).val) = (↑t : Set R) := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x,hx⟩,by simp⟩⟩
  rw [heq]
  exact ⟨_,_,fun i => hs (ht (e i).property),congrArg Ideal.span hr,minimal hm e⟩

private def symbol (J : Ideal R) (t : R) (ht : t ∈ J) :
    (R ⧸ maximalIdeal R) →ₗ[R] (R ⧸ (maximalIdeal R * J)) :=
  (maximalIdeal R).liftQ ((maximalIdeal R * J).mkQ.comp (LinearMap.mulRight R t))
    (fun _ hr => (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_mul hr ht))

lemma length_step (J : Ideal R) (b : Fin d → R)
    (hb : Ideal.span (Set.range b) = J) (hi : Independent b J) :
    Module.length R (R ⧸ (maximalIdeal R * J)) = d + Module.length R (R ⧸ J) := by
  let I := maximalIdeal R * J
  have h : I ≤ J := Ideal.mul_le_right
  have hmem (i) : b i ∈ J := by rw [← hb]; exact Ideal.subset_span (Set.mem_range_self i)
  let F : (Fin d → R ⧸ maximalIdeal R) →ₗ[R] R ⧸ I :=
    ∑ i, (symbol J (b i) (hmem i)).comp (LinearMap.proj i)
  let G : (R ⧸ I) →ₗ[R] R ⧸ J :=
    I.liftQ J.mkQ (fun _ hr => (Submodule.Quotient.mk_eq_zero _).mpr (h hr))
  have hF (c : Fin d → R) : F (fun i => (maximalIdeal R).mkQ (c i)) =
      I.mkQ (∑ i, c i*b i) := by
    unfold F
    rw [LinearMap.sum_apply,map_sum]
    rfl
  have hf : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x
    choose c hc using fun i => (maximalIdeal R).mkQ_surjective (x i)
    rw [← funext hc,hF]
    intro hx
    exact funext fun i => (Submodule.Quotient.mk_eq_zero _).mpr
      (hi c ((Submodule.Quotient.mk_eq_zero I).mp hx) i)
  have hg : Function.Surjective G := by
    intro x
    obtain ⟨a,rfl⟩ := J.mkQ_surjective x
    exact ⟨I.mkQ a,rfl⟩
  have he : Function.Exact F G := by
    intro x
    obtain ⟨a,rfl⟩ := I.mkQ_surjective x
    change J.mkQ a = 0 ↔ _
    constructor
    · intro hx
      have ha := (Submodule.Quotient.mk_eq_zero J).mp hx
      rw [← hb] at ha
      obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp ha
      exact ⟨_,hF c⟩
    rintro ⟨x,hx⟩
    choose c hc using fun i => (maximalIdeal R).mkQ_surjective (x i)
    rw [← funext hc,hF] at hx
    change G (I.mkQ a) = 0
    rw [← hx]
    apply (Submodule.Quotient.mk_eq_zero J).mpr
    exact Submodule.sum_mem J (fun i _ => Ideal.mul_mem_left J _ (hmem i))
  have hone : Module.length R (R ⧸ maximalIdeal R) = 1 :=
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_quot_maximal.mpr
      ⟨maximalIdeal R,inferInstance,⟨LinearEquiv.refl R _⟩⟩)
  rw [Module.length_eq_add_of_exact _ _ hf hg he,Module.length_pi,hone,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin,mul_one]

end BCHM.Session1.Loss
end
