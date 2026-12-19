module

public import BCHM.Session1.Polarization
public import BCHM.Session1.MultiProduct
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! The leading polynomial of the powers of products of linear systems,
written as the diagonal of a positive separately additive map. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Topology
namespace BCHM.Session1
namespace Multi
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {r s n : ℕ}

def Positive (n : ℕ) (v : (Fin r → ℕ) → ℝ) : Prop :=
  ∃ M : (Fin n → Fin r → ℕ) → ℝ, Polar.Separate (fun _ => True) M ∧
    (∀ A, 0 ≤ M A) ∧ ∀ p, (∀ i, 0 < p i) → v p = M (fun _ => p)

lemma Positive.congr {u v : (Fin r → ℕ) → ℝ} (h : Positive n u)
    (he : ∀ p, (∀ i, 0 < p i) → v p = u p) : Positive n v := by
  obtain ⟨M,hM,hp,hq⟩ := h
  exact ⟨M,hM,hp,fun p h => (he p h).trans (hq p h)⟩

lemma Positive.scale {u : (Fin r → ℕ) → ℝ} (h : Positive n u) {c : ℝ} (hc : 0 ≤ c) :
    Positive n (fun p => c * u p) := by
  obtain ⟨M,hM,hp,hq⟩ := h
  refine ⟨fun A => c * M A,?_,fun A => mul_nonneg hc (hp A),fun p h => congrArg (c * ·) (hq p h)⟩
  intro A hA i a b ha hb
  dsimp only
  rw [hM A hA i a b ha hb,mul_add]

lemma Positive.sum {ι : Type*} [Fintype ι] (u : ι → (Fin r → ℕ) → ℝ)
    (h : ∀ i, Positive n (u i)) :
    Positive n (fun p => ∑ i, u i p) := by
  unfold Positive at *
  choose M hm hp he using h
  refine ⟨fun A => ∑ i, M i A,?_,fun A => Finset.sum_nonneg fun i _ => hp i A,
    fun p h => Finset.sum_congr rfl fun i _ => he i p h⟩
  intro A hA i a b ha hb
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hm j A hA i a b ha hb

lemma positive_monomial (d : Fin r → ℕ) (hd : ∑ i, d i = n) :
    Positive n (mon d) := by
  let I := Σ i, Fin (d i)
  have hi : Fintype.card I = n := by simpa [I,Fintype.card_sigma] using hd
  let e : Fin n ≃ I := (Fintype.equivFinOfCardEq hi).symm
  let L (A : Fin n → Fin r → ℕ) (i : Fin n) := (A i (e i).1 : ℝ)
  refine ⟨fun A => ∏ i, L A i,?_,fun A => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _,?_⟩
  · intro A _ i a b _ _
    have he (v : Fin r → ℕ) : L (Function.update A i v) =
        Function.update (L A) i (v (e i).1 : ℝ) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [L]
      simp [L,hj]
    simp only [he, Finset.prod_update_of_mem (Finset.mem_univ i),Pi.add_apply,Nat.cast_add,add_mul]
  · intro p _
    have h := e.prod_comp (fun j : I => (p j.1 : ℝ))
    simp only [I,Fintype.prod_sigma,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
    exact h.symm

lemma term_positive {N : ℕ} (a : Pattern r s N) :
    Positive n (fun p => coeff n a * mon (powers a) p) := by
  by_cases h : total a = n
  · exact (positive_monomial _ h).scale (coeff_nonneg a)
  simp only [coeff,ite_eq_right h,zero_mul]
  exact ⟨fun _ => 0,fun _ _ _ _ _ _ _ => (zero_add _).symm,
    fun _ => le_rfl,fun _ _ => rfl⟩

theorem positive_rank (k : Type*) [Field k] [Algebra k F] (x : Fin r → Fin s → F)
    (v : (Fin r → ℕ) → ℝ)
    (hv : ∀ p, (∀ i, 0 < p i) → Tendsto
      (fun m : ℕ => (rank k x p m : ℝ) / (m : ℝ)^n) atTop (𝓝 (v p))) :
    Positive n v := by
  obtain ⟨N,hN⟩ := bounded_test k x
  have test : ∀ e, bad k x e ↔ bad k x (base (trim N e)) := hN
  refine (Positive.sum (fun a : Valid k x N => fun p =>
    coeff n a.val * mon (powers a.val) p) (fun a => term_positive a.val)).congr ?_
  exact fun p hp => leading test hp (hv p hp)

private lemma common_generators (A : Fin r → Submodule k F) (ha : ∀ i, (A i).FG) :
    ∃ (s : ℕ) (x : Fin r → Fin s → F), ∀ i, Submodule.span k (Set.range (x i)) = A i := by
  choose t y hy using fun i => Submodule.fg_iff_exists_fin_generating_family.mp (ha i)
  let s := Finset.univ.sup t
  let x (i : Fin r) (j : Fin s) := if h : j.val < t i then y i ⟨j.val,h⟩ else 0
  refine ⟨s,x,fun i => ?_⟩
  rw [← hy]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    unfold x
    split
    · exact Submodule.subset_span (Set.mem_range_self _)
    · exact zero_mem _
  · refine Submodule.span_mono ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val, j.isLt.trans_le (Finset.le_sup (f := t) (Finset.mem_univ i))⟩,
      dite_eq_left j.isLt⟩

theorem positive_product (A : Fin r → Submodule k F) (ha : ∀ i, (A i).FG)
    (v : (Fin r → ℕ) → ℝ)
    (hv : ∀ p, (∀ i, 0 < p i) → Tendsto
      (fun m : ℕ => (Module.finrank k ((∏ i, A i ^ p i) ^ m : Submodule k F) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 (v p))) :
    Positive n v := by
  obtain ⟨s,x,hx⟩ := common_generators A ha
  refine positive_rank k x v fun p hp => ?_
  refine (hv p hp).congr' ?_
  filter_upwards with m
  have he : (∏ i, A i ^ p i) = ∏ i, (Submodule.span k (Set.range (x i))) ^ p i :=
    Finset.prod_congr rfl fun i _ => congrArg (· ^ p i) (hx i).symm
  rw [product_rank,he]

end Multi
end BCHM.Session1
end
