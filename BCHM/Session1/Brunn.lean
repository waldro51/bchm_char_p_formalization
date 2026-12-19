module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A discrete multiplicative Brunn–Minkowski inequality. In each
coordinate allow an extra 0 or 1. At each common level of the normalized
slice sizes the one-dimensional sumset has at least the sum of the two
cardinalities. All comparisons can be made over the natural numbers. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace BCHM.Session1.Brunn

private lemma one_dim (A B C : Finset ℕ) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ i ∈ A, ∀ j ∈ B, i+j ∈ C ∧ i+j+1 ∈ C) :
    A.card + B.card ≤ C.card := by
  let x := A.max' ha
  let y := B.min' hb
  have hx : x ∈ A := max'_mem A ha
  have hy : y ∈ B := min'_mem B hb
  have e : Disjoint (A.image (fun i => i+y)) (B.image (fun j => x+j+1)) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,he⟩ := mem_image.mp hz'
    have hi' : i ≤ x := le_max' _ i hi
    have hj' : y ≤ j := min'_le _ j hj
    omega
  have hsub : A.image (fun i => i+y) ∪ B.image (fun j => x+j+1) ⊆ C := by
    intro z hz
    rcases mem_union.mp hz with h₁|h₂
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
      exact (h i hi y hy).1
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h₂
      exact (h x hx j hj).2
  have hb := card_le_card hsub
  rwa [card_union_of_disjoint e,card_image_of_injective _ (by intro i j h; dsimp at h; omega),
    card_image_of_injective _ (by intro i j h; dsimp at h; omega)] at hb

private lemma layers (A : Finset ℕ) (f : ℕ → ℕ) (m : ℕ) (h : ∀ i ∈ A, f i ≤ m) :
    (∑ t ∈ range m, (A.filter (fun i => t < f i)).card) = ∑ i ∈ A, f i := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_filter,show (range m).filter (fun t => t < f i) = range (f i) by
    ext t
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun ht => ht.trans_le (h i hi),card_range]

private lemma count_layers (s : Finset ℕ) {c m v : ℕ}
    (h : ∀ t ∈ s, c*(t+1)^2 ≤ m*v^2) : c*s.card^2 ≤ m*v^2 := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have hm : s ⊆ range (s.max' hs + 1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (le_max' s x hx))
  have he := card_le_card hm
  rw [card_range] at he
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 2)).trans (h _ (max'_mem s hs))

private lemma sum_bound (s : Finset ℕ) (a b : ℕ → ℕ) {c m : ℕ}
    (h : ∀ i ∈ s, c*(a i)^2 ≤ m*(b i)^2) :
    c*(∑ i ∈ s, a i)^2 ≤ m*(∑ i ∈ s, b i)^2 := by
  rw [sq,sq,sum_mul_sum,sum_mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  convert Nat.mul_le_mul (h i hi) (h j hj) using 1 <;> ring

private lemma weighted (A B C : Finset ℕ) (f g v : ℕ → ℕ) (c : ℕ)
    (h : ∀ i ∈ A, ∀ j ∈ B, ∀ t : ℕ, t ≤ 1 →
      i+j+t ∈ C ∧ c * f i * g j ≤ v (i+j+t)^2) :
    4 * c * (∑ i ∈ A, f i) * (∑ j ∈ B, g j) ≤ (∑ k ∈ C, v k)^2 := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp
  rcases B.eq_empty_or_nonempty with rfl|hb
  · simp
  obtain ⟨a,ha,hA⟩ := exists_max_image A f ha
  obtain ⟨b,hb,hB⟩ := exists_max_image B g hb
  let m := f a * g b
  by_cases hm : m = 0
  · rcases Nat.mul_eq_zero.mp hm with hx|hx
    · rw [sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero ((hA i hi).trans hx.le))]
      simp
    · rw [sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero ((hB i hi).trans hx.le))]
      simp
  let Z := fun t k : ℕ => c*(t+1)^2 ≤ m*(v k)^2
  let F := fun i => f i * g b
  let G := fun j => g j * f a
  have aux (t : ℕ) (ht : t ∈ range m) :
      (A.filter (fun i => t < F i)).card + (B.filter (fun j => t < G j)).card ≤
        (C.filter (Z t)).card := by
    have ht' := mem_range.mp ht
    refine one_dim _ _ _ ⟨a,mem_filter.mpr ⟨ha,ht'⟩⟩
      ⟨b,mem_filter.mpr ⟨hb,by simpa [m,G,mul_comm] using ht'⟩⟩ ?_
    intro i hi j hj
    obtain ⟨hi,hfi⟩ := mem_filter.mp hi
    obtain ⟨hj,hgj⟩ := mem_filter.mp hj
    have hw (r : ℕ) (hr : r ≤ 1) : i+j+r ∈ C.filter (Z t) := by
      obtain ⟨hk,hv⟩ := h i hi j hj r hr
      apply mem_filter.mpr
      refine ⟨hk,?_⟩
      calc
        c*(t+1)^2 ≤ c * (F i * G j) :=
          Nat.mul_le_mul_left c (by rw [sq]; exact Nat.mul_le_mul hfi hgj)
        _ = m * (c * f i * g j) := by unfold F G m; ring
        _ ≤ m * (v (i+j+r))^2 := Nat.mul_le_mul_left _ hv
    exact ⟨hw 0 (by decide),hw 1 le_rfl⟩
  have hh := sum_le_sum aux
  rw [sum_add_distrib,layers A F _ (fun i hi => Nat.mul_le_mul_right _ (hA i hi)),
    layers B G _ (fun j hj => (Nat.mul_le_mul_right (f a) (hB j hj)).trans_eq (mul_comm _ _))] at hh
  let u := fun k => ((range m).filter (fun t => Z t k)).card
  have eq : (∑ t ∈ range m, (C.filter (Z t)).card) = ∑ k ∈ C, u k := by
    simp only [u,card_filter]
    exact sum_comm
  rw [eq] at hh
  unfold F G at hh
  rw [← sum_mul,← sum_mul] at hh
  have h' := sum_bound C u v (m := m) (c := c) (fun k _ =>
    count_layers _ (fun t ht => (mem_filter.mp ht).2))
  let p := ∑ i ∈ A, f i
  let q := ∑ j ∈ B, g j
  have ham : 4 * (p*g b) * (q*f a) ≤ (p*g b + q*f a)^2 := by
    have hsq := sq_nonneg ((p*g b : ℕ) - (q*f a : ℤ))
    zify
    push_cast at hsq
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
  calc
    m * (4*c*p*q) = c*(4*(p*g b)*(q*f a)) := by unfold m; ring
    _ ≤ c*(p*g b+q*f a)^2 := Nat.mul_le_mul_left _ ham
    _ ≤ c*(∑ k ∈ C,u k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)
    _ ≤ _ := h'

abbrev Vector (n : ℕ) := Fin n → ℕ
variable {n : ℕ}

private def slice (A : Finset (Vector (n+1))) (i : ℕ) : Finset (Vector n) :=
  (A.filter (fun a => a 0 = i)).image (fun a j => a j.succ)

private lemma slice_card (A : Finset (Vector (n+1))) :
    A.card = ∑ i ∈ A.image (fun a => a 0), (slice A i).card := by
  rw [card_eq_sum_card_image (fun a => a 0) A]
  apply sum_congr rfl
  intro i _
  apply Eq.symm
  apply card_image_of_injOn
  intro a ha b hb e
  have h0 := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  exact funext (Fin.cases h0 (fun j => congrFun e j))

private lemma slice_iff {A : Finset (Vector (n+1))} {i : ℕ} {x : Vector n} :
    x ∈ slice A i ↔ Fin.cons i x ∈ A := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨ha',rfl⟩ := mem_filter.mp ha
    have hEq : Fin.cons (a 0) (fun j : Fin n => a j.succ) = a := by
      ext i
      cases i using Fin.cases <;> simp
    exact (congrArg (fun v => v ∈ A) hEq).mpr ha'
  intro h
  exact mem_image.mpr ⟨Fin.cons i x,mem_filter.mpr ⟨h,by simp⟩,by ext; simp⟩

theorem discrete (A B C : Finset (Vector n)) (h : ∀ x ∈ A, ∀ y ∈ B,
    ∀ z : Vector n, (∀ i, z i ≤ 1) → x+y+z ∈ C) :
    4^n * A.card * B.card ≤ C.card^2 := by
  induction n with
  | zero =>
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    rcases B.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · simp
    have hh := card_pos.mpr (show C.Nonempty from ⟨_,h x hx y hy 0 (by simp)⟩)
    have he (S : Finset (Vector 0)) : S.card ≤ 1 :=
      card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
    have ha := he A
    have hb := he B
    rw [pow_zero,one_mul]
    exact (Nat.mul_le_mul ha hb).trans (by simpa using Nat.one_le_pow 2 _ hh)
  | succ n ih =>
    rw [pow_succ',slice_card A,slice_card B,slice_card C]
    apply weighted
    intro i hi j hj t ht
    have h' (x) (hx : x ∈ slice A i) (y) (hy : y ∈ slice B j) (z : Vector n) (hz : ∀ l, z l ≤ 1) :
        x+y+z ∈ slice C (i+j+t) := by
      have he := h _ (slice_iff.mp hx) _ (slice_iff.mp hy) (Fin.cons t z)
        (Fin.cases (by simpa) (fun l => by simpa using hz l))
      rw [slice_iff]
      convert he using 1
      ext l
      cases l using Fin.cases <;> simp
    refine ⟨?_,ih _ _ _ h'⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨_,h _ ha _ hb (fun _ => t) (fun _ => ht),rfl⟩

end BCHM.Session1.Brunn
end
