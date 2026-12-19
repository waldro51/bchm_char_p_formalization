module

import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import BCHM.Session1.Differences
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! Polarization by telescoping the first differences. The separate
additivity is only needed on the original semigroup. -/
@[expose] public noncomputable section
namespace BCHM.Session1.Polar
variable {E : Type*} [AddCommSemigroup E] {n : ℕ} {S : E → Prop}

def Separate (S : E → Prop) (M : (Fin n → E) → ℝ) : Prop :=
  ∀ A : Fin n → E, (∀ i, S (A i)) → ∀ (i : Fin n) (a b : E), S a → S b →
    M (Function.update A i (a+b)) =
      M (Function.update A i a) + M (Function.update A i b)

lemma insert_ok {D : Fin n → E} {a : E} (i : Fin (n+1)) (ha : S a) (hd : ∀ j, S (D j)) :
    ∀ j, S (Fin.insertNth (α := fun _ => E) i a D j) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa using ha
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  simpa using hd l

lemma Separate.insert {M : (Fin (n+1) → E) → ℝ} (h : Separate S M)
    (i : Fin (n+1)) {a : E} (ha : S a) :
    Separate S (fun A => M (Fin.insertNth i a A)) := by
  intro A hA j b c hb hc
  simp only [Fin.insertNth_update]
  exact h _ (insert_ok i ha hA) _ _ _ hb hc

def symSum : {n : ℕ} → ((Fin n → E) → ℝ) → (Fin n → E) → ℝ
  | 0,M,D => M D
  | n+1,M,D => ∑ i : Fin (n+1),
    symSum (fun A => M (Fin.insertNth i (D 0) A)) (fun j : Fin n => D j.succ)

lemma symSum_nonneg {M : (Fin n → E) → ℝ} {D : Fin n → E}
    (hm : ∀ A, (∀ i, S (A i)) → 0 ≤ M A) (hd : ∀ j, S (D j)) :
    0 ≤ symSum M D := by
  induction n with
  | zero => exact hm D hd
  | succ n ih =>
    rw [symSum]
    refine Finset.sum_nonneg fun i _ => ih ?_ (fun j => hd j.succ)
    exact fun A hA => hm _ (insert_ok i (hd 0) hA)

private lemma insert_perm (D : Fin (n+1) → E) (i : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    ∃ e : Equiv.Perm (Fin (n+1)),
      Fin.insertNth i (D 0) ((fun j : Fin n => D j.succ) ∘ p) = D ∘ e := by
  let e : Fin (n+1) → Fin (n+1) := Fin.insertNth i 0 (fun j => (p j).succ)
  have h : Function.Surjective e := by
    intro j
    induction j using Fin.cases with
    | zero => exact ⟨i,by simp [e]⟩
    | succ j => exact ⟨i.succAbove (p.symm j),by simp [e]⟩
  refine ⟨Equiv.ofBijective e (Finite.surjective_iff_bijective.mp h),?_⟩
  change _ = D ∘ e
  funext j
  by_cases hj : j = i
  · subst j
    simp [e]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  simp [e]

theorem symSum_eq {M : (Fin n → E) → ℝ} {D : Fin n → E} {c : ℝ}
    (h : ∀ e : Equiv.Perm (Fin n), M (D ∘ e) = c) :
    symSum M D = n.factorial * c := by
  induction n with
  | zero =>
    simpa [symSum] using h (Equiv.refl _)
  | succ n ih =>
    rw [symSum]
    have he (i : Fin (n+1)) : symSum (fun A => M (Fin.insertNth i (D 0) A))
        (fun j : Fin n => D j.succ) = n.factorial * c := by
      refine ih fun e => ?_
      obtain ⟨u,hu⟩ := insert_perm D i e
      rw [hu,h]
    simp_rw [he]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.factorial_succ,Nat.cast_mul,mul_assoc]

private def stage (A : Fin (n+1) → E) (y : E) (l : ℕ) (i : Fin (n+1)) :=
  if i.val < l then A i + y else A i

private lemma stage_ok {A : Fin (n+1) → E} {y : E} (hs : ∀ a b, S a → S b → S (a+b))
    (ha : ∀ i, S (A i)) (hy : S y) (l : ℕ) (i : Fin (n+1)) : S (stage A y l i) := by
  unfold stage
  split
  · exact hs _ _ (ha i) hy
  exact ha i

private lemma telescope {M : (Fin (n+1) → E) → ℝ} (hs : ∀ a b, S a → S b → S (a+b))
    (hm : Separate S M) (A : Fin (n+1) → E) (ha : ∀ i, S (A i)) (y : E) (hy : S y) :
    M (fun i => A i + y) - M A =
      ∑ i : Fin (n+1), M (Fin.insertNth i y (stage A y i.val ∘ i.succAbove)) := by
  let f (l : ℕ) := M (stage A y l)
  have h0 : stage A y 0 = A := by ext; simp [stage]
  have h1 : stage A y (n+1) = (fun i => A i + y) :=
    funext fun i => ite_eq_left i.isLt
  have he : ∑ i : Fin (n+1), (f (i.val+1)-f i.val) = M (fun i => A i + y) - M A := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1)-f j), Finset.sum_range_sub]
    simp only [f,h0,h1]
  rw [← he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : stage A y (i.val+1) = Function.update (stage A y i.val) i (A i+y) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [stage]
    rw [Function.update_of_ne h]
    have : j.val ≠ i.val := fun e => h (Fin.ext e)
    simp only [stage,show j.val < i.val+1 ↔ j.val < i.val by omega]
  have hbase : Function.update (stage A y i.val) i (A i) = stage A y i.val := by
    have e : stage A y i.val i = A i := by simp [stage]
    exact e ▸ Function.update_eq_self i (stage A y i.val)
  unfold f
  rw [heq,hm _ (stage_ok hs ha hy i.val) i _ _ (ha i) hy,hbase,add_sub_cancel_left]
  exact congrArg M (Fin.insertNth_removeNth i y (stage A y i.val)).symm

theorem diff_diagonal_aux {M : (Fin n → E) → ℝ} (hs : ∀ a b, S a → S b → S (a+b))
    (hm : Separate S M) {D : Fin n → E} (hd : ∀ i, S (D i))
    (G : E → Fin n → E) (hg : ∀ x, S x → ∀ i, S (G x i))
    (he : ∀ x y, S x → S y → ∀ i, G (x+y) i = G x i + y)
    {x : E} (hx : S x) :
    diff (fun z => M (G z)) D x = symSum M D := by
  induction n generalizing x with
  | zero => exact congrArg M (Subsingleton.elim (G x) D)
  | succ n ih =>
    let v := D 0
    let B (i : Fin (n+1)) (z : E) := stage (G z) v i.val ∘ i.succAbove
    let L (i : Fin (n+1)) (z : E) := M (Fin.insertNth i v (B i z))
    have hd' : ∀ j : Fin n, S (D j.succ) := fun j => hd _
    have hdiff (z : E) (hz : S z) :
        M (G (z+v)) - M (G z) = ∑ i, L i z := by
      rw [funext (he z v hz (hd 0))]
      exact telescope hs hm _ (hg z hz) v (hd 0)
    rw [diff,← diff_step]
    have eq : diff (fun z => M (G (z+v))-M (G z)) (fun j : Fin n => D j.succ) x =
        diff (fun z => ∑ i, L i z) (fun j : Fin n => D j.succ) x := by
      have aux {m : ℕ} (A : Fin m → E) (hA : ∀ i, S (A i)) (p q : E → ℝ)
          (hp : ∀ y, S y → p y = q y) (y : E) (hy : S y) : diff p A y = diff q A y := by
        induction m generalizing y with
        | zero => exact hp _ hy
        | succ m ih' =>
          rw [diff,diff,ih' _ (fun i => hA i.succ) _ (hs _ _ hy (hA 0)),
            ih' _ (fun i => hA i.succ) _ hy]
      exact aux _ hd' _ _ hdiff _ hx
    rw [eq,diff_sum,symSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply ih (hm.insert i (hd 0)) hd' (B i) _ _ hx
    · exact fun z hz j => stage_ok hs (hg z hz) (hd 0) _ _
    · intro a b ha hb j
      simp only [B,Function.comp_apply,stage,he a b ha hb]
      split
      · rw [add_right_comm]
      · rfl

theorem diff_diagonal {M : (Fin n → E) → ℝ} (hs : ∀ a b, S a → S b → S (a+b))
    (hm : Separate S M) {D : Fin n → E} (hd : ∀ i, S (D i)) {x : E} (hx : S x) :
    diff (fun z => M (fun _ => z)) D x = symSum M D :=
  diff_diagonal_aux hs hm hd (fun z _ => z) (fun _ h _ => h) (fun _ _ _ _ _ => rfl) hx

end BCHM.Session1.Polar
end
