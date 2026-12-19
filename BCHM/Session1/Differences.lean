module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Finite differences on an additive semigroup, with no assumption that
the function is defined at zero. -/
@[expose] public noncomputable section
namespace BCHM.Session1
namespace Polar
variable {E : Type*} [AddCommSemigroup E] {m n : ℕ}

def diff (f : E → ℝ) : {n : ℕ} → (Fin n → E) → E → ℝ
  | 0, _, x => f x
  | n+1, D, x =>
    diff f (fun i : Fin n => D i.succ) (x + D 0) - diff f (fun i : Fin n => D i.succ) x

lemma diff_cons (f : E → ℝ) (D : Fin n → E) (a x : E) :
    diff f (Fin.cons a D) x = diff f D (x+a) - diff f D x := by
  simp [diff]

lemma diff_pick (f : E → ℝ) (D : Fin (n+1) → E) (i : Fin (n+1)) (x : E) :
    diff f D x = diff f (D ∘ i.succAbove) (x+D i) - diff f (D ∘ i.succAbove) x := by
  induction n generalizing x with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simp only [diff,Fin.succAbove_zero,Function.comp_def]
    | succ i =>
      rw [diff,ih _ i,ih _ i]
      simp only [diff,Function.comp_def,Fin.succ_succAbove_zero,Fin.succ_succAbove_succ]
      rw [add_right_comm x]
      abel

lemma diff_perm (f : E → ℝ) (D : Fin n → E) (e : Equiv.Perm (Fin n)) (x : E) :
    diff f (D ∘ e) x = diff f D x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h (j : Fin n) : ∃ i, (e 0).succAbove i = e j.succ := by
      exact Fin.exists_succAbove_eq (e.injective.ne (Fin.succ_ne_zero j))
    choose g hg using h
    have hinj : Function.Injective g := by
      intro a b hab
      apply Fin.succ_injective
      apply e.injective
      rw [← hg,← hg,hab]
    let u := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
    have he : (fun i : Fin n => (D ∘ e) i.succ) = (D ∘ (e 0).succAbove) ∘ u :=
      funext fun i => congrArg D (hg i).symm
    rw [diff_pick f D (e 0),diff,he,ih,ih]
    rfl

lemma diff_split (f : E → ℝ) (D : Fin (n+1) → E) (i : Fin (n+1)) (a b x : E) :
    diff f (Function.update D i (a+b)) x =
      diff f (Function.update D i a) x + diff f (Function.update D i b) (x+a) := by
  have he (y : E) : Function.update D i y ∘ i.succAbove = D ∘ i.succAbove :=
    funext fun j => Function.update_of_ne (i.succAbove_ne j) _ _
  rw [diff_pick _ _ i,diff_pick f (Function.update D i a) i,
    diff_pick f (Function.update D i b) i,he,he,he]
  simp only [Function.update_self,add_assoc]
  abel

lemma diff_step (f : E → ℝ) (D : Fin n → E) (a x : E) :
    diff (fun y => f (y+a)-f y) D x = diff f D (x+a)-diff f D x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [diff,ih,ih,diff,diff,add_right_comm x]
    abel

lemma diff_sum {ι : Type*} (s : Finset ι) (g : ι → E → ℝ) (D : Fin n → E) (x : E) :
    diff (fun y => ∑ i ∈ s, g i y) D x = ∑ i ∈ s, diff (g i) D x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [diff,ih,ih,← Finset.sum_sub_distrib]
    rfl

lemma diff_mul (c : ℝ) (f : E → ℝ) (D : Fin n → E) (x : E) :
    diff (fun y => c * f y) D x = c * diff f D x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [diff,ih,ih,← mul_sub,diff]

lemma diff_congr {P : E → Prop} {f g : E → ℝ} (h : ∀ y, P y → f y = g y)
    (ha : ∀ x y, P x → P (x+y)) (D : Fin n → E) {x : E} (hx : P x) :
    diff f D x = diff g D x := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih => rw [diff,diff,ih _ (ha _ _ hx),ih _ hx]

lemma diff_comp {F : Type*} [AddCommSemigroup F] (f : F → ℝ) (g : E → F)
    (h : ∀ a b, g (a+b) = g a + g b) (D : Fin n → E) (x : E) :
    diff (f ∘ g) D x = diff f (g ∘ D) (g x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [diff,ih,ih,diff,h]; rfl

end Polar
end BCHM.Session1
end
