module

public import BCHM.Session1.RealExtension
public import BCHM.Session1.Polarization
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend one argument at a time and symmetrize the resulting real
multilinear form. Linearity is only used on the semigroup before extension. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Polar
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : E → Prop} {n : ℕ}

def LinearAt (M : (Fin n → E) → ℝ) (i : Fin n) : Prop :=
  ∀ (A : Fin n → E) (a b : E) (c : ℝ),
    M (Function.update A i (a+c • b)) =
      M (Function.update A i a) + c * M (Function.update A i b)

private lemma distribute (R : E →ₗ[ℝ] ({x // S x} →₀ ℝ)) (x : E)
    (f g h : E → ℝ) (c : ℝ) (he : ∀ y, S y → f y = g y + c * h y) :
    extendSlot R f x = extendSlot R g x + c * extendSlot R h x := by
  simp only [extendSlot,LinearMap.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he _ j.property]
  ring

private def expand (R : E →ₗ[ℝ] ({x // S x} →₀ ℝ)) (f : (Fin n → E) → ℝ)
    (i : Fin n) (A : Fin n → E) :=
  extendSlot R (fun y => f (Function.update A i y)) (A i)

private lemma expand_here (R : E →ₗ[ℝ] ({x // S x} →₀ ℝ)) (f : (Fin n → E) → ℝ)
    (i : Fin n) : LinearAt (expand R f i) i := by
  intro A a b c
  simp only [expand,Function.update_self,Function.update_idem,map_add,map_smul,smul_eq_mul]

private lemma expand_other (R : E →ₗ[ℝ] ({x // S x} →₀ ℝ)) (f : (Fin n → E) → ℝ)
    {i j : Fin n} (h : i ≠ j) (A : Fin n → E) (a b : E) (c : ℝ)
    (he : ∀ y, S y →
      f (Function.update (Function.update A i y) j (a+c • b)) =
        f (Function.update (Function.update A i y) j a) +
          c * f (Function.update (Function.update A i y) j b)) :
    expand R f i (Function.update A j (a+c • b)) =
      expand R f i (Function.update A j a) + c * expand R f i (Function.update A j b) := by
  simp only [expand, Function.update_of_ne h, Function.update_comm h.symm]
  exact distribute R _ _ _ _ c he

private def RemainsAdditive (S : E → Prop) (T : Finset (Fin n)) (f : (Fin n → E) → ℝ) : Prop :=
  ∀ (A : Fin n → E), (∀ i, i ∉ T → S (A i)) → ∀ i, i ∉ T → ∀ (a b : E), S a → S b →
    f (Function.update A i (a+b)) = f (Function.update A i a) + f (Function.update A i b)

private lemma expand_add (R : E →ₗ[ℝ] ({x // S x} →₀ ℝ)) {f : (Fin n → E) → ℝ}
    {T : Finset (Fin n)} (h : RemainsAdditive S T f) (i : Fin n) :
    RemainsAdditive S (insert i T) (expand R f i) := by
  intro A hA j hj a b ha hb
  have hne : i ≠ j := fun e => hj (by rw [← e]; simp)
  have hj' : j ∉ T := fun h' => hj (Finset.mem_insert_of_mem h')
  have he (y : E) (hy : S y) : ∀ l, l ∉ T → S (Function.update A i y l) := by
    intro l hl
    by_cases e : l = i
    · subst l; simpa
    rw [Function.update_of_ne e]
    exact hA _ (by simp [e,hl])
  simpa only [one_smul,one_mul] using expand_other R f hne A a b 1
    (fun y hy => by simpa only [one_smul,one_mul] using h _ (he y hy) j hj' a b ha hb)

variable {k : Type u} [Field k] {X : Variety k} {P : Divisor X → Prop}

private lemma extend_some (hP : ∀ a b, P a → P b → P (a+b)) (hc : ∀ a, P a → Cartier a)
    {M : (Fin n → Divisor X) → ℝ} (h : Separate P M) (T : Finset (Fin n)) :
    ∃ f : (Fin n → Divisor X) → ℝ,
      (∀ A, (∀ i, P (A i)) → f A = M A) ∧
      (∀ i ∈ T, LinearAt f i) ∧ RemainsAdditive P T f := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨M,fun _ _ => rfl,by simp,?_⟩
    exact fun A hA j _ => h A (fun i => hA i (by simp)) j
  | @insert i T hi ih =>
    obtain ⟨f,hf,hl,ha⟩ := ih
    obtain ⟨R,hR⟩ := representation P
    refine ⟨expand R f i,?_,?_,expand_add R ha i⟩
    · intro A hA
      have he := extendSlot_eq hP hc R hR (fun y => f (Function.update A i y))
        (ha A (fun j _ => hA j) i hi) _ (hA i)
      rw [Function.update_eq_self,hf A hA] at he
      exact he
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact expand_here _ _ _
      have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
      exact fun A a b c => expand_other R _ hne A a b c (fun y _ => hl _ hj _ a b c)

theorem extend_symmetric (hP : ∀ a b, P a → P b → P (a+b)) (hc : ∀ a, P a → Cartier a)
    {M : (Fin n → Divisor X) → ℝ} (h : Separate P M)
    (hs : ∀ A, ∀ e : Equiv.Perm (Fin n), M (A ∘ e) = M A) :
    ∃ f : (Fin n → Divisor X) → ℝ, (∀ A, (∀ i, P (A i)) → f A = M A) ∧
      (∀ i, LinearAt f i) ∧ (∀ A, ∀ e : Equiv.Perm (Fin n), f (A ∘ e) = f A) := by
  obtain ⟨f,hf,hl,_⟩ := extend_some hP hc h Finset.univ
  let g (A : Fin n → Divisor X) := ∑ e : Equiv.Perm (Fin n), f (A ∘ e)
  refine ⟨fun A => g A / n.factorial,?_,?_,?_⟩
  · intro A hA
    have he (e : Equiv.Perm (Fin n)) : f (A ∘ e) = M A :=
      (hf _ fun i => hA _).trans (hs A e)
    simp only [g,he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)
  · intro i A a b c
    have he : g (Function.update A i (a+c • b)) = g (Function.update A i a) +
        c * g (Function.update A i b) := by
      unfold g
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Function.update_comp_equiv]
      exact hl _ (Finset.mem_univ _) _ a b c
    dsimp only
    rw [he,add_div,mul_div_assoc]
  · intro A p
    exact congrArg (· / (n.factorial : ℝ))
      (Equiv.sum_comp (Equiv.mulLeft p) (fun e : Equiv.Perm (Fin n) => f (A ∘ e)))

end BCHM.Session1.Polar
end
