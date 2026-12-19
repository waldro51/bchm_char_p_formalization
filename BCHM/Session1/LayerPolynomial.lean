module

public import BCHM.Session1.MultiProduct
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The Hilbert function of two systems is polynomial in the first
degree, with a threshold independent of the second degree. -/
@[expose] public noncomputable section
open Module Polynomial Filter
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss
open Multi
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private def row (a b : ℕ) : Polynomial ℝ :=
  match a with
  | 0 => 0
  | j+1 => C ((j.factorial : ℝ)⁻¹) *
      ∏ i ∈ Finset.range j, (Polynomial.X - C (b:ℝ) + C (j:ℝ) - C (i:ℝ))

private lemma eval_row (a b m : ℕ) (h : b < m) :
    (row a b).eval (m:ℝ) = (Nat.choose (a+(m-b)-1) (m-b) : ℝ) := by
  cases a with
  | zero =>
    rw [row,eval_zero,zero_add,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  | succ j =>
    rw [row,eval_mul,eval_C,eval_prod,show j+1+(m-b)-1 = m-b+j by omega,Nat.choose_symm_add]
    have h' : (j.factorial : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ h'
    rw [← mul_assoc,mul_inv_cancel₀ h',one_mul,← Nat.cast_mul,← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [eval_sub,eval_add,eval_sub,eval_X,eval_C,eval_C,eval_C,
      Nat.cast_sub (by omega : i ≤ m-b+j),Nat.cast_add,Nat.cast_sub h.le]

private lemma padded {A : Submodule k F} (h : A.FG) :
    ∃ n : ℕ, ∀ s ≥ n, ∃ x : Fin s → F, Submodule.span k (Set.range x) = A := by
  obtain ⟨n,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  refine ⟨n,fun s hs => ?_⟩
  let x (j : Fin s) := if h : j.val < n then y ⟨j.val,h⟩ else 0
  refine ⟨x,?_⟩
  rw [← hy]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    unfold x
    split
    · exact Submodule.subset_span (Set.mem_range_self _)
    exact zero_mem _
  refine Submodule.span_mono ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,i.isLt.trans_le hs⟩,dite_eq_left i.isLt⟩

theorem two_systems {A B : Submodule k F} (ha : A.FG) (hb : B.FG) :
    ∃ L : ℕ, ∀ m ≥ L, ∃ P : Polynomial ℝ, ∀ j ≥ L,
      P.eval (j:ℝ) = (finrank k (A^j*B^m : Submodule k F) : ℝ) := by
  obtain ⟨a,h⟩ := padded ha
  obtain ⟨b,g⟩ := padded hb
  let s := a+b
  obtain ⟨u,hu⟩ := h s (Nat.le_add_right ..)
  obtain ⟨v,hv⟩ := g s (Nat.le_add_left ..)
  let x : Fin 2 → Fin s → F := Fin.cons u (fun _ => v)
  obtain ⟨N,ht⟩ := bounded_test k x
  let P (a : Valid k x N) (i : Fin 2) := row (Fintype.card (Full a.val i)) (weight (base a.val) i)
  refine ⟨s*N+1,fun m hm => ⟨∑ a, P a 0 * C ((P a 1).eval (m:ℝ)),fun j hj => ?_⟩⟩
  let e : Fin 2 → ℕ := Fin.cons j (fun _ => m)
  have he : ∀ i, s*N ≤ e i := by simp [e,Fin.forall_fin_succ]; omega
  have hr := rank_formula (x := x) (k := k) (N := N) ht he
  rw [product_description,← Submodule.prod_span,Fin.prod_univ_two,
    ← Submodule.span_pow,← Submodule.span_pow] at hr
  change finrank k (Submodule.span k (Set.range u)^j *
    Submodule.span k (Set.range v)^m : Submodule k F) = _ at hr
  rw [hu,hv] at hr
  rw [hr,eval_finsetSum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h₀ := weight_base_le t.val 0
  have h₁ := weight_base_le t.val 1
  rw [Fin.prod_univ_two,eval_mul,eval_C,Nat.cast_mul]
  unfold P
  rw [eval_row _ _ j (by omega),eval_row _ _ m (by omega)]
  rfl

end BCHM.Session1.Loss
end
