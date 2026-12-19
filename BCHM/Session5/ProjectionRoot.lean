module

public import BCHM.Divisors
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! A rational root of an equation with coefficient sections is a ratio
of two sections of the same divisor, including at the base points. -/
@[expose] public noncomputable section
open AlgebraicGeometry Polynomial
open scoped Classical
universe u
namespace BCHM.NR.Projection
variable {k : Type u} [Field k] {T : Variety k}

private theorem lowTerm (ht : IsNormal T.S) (P : Prime T) (u : ℕ → T.F)
    (n : ℕ) (hn : ∑ i ∈ Finset.range n, u i ≠ 0) :
    ∃ i < n, u i ≠ 0 ∧ ord P (u i) ≤ ord P (∑ j ∈ Finset.range n, u j) := by
  have := primeStalkDVR ht P
  induction n with
  | zero => simp at hn
  | succ n ih =>
    rw [Finset.sum_range_succ] at hn ⊢
    by_cases h : ∑ j ∈ Finset.range n, u j = 0
    · rw [h,zero_add] at hn ⊢
      exact ⟨n,Nat.lt_succ_self _,hn,le_rfl⟩
    obtain ⟨i,hi,hi',hle⟩ := ih h
    by_cases h' : u n = 0
    · rw [h',add_zero]
      exact ⟨i,by omega,hi',hle⟩
    rcases inf_le_iff.mp (Scheme.ord_add (x := P.val) hn) with hl|hl
    · exact ⟨i,by omega,hi',hle.trans hl⟩
    exact ⟨n,by omega,h',hl⟩

theorem sectionRoot (ht : IsNormal T.S) {D : Divisor T} {r : T.F} (p : T.F[X])
    (hp : p ≠ 0) (hr : p.eval r = 0) (hc : ∀ i, IsSection D ⊤ 1 (p.coeff i)) :
    ∃ z : T.F, z ≠ 0 ∧ IsSection D ⊤ 1 z ∧ IsSection D ⊤ 1 (z*r) := by
  let n := p.natDegree
  have hl : p.coeff n ≠ 0 := leadingCoeff_ne_zero.mpr hp
  refine ⟨_,hl,hc n,?_⟩
  by_cases hz : r = 0
  · exact Or.inl (by rw [hz,mul_zero])
  have hs : ∑ i ∈ Finset.range n, p.coeff i * r^i = -(p.coeff n * r^n) := by
    rw [eval_eq_sum_range,Finset.sum_range_succ] at hr
    exact eq_neg_of_add_eq_zero_left hr
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hl hz)).mpr
  intro P _
  obtain ⟨i,hi,hi',he⟩ := lowTerm ht P (fun i => p.coeff i * r^i) n
    (by rw [hs]; exact neg_ne_zero.mpr (mul_ne_zero hl (pow_ne_zero _ hz)))
  have hc' : p.coeff i ≠ 0 := left_ne_zero_of_mul hi'
  rw [hs] at he
  unfold ord at he ⊢
  rw [Scheme.ord_neg,Scheme.ord_mul hc' (pow_ne_zero _ hz),
    Scheme.ord_mul hl (pow_ne_zero _ hz),Scheme.ord_pow,Scheme.ord_pow] at he
  rw [Scheme.ord_mul hl hz,Int.cast_add,Nat.cast_one,one_mul]
  have h₀ : 0 ≤ (T.S.ord (p.coeff n) P.val : ℝ) + D P := by
    simpa [ord] using (unroundedSectionTest _ _ _ _ hl).mp (hc n) P trivial
  by_cases h : 0 ≤ T.S.ord r P.val
  · linarith [show 0 ≤ (T.S.ord r P.val : ℝ) by exact_mod_cast h]
  have h' : 0 ≤ (T.S.ord (p.coeff i) P.val : ℝ) + D P := by
    simpa [ord] using (unroundedSectionTest _ _ _ _ hc').mp (hc i) P trivial
  have hle := mul_le_mul_of_nonpos_right (show (i : ℤ) + 1 ≤ n by omega) (le_of_not_ge h)
  have h'' : T.S.ord (p.coeff i) P.val ≤ T.S.ord (p.coeff n) P.val + T.S.ord r P.val := by
    linarith only [he,hle]
  have hh := Int.cast_le (R := ℝ) |>.mpr h''
  rw [Int.cast_add] at hh
  linarith

end BCHM.NR.Projection
end
