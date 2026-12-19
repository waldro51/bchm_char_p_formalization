module

public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! A bound for the diagonal of the polynomial of Euler characteristics. -/
@[expose] public noncomputable section
namespace BCHM.Session1.Kleiman
open MvPolynomial

theorem polynomial_bound {ι : Type*} (P : MvPolynomial ι ℚ) {n : ℕ}
    (h : P.totalDegree ≤ n) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m → eval (fun _ => (m : ℚ)) P ≤ (C : ℚ) * m^n := by
  classical
  obtain ⟨C,hC⟩ := exists_nat_gt (∑ e ∈ P.support, |P.coeff e|)
  refine ⟨C,fun m hm => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC.le (by positivity : 0 ≤ (m : ℚ)^n))
  rw [eval_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul (le_abs_self _)
    (pow_le_pow_right₀ (by exact_mod_cast hm : (1 : ℚ) ≤ m) ((le_totalDegree he).trans h))
    (by positivity) (abs_nonneg _)

end BCHM.Session1.Kleiman
end
