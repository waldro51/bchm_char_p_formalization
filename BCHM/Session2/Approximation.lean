module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous approximations in arbitrarily high degrees, with a sign
condition on one prescribed integral linear combination. -/

@[expose] public section
noncomputable section
namespace BCHM.Comparison

variable {r : ℕ}

/-- Apply simultaneous Dirichlet approximation to a multiple of the vector.
This forces the resulting degree above any given threshold. -/
theorem largeApproximation (x : Fin r → ℝ) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (m : ℕ) (a : Fin r → ℤ), N < m ∧ ∀ i, |m * x i - a i| < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨a, m, hm, _, H⟩ :=
    Real.exists_pi_nat_abs_mul_sub_lt (fun i => ((N+1 : ℕ) : ℝ) * x i) (Nat.succ_pos n)
  refine ⟨m*(N+1), a, Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ hm), fun i => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  apply (H i).trans
  simpa using hn

/-- If the first error is positive, subtract this approximation from a
second one which is both much later and much closer to the given vector. -/
theorem negativeApproximation (x : Fin r → ℝ) (w : Fin r → ℤ)
    (hirr : ¬∃ q : ℚ, ∑ i, (w i : ℝ) * x i = (q : ℝ)) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (m : ℕ) (a : Fin r → ℤ), N < m ∧ (∀ i, |m * x i - a i| < ε) ∧
      ∑ i, (w i : ℝ) * (m * x i - a i) < 0 := by
  obtain ⟨m, a, hm, ha⟩ := largeApproximation x N (ε/2) (by positivity)
  let e := ∑ i, (w i : ℝ) * (m * x i - a i)
  have hne : e ≠ 0 := by
    intro hz
    apply hirr
    refine ⟨(∑ i, (w i : ℚ) * a i) / m, ?_⟩
    push_cast
    rw [eq_div_iff (by exact_mod_cast (Nat.zero_lt_of_lt hm).ne' : (m : ℝ) ≠ 0)]
    unfold e at hz
    simp only [mul_sub, Finset.sum_sub_distrib] at hz
    rw [Finset.sum_mul, ← sub_eq_zero.mp hz]
    exact Finset.sum_congr rfl fun i _ => by ring
  rcases hne.lt_or_gt with hn | hp
  · exact ⟨m, a, hm, fun i => (ha i).trans (by linarith), hn⟩
  let c := ∑ i, |(w i : ℝ)|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ := min (ε/2) (e / (c+1))
  have hd : 0 < δ := lt_min (by positivity) (div_pos hp (by positivity))
  obtain ⟨l, b, hl, hb⟩ := largeApproximation x (N+m) δ hd
  have hdiff (i : Fin r) :
      ((l-m : ℕ) : ℝ) * x i - ((b i - a i : ℤ) : ℝ) =
        (l * x i - b i) - (m * x i - a i) := by
    rw [Nat.cast_sub (by omega : m ≤ l), Int.cast_sub]
    ring
  refine ⟨l-m, fun i => b i - a i, by omega, fun i => ?_, ?_⟩
  · rw [hdiff]
    exact (abs_sub _ _).trans_lt (by linarith [(hb i).trans_le (min_le_left _ _), ha i])
  · simp_rw [hdiff, mul_sub (↑(w _) : ℝ) (_ - _) (_ - _)]
    rw [Finset.sum_sub_distrib, sub_neg]
    change _ < e
    calc
      _ ≤ ∑ i, |(w i : ℝ)| * δ := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact (hb i).le)
      _ = c * δ := (Finset.sum_mul ..).symm
      _ < e := by
        have h := (le_div_iff₀ (by positivity : 0 < c+1)).mp
          (show δ ≤ e / (c+1) from min_le_right _ _)
        linarith

/-- Select strictly increasing degrees and a uniformly vanishing error,
allowing any additional condition on the approximations. -/
theorem approximationSequence (x : Fin r → ℝ) (P : ℕ → (Fin r → ℤ) → Prop)
    (h : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (a : Fin r → ℤ),
      N < m ∧ (∀ i, |m * x i - a i| < ε) ∧ P m a) :
    ∃ (m : ℕ → ℕ) (a : ℕ → Fin r → ℤ), StrictMono m ∧
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j, |m i * x j - a i j| < ε) ∧
      ∀ i, P (m i) (a i) := by
  choose p b hp hb hP using fun N : ℕ => h N (1 / ((N : ℝ)+1)) (by positivity)
  let s : ℕ → ℕ := Nat.rec 0 (fun _ t => p t)
  have hs : StrictMono s := strictMono_nat_of_lt_succ fun i => hp (s i)
  exact ⟨fun i => s (i+1), fun i => b (s i), fun _ _ hij => hs (Nat.succ_lt_succ hij),
    fun ε hε => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun i hi j => (hb (s i) j).trans_le ?_⟩
      have hsi : (N : ℝ) ≤ s i := by exact_mod_cast hi.trans (hs.id_le i)
      exact (one_div_le_one_div_of_le (by positivity) (add_le_add_left hsi 1)).trans hN.le,
    fun i => hP (s i)⟩

end BCHM.Comparison
end
end
