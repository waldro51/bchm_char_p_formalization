module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Real and rational weights in finite systems of linear inequalities. -/
@[expose] public section
noncomputable section
open scoped Classical

universe u
namespace BCHM.Bounded

variable {ι : Type u} [Fintype ι] {n : ℕ}

/-- A violated inequality still fails after a small decrease of every
background coefficient. Using all larger approximants permits maxima over
initial intervals in a sequence. -/
theorem lowerApproximation (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (q : ℝ) (hq : q < ∑ i, w i * v i) :
    ∃ b : Fin n → ℚ, (∀ i, 0 < b i ∧ (b i : ℝ) ≤ w i) ∧
      ∀ a : Fin n → ℚ, b ≤ a → q < ∑ i, (a i : ℝ) * v i := by
  let S := ∑ i, v i
  let y := ∑ i, w i * v i
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => hv i
  have hden : 0 < S+1 := by positivity
  let ε := (y-q)/(S+1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hq) hden
  have hex (i) := exists_rat_btwn (show max 0 (w i - ε) < w i from
    max_lt (hw i) (sub_lt_self _ hε))
  choose b hb hb' using hex
  refine ⟨b, fun i => ⟨Rat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) (hb i)), (hb' i).le⟩,
    fun a ha => ?_⟩
  have hmul : ε * (S+1) = y - q := div_mul_cancel₀ _ hden.ne'
  calc
    q < y - ε*S := by linarith
    _ = ∑ i, (w i - ε)*v i := by simp [S, y, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (le_trans ((max_lt_iff.mp (hb i)).2.le) (Rat.cast_le.mpr (ha i))) (hv i)

/-- Compute the largest feasible first weight by minimizing the rational
quotient among the rows detecting it. -/
theorem rationalEndpoint (d : ι → ℚ) (v : ι → Fin (n+1) → ℚ)
    (hv : ∀ i j, 0 ≤ v i j) (a : Fin n → ℚ)
    (s : ℝ) (hs : 0 ≤ s)
    (he : ∀ i, s * (v i 0 : ℝ) + ∑ j, (a j : ℝ) * v i j.succ ≤ d i)
    (u : ℝ) (hu : ∃ i, (d i : ℝ) < u * (v i 0 : ℝ) + ∑ j, (a j : ℝ) * v i j.succ) :
    ∃ t : ℚ, s ≤ t ∧ (t : ℝ) < u ∧
      IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ i,
        x * (v i 0 : ℝ) + ∑ j, (a j : ℝ) * v i j.succ ≤ d i} (t : ℝ) := by
  let J := Finset.univ.filter fun i => 0 < v i 0
  let r := fun i => (d i - ∑ j, a j * v i j.succ) / v i 0
  obtain ⟨k, hk⟩ := hu
  have hk' : k ∈ J := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra! h
    have hz := le_antisymm h (hv k 0)
    have he' := he k
    rw [hz] at he' hk
    simp only [Rat.cast_zero, mul_zero, zero_add] at he' hk
    exact hk.not_ge he'
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image J r ⟨k, hk'⟩
  have iff_le (j) (hj : j ∈ J) (x : ℝ) :
      x * (v j 0 : ℝ) + ∑ b, (a b : ℝ) * v j b.succ ≤ d j ↔ x ≤ r j := by
    have hjp : (0 : ℝ) < v j 0 := Rat.cast_pos.mpr (Finset.mem_filter.mp hj).2
    simp only [r, Rat.cast_div, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, le_div_iff₀ hjp,
      le_sub_iff_add_le]
  have hst := (iff_le i hi _).mp (he i)
  refine ⟨r i, hst, ?_, ⟨hs.trans hst, fun j => ?_⟩,
    fun x hx => (iff_le i hi _).mp (hx.2 i)⟩
  · exact lt_of_le_of_lt (Rat.cast_le.mpr (hmin _ hk'))
      (lt_of_not_ge fun h => hk.not_ge ((iff_le k hk' u).mpr h))
  · rcases (hv j 0).eq_or_lt with hj | hj
    · simpa only [← hj, Rat.cast_zero, mul_zero] using he j
    · have hj' : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      exact (iff_le j hj' _).mpr (Rat.cast_le.mpr (hmin j hj'))

end BCHM.Bounded
end
end
