module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Removing an ample twist. For a curve bound D ≥ H/d, an ample
aD + bH can lose c copies of H after taking the r-th power whenever
ndc < ra. Taking r = nd + 1 makes a discrete induction possible. -/

@[expose] public noncomputable section
open Filter Topology
namespace BCHM.Session1.Kleiman

theorem untwist (S : ℕ → ℕ → Prop) (n d : ℕ)
    (start : ∃ b, S 1 b)
    (advance : ∀ a b, 0 < a → 0 < b → S a b →
      ∀ r c, 0 < r → c ≤ r*b → n*d*c < r*a → S (r*a) (r*b-c)) :
    ∃ a, 0 < a ∧ S a 0 := by
  let r := n*d+1
  have hr : 0 < r := Nat.succ_pos _
  suffices ∀ i a b : ℕ, 0 < a → S a b → r*b ≤ i*a → ∃ a, 0 < a ∧ S a 0 by
    obtain ⟨b,hb⟩ := start
    exact this (r*b) 1 b Nat.one_pos hb (by simp)
  intro i
  induction i with
  | zero =>
    intro a b ha hab h
    have hb : b = 0 := by
      by_contra hn
      have hp := Nat.mul_pos hr (Nat.pos_of_ne_zero hn)
      rw [zero_mul] at h
      exact hp.not_ge h
    exact ⟨a,ha,hb ▸ hab⟩
  | succ i ih =>
    intro a b ha hab h
    by_cases hb : b = 0
    · exact ⟨a,ha,hb ▸ hab⟩
    let c := min a (r*b)
    have hc : n*d*c < r*a :=
      (Nat.mul_le_mul_left (n*d) (min_le_left a (r*b))).trans_lt
        (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) ha)
    refine ih (r*a) (r*b-c) (Nat.mul_pos hr ha)
      (advance a b ha (Nat.pos_of_ne_zero hb) hab r c hr (min_le_right _ _) hc) ?_
    have he : r*b-c ≤ i*a := by
      by_cases he : a ≤ r*b
      · rw [show c = a from min_eq_left he,Nat.sub_le_iff_le_add]
        rwa [Nat.succ_mul i a] at h
      · rw [show c = r*b from min_eq_right (le_of_not_ge he),Nat.sub_self]
        exact Nat.zero_le _
    exact (Nat.mul_le_mul_left r he).trans_eq (mul_left_comm _ _ _)

/-- A strict bound on the leading coefficients leaves a nonzero
section after successive restrictions along a fixed Cartier divisor. -/
theorem surviving_sections (n d a r c : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hr : 0 < r) (hc : n*d*c < r*a) (v w : ℝ) (hv : 0 < v) (hw : 0 ≤ w)
    (hvw : (a : ℝ)*w ≤ (d : ℝ)*n*v)
    (s t : ℕ → ℕ)
    (hs : Tendsto (fun m : ℕ => (s m : ℝ)/(m : ℝ)^n) atTop (𝓝 ((r : ℝ)^n*v)))
    (ht : Tendsto (fun m : ℕ => (t m : ℝ)/(m : ℝ)^(n-1)) atTop (𝓝 ((r : ℝ)^(n-1)*w))) :
    ∀ᶠ m : ℕ in atTop, c*m*t m < s m := by
  have hc' : (n : ℝ)*d*c < (r : ℝ)*a := by exact_mod_cast hc
  have e : (c : ℝ)*w < (r : ℝ)*v := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n : ℝ)*d by positivity)
    rcases hw.eq_or_lt with hz|hp
    · rw [← hz,mul_zero,mul_zero]
      positivity
    calc
      _ = ((n : ℝ)*d*c)*w := by ring
      _ < ((r : ℝ)*a)*w := mul_lt_mul_of_pos_right hc' hp
      _ = r*((a : ℝ)*w) := by ring
      _ ≤ r*((d : ℝ)*n*v) := mul_le_mul_of_nonneg_left hvw (by positivity)
      _ = _ := by ring
  have hlt : (c : ℝ)*((r : ℝ)^(n-1)*w) < (r : ℝ)^n*v := by
    have hpow : (r : ℝ)^n = (r : ℝ)^(n-1)*r := by
      conv_lhs => rw [← Nat.sub_add_cancel hn,pow_succ]
    rw [hpow,mul_assoc,mul_left_comm]
    exact mul_lt_mul_of_pos_left e (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_nhds.mul ht).eventually_lt hs hlt] with m hm h
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have he : (c : ℝ)*((t m : ℝ)/(m : ℝ)^(n-1)) = ((c : ℝ)*m*t m)/(m : ℝ)^n := by
    have hpow : (m : ℝ)^n = (m : ℝ)^(n-1)*m := by
      conv_lhs => rw [← Nat.sub_add_cancel hn,pow_succ]
    rw [hpow]
    field_simp
  rw [he] at h
  exact_mod_cast (div_lt_div_iff_of_pos_right (show 0 < (m : ℝ)^n by positivity)).mp h

end BCHM.Session1.Kleiman
end
