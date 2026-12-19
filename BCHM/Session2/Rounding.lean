module

public import BCHM.Session2.Coefficients
import BCHM.Session2.Approximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Approximation in divisible degrees with error controlled by a fixed
effective Cartier divisor. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {Y : Variety k}

/-- A positive margin at finitely many components gives a uniform margin. -/
theorem uniformMargin (B E : Divisor Y) (hb : 0 ≤ B)
    (hs : E.support ⊆ B.support) (he : ∀ P ∈ B.support, 0 < E P) :
    ∃ t : ℝ, 0 < t ∧ t • B ≤ E := by
  have hn : 0 ≤ E := by
    intro P
    by_cases h : P ∈ E.support
    · exact (he P (hs h)).le
    · simp [Finsupp.notMem_support_iff.mp h]
  have hsub : B.support ⊆ E.support :=
    fun P h => Finsupp.mem_support_iff.mpr (he P h).ne'
  obtain ⟨c, hc, h⟩ := supportBound E B hn hsub
  refine ⟨c⁻¹, inv_pos.mpr hc, fun P => ?_⟩
  have hp : B P ≤ c * E P := h P
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact (inv_mul_le_iff₀ hc).mpr hp

theorem roundCartier (B P : Divisor Y) (hb : Cartier B) (hz : 0 ≤ B)
    (hs : P.support ⊆ B.support) (hc : ∀ E : Prime Y, Cartier E.divisor)
    (d : ℕ) (hd : 0 < d) :
    ∃ (m : ℕ → ℕ) (J : ℕ → Divisor Y), StrictMono m ∧
      (∀ i, 0 < m i ∧ d ∣ m i ∧ Cartier (J i)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N,
        -(ε • B) ≤ J i - m i • P ∧ J i - m i • P ≤ ε • B := by
  let e := B.support.equivFin
  let x := fun j => (d : ℝ) * P (e.symm j).val
  obtain ⟨m, a, hm, ha, hp⟩ := approximationSequence x (fun n _ => 0 < n)
    (fun N ε he => by
      obtain ⟨n, b, hn, hb'⟩ := largeApproximation x N ε he
      exact ⟨n, b, hn, hb', Nat.zero_lt_of_lt hn⟩)
  let J (i : ℕ) := ∑ Q : B.support, a i (e Q) • Q.val.divisor
  have eq (i : ℕ) (Q : B.support) : J i Q.val = (a i (e Q) : ℝ) := by
    unfold J
    rw [Finset.sum_apply', Finset.sum_eq_single Q]
    · simp [Prime.divisor, zsmul_eq_mul]
    · intro R _ hr
      simp [Prime.divisor, show R.val ≠ Q.val from fun h => hr (Subtype.ext h)]
    · simp
  refine ⟨fun i => m i * d, J, fun _ _ h => Nat.mul_lt_mul_of_pos_right (hm h) hd,
    fun i => ⟨Nat.mul_pos (hp i) hd, dvd_mul_left _ _,
      cartierSum _ _ (fun Q => cartierInt (hc Q.val) _)⟩, fun ε he => ?_⟩
  obtain ⟨N, hN⟩ := ha ε he
  refine ⟨N, fun i hi => ?_⟩
  have hpoint (Q : Prime Y) : |(J i - (m i * d) • P) Q| ≤ (ε • B) Q := by
    by_cases hQ : Q ∈ B.support
    · let R : B.support := ⟨Q, hQ⟩
      have h₁ := hN i hi (e R)
      have h₂ : (1 : ℝ) ≤ B Q := by
        obtain ⟨n, hn⟩ := integralOfCartier hb Q
        have hpos : 0 < B Q := lt_of_le_of_ne (hz Q) (Finsupp.mem_support_iff.mp hQ).symm
        rw [hn] at hpos ⊢
        have hn' : (0 : ℤ) < n := by exact_mod_cast hpos
        exact_mod_cast (show (1 : ℤ) ≤ n from hn')
      simp only [x, Equiv.symm_apply_apply, R] at h₁
      rw [Finsupp.sub_apply, show J i Q = _ from eq i R,
        Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul,
        Nat.cast_mul, mul_assoc, abs_sub_comm]
      exact h₁.le.trans (le_mul_of_one_le_right he.le h₂)
    · have hP : P Q = 0 := Finsupp.notMem_support_iff.mp (mt (@hs Q) hQ)
      have hJ : J i Q = 0 := by
        unfold J
        rw [Finset.sum_apply']
        exact Finset.sum_eq_zero fun R _ => by
          have hne : R.val ≠ Q := fun hh => hQ (hh ▸ R.property)
          simp [Prime.divisor, hne]
      simp [hP, hJ, Finsupp.notMem_support_iff.mp hQ]
  exact ⟨fun Q => (abs_le.mp (hpoint Q)).1, fun Q => (abs_le.mp (hpoint Q)).2⟩

end BCHM.Comparison
end
end

