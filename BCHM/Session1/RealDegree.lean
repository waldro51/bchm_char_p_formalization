module

public import BCHM.Session1.FrameRelations
public import BCHM.Session1.PrincipalDegree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! Uniqueness of degree for arbitrary real Cartier presentations. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X : Variety k}

theorem coeff_integer {D : Divisor X} (hd : Cartier D) : IntegralDiv D := by
  intro Q
  obtain ⟨_, t, hv, _, he⟩ := hd Q.val
  exact ⟨ord Q t, he Q hv⟩

theorem total_integer {D : Divisor X} (hd : Cartier D) : ∃ z : ℤ, total X D = z := by
  choose z hz using coeff_integer hd
  exact ⟨∑ Q ∈ D.support, z Q, by simp [total_eq, Finsupp.sum, hz]⟩

/-- A rational coordinate functional can be scaled to be integer-valued on a
prescribed finite list. No finite-dimensionality of the ambient space is needed. -/
theorem clear_values {n : ℕ} (c : Fin n → ℝ) (l : ℝ →ₗ[ℚ] ℚ) :
    ∃ (m : ℕ) (z : Fin n → ℤ), m ≠ 0 ∧ ∀ i, (m : ℚ) * l (c i) = z i := by
  let m := ∏ i, (l (c i)).den
  have h (i : Fin n) : ∃ z : ℤ, (m : ℚ) * l (c i) = z := by
    have hd : (l (c i)).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨d, hd⟩ := hd
    refine ⟨(d : ℤ) * (l (c i)).num, ?_⟩
    rw [hd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm _ (d : ℚ), mul_assoc,
      Rat.den_mul_eq_num]
  choose z hz using h
  exact ⟨m, z, Finset.prod_ne_zero_iff.mpr (fun i _ => Rat.den_ne_zero _), hz⟩

theorem clear_eval {n : ℕ} {c : Fin n → ℝ} {l : ℝ →ₗ[ℚ] ℚ}
    {m : ℕ} {z : Fin n → ℤ} (hz : ∀ i, (m : ℚ) * l (c i) = z i)
    (d : Fin n → ℝ) (hd : ∀ i, ∃ a : ℤ, d i = a) :
    (((m : ℚ) * l (∑ i, c i * d i) : ℚ) : ℝ) = ∑ i, z i • d i := by
  rw [map_sum, Finset.mul_sum, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a, ha⟩ := hd i
  rw [ha, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul,
    mul_left_comm, hz, Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast, zsmul_eq_mul, mul_comm]

/-- Apply an arbitrary rational coordinate to all the coefficient equations
simultaneously. Each resulting integer relation has principal restriction. -/
theorem total_zero [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {G : Divisor C.T} (h : Restricts C.f 0 G) : total C.T G = 0 := by
  obtain ⟨n, c, A, B, hres, ha, rfl⟩ := h
  by_contra hne
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ hne
  obtain ⟨m, z, hm, hz⟩ := clear_values c l
  have he : ∑ i, z i • A i = 0 := by
    ext P
    have h0 : ∑ i, c i * A i P = 0 := by
      simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.zero_apply] using congrArg (fun D : Divisor X => D P) ha.symm
    have ht := clear_eval hz (fun i => A i P) (fun i => coeff_integer (hres i).1 P)
    rw [h0, map_zero, mul_zero, Rat.cast_zero] at ht
    simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.zero_apply] using ht.symm
  have hr := restrict_sum Finset.univ (fun i => z i • A i) (fun i => z i • B i)
    (fun i => restrict_int (hres i) (z i))
  rw [he] at hr
  obtain ⟨t, ht⟩ := restrict_principal hx hr
  have hdeg := degree_principal C ht
  simp only [map_sum, map_zsmul] at hdeg
  simp only [map_sum, map_smul, smul_eq_mul] at hl
  have ht' := clear_eval hz (fun i => total C.T (B i))
    (fun i => total_integer (hres i).2.1)
  rw [map_sum, hl, mul_one, hdeg] at ht'
  exact hm (by exact_mod_cast ht')

theorem total_unique [IsAlgClosed k] (hx : IsNormal X.S) (C : Curve X)
    {D : Divisor X} {G H : Divisor C.T} (hg : Restricts C.f D G) (hh : Restricts C.f D H) :
    total C.T G = total C.T H := by
  have h := restrictLinear hg hh (-1)
  rw [neg_one_smul, add_neg_cancel, neg_one_smul, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp ((map_sub (total C.T) G H).symm.trans (total_zero hx C h))

end BCHM.Session1
end
end
