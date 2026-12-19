module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Determination up to scale of an additive degree on a curve.
This lets us use the Picard degree without fixing its normalization. -/

@[expose] public noncomputable section
namespace BCHM.Session1.Kleiman

theorem proportional {G : Type*} [AddCommGroup G] (u : G →+ ℤ) (v : G →+ ℝ)
    (h : ∀ g, 0 < u g → 0 < v g) (t : G) (ht : 0 < u t) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, v g = c * u g := by
  have hn (g : G) (hg : u g = 0) : 0 ≤ v g := by
    by_contra! hh
    obtain ⟨m,hm⟩ := exists_nat_gt (v t / -v g)
    have hgt := (div_lt_iff₀ (neg_pos.mpr hh)).mp hm
    have he := h (t + m • g) (by simp [hg,ht])
    rw [map_add,map_nsmul,nsmul_eq_mul] at he
    linarith
  have hp : 0 < (u t : ℝ) := Int.cast_pos.mpr ht
  refine ⟨v t / u t,div_pos (h t ht) hp,fun g => ?_⟩
  let w := u t • g - u g • t
  have hw : u w = 0 := by simp [w,mul_comm]
  have he : v w = 0 := by
    have h' := hn (-w) (by simp [hw])
    rw [map_neg,neg_nonneg] at h'
    exact le_antisymm h' (hn w hw)
  unfold w at he
  rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,sub_eq_zero] at he
  rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm,he,mul_comm]

end BCHM.Session1.Kleiman
end
