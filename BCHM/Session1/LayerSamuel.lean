module

public import BCHM.Session1.LayerAffine
import StacksFrontier.RingTheory.HilbertSamuel.DimensionTheorem
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Positivity of the leading term of the local colength. -/
@[expose] public noncomputable section
open Module Filter IsLocalRing
open scoped Classical Topology
universe u
namespace BCHM.Session1.Loss

private lemma leading_choose (i : ℕ) :
    Tendsto (fun n : ℕ => (n.choose i : ℝ) / (n:ℝ)^i)
      atTop (𝓝 ((i.factorial:ℝ)⁻¹)) := by
  have h (j : ℕ) : Tendsto (fun n : ℕ => ((n-j : ℕ):ℝ) / n) atTop (𝓝 1) := by
    have hl : Tendsto (fun n : ℕ => (n:ℝ) / (n:ℝ)^1) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [pow_one,div_self (by positivity)]
    simpa only [pow_one] using growth_translate hl j
  have hl := (tendsto_finsetProd (Finset.range i) (fun j _ => h j)).div_const (i.factorial:ℝ)
  rw [Finset.prod_const_one,one_div] at hl
  refine hl.congr' ?_
  filter_upwards with n
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    div_right_comm,mul_div_cancel_left₀ _ (by positivity)]

theorem colength_growth (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ u : ℝ, 0 < u ∧ Tendsto (fun n : ℕ => (colength R n : ℝ) / (n:ℝ)^d) atTop (𝓝 u) := by
  obtain ⟨a,ha,h⟩ := ((IsLocalRing.ringKrullDim_eq_tfae (R := R) d).out 1 2).mp hd
  have h₀ (i : ℕ) (hi : i ∈ Finset.range d) :=
    (Multi.lower_degree (leading_choose i) (Finset.mem_range.mp hi)).mul_const (a i : ℝ)
  have hl := (tendsto_finsetSum _ h₀).add ((leading_choose d).mul_const (a d:ℝ))
  simp only [zero_mul,Finset.sum_const_zero,zero_add] at hl
  let v := ((d.factorial:ℝ)⁻¹ * a d)
  have hs : Tendsto (fun n : ℕ => (colength R (n+1) : ℝ) / (n:ℝ)^d) atTop (𝓝 v) := by
    refine hl.congr' ?_
    filter_upwards [h] with n hn
    obtain ⟨p,hp,he⟩ := hn
    have hh : (p : ℝ) = ∑ i ∈ Finset.range (d+1), (n.choose i : ℝ) * a i := by
      exact_mod_cast he
    unfold colength
    rw [hp,ENat.toNat_natCast,hh,Finset.sum_range_succ,add_div,Finset.sum_div]
    simp only [div_mul_eq_mul_div]
  have hv : 0 ≤ v := ge_of_tendsto hs (Eventually.of_forall fun _ => by positivity)
  refine ⟨v,hv.lt_of_ne (Ne.symm (mul_ne_zero (by positivity) (by exact_mod_cast ha))),?_⟩
  refine (growth_translate hs 1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Nat.sub_add_cancel hn]

end BCHM.Session1.Loss
end
