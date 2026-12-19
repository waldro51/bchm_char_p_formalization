module

public import BCHM.Session1.MultiCount
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The leading term along positive rays of multidegrees. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Topology
namespace BCHM.Session1.Multi
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {r s N n : ℕ}

lemma lower_degree {f : ℕ → ℝ} {a : ℝ} {b d : ℕ}
    (h : Tendsto (fun m : ℕ => f m / (m : ℝ)^b) atTop (𝓝 a)) (hd : b < d) :
    Tendsto (fun m : ℕ => f m / (m : ℝ)^d) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh := h.mul (hinv.pow (d-b))
  rw [zero_pow (by omega : d-b ≠ 0),mul_zero] at hh
  simpa only [div_eq_mul_inv,inv_pow,mul_assoc,← mul_inv,← pow_add,Nat.add_sub_of_le hd.le] using hh

def ways (a b p m : ℕ) := Nat.choose (a + (m*p-b) - 1) (m*p-b)

private lemma row_limit {p : ℕ} (hp : 0 < p) (b j : ℕ) :
    Tendsto (fun m : ℕ => (ways (j+1) b p m : ℝ) / (m : ℝ)^j)
      atTop (𝓝 ((p : ℝ)^j / j.factorial)) := by
  have hl (a : ℕ) (ha : a ∈ Finset.range j) :
      Tendsto (fun m : ℕ => ((m*p-b+j-a : ℕ) : ℝ) / m) atTop (𝓝 (p : ℝ)) := by
    have h := (tendsto_const_nhds (x := (p : ℝ))).add
      ((tendsto_const_nhds (x := (j : ℝ)-a-b)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop b,eventually_gt_atTop 0] with m hm hm'
    have he : b ≤ m*p := hm.trans (Nat.le_mul_of_pos_right _ hp)
    rw [Nat.cast_sub (by have := Finset.mem_range.mp ha; omega : a ≤ m*p-b+j),
      Nat.cast_add,Nat.cast_sub he,Nat.cast_mul]
    field_simp
    ring
  have h := (tendsto_finsetProd _ hl).div_const (j.factorial : ℝ)
  rw [Finset.prod_const,Finset.card_range] at h
  refine h.congr' ?_
  filter_upwards with m
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,
    ← Nat.choose_symm_add,ways,show j+1+(m*p-b)-1 = m*p-b+j by omega]
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [div_right_comm,mul_div_cancel_left₀ _ this]

def slots (a : Pattern r s N) (i : Fin r) := Fintype.card (Full a i)
def powers (a : Pattern r s N) (i : Fin r) := slots a i - 1
def count (a : Pattern r s N) (p : Fin r → ℕ) (m : ℕ) :=
  ∏ i, ways (slots a i) (weight (base a) i) (p i) m
def total (a : Pattern r s N) := ∑ i, powers a i
def factor (a : Pattern r s N) : ℝ :=
  if ∀ i, 0 < slots a i then (∏ i, ((powers a i).factorial : ℝ))⁻¹ else 0
def mon (d p : Fin r → ℕ) : ℝ := ∏ i, (p i : ℝ) ^ d i
def coeff (n : ℕ) (a : Pattern r s N) : ℝ :=
  if total a = n then factor a else 0

lemma coeff_nonneg (a : Pattern r s N) : 0 ≤ coeff n a := by
  unfold coeff factor
  split_ifs <;> positivity

private lemma empty_row (a : Pattern r s N) {p : Fin r → ℕ} (hp : ∀ i, 0 < p i)
    (h : ¬∀ i, 0 < slots a i) :
    ∀ᶠ m : ℕ in atTop, count a p m = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  filter_upwards [eventually_gt_atTop (weight (base a) i)] with m hm
  have he := hm.trans_le (Nat.le_mul_of_pos_right _ (hp i))
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  unfold ways
  apply Nat.choose_eq_zero_of_lt
  omega

lemma count_limit (a : Pattern r s N) {p : Fin r → ℕ} (hp : ∀ i, 0 < p i) :
    Tendsto (fun m : ℕ => (count a p m : ℝ) / (m : ℝ)^(total a)) atTop
      (𝓝 (factor a * mon (powers a) p)) := by
  unfold factor
  split
  next h =>
    have hs (i : Fin r) : powers a i + 1 = slots a i := Nat.sub_add_cancel (h i)
    have hl := tendsto_finsetProd Finset.univ (fun i _ =>
      row_limit (hp i) (weight (base a) i) (powers a i))
    simp only [hs,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum] at hl
    simpa only [count,Nat.cast_prod,mon,total,div_eq_inv_mul] using hl
  next h =>
    rw [zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [empty_row a hp h] with m hm
    simp [hm]

private lemma lower_count (a : Pattern r s N) {p : Fin r → ℕ} (hp : ∀ i, 0 < p i)
    {f : ℕ → ℕ} {L : ℝ} (hb : ∀ᶠ m : ℕ in atTop, count a p m ≤ f m)
    (hl : Tendsto (fun m : ℕ => (f m : ℝ) / (m : ℝ)^n) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ => (count a p m : ℝ) / (m : ℝ)^n) atTop
      (𝓝 (coeff n a * mon (powers a) p)) := by
  have hc := count_limit a hp
  unfold coeff
  split
  next h => rwa [← h]
  next h =>
    rw [zero_mul]
    rcases lt_or_gt_of_ne h with hlt|hlt
    · exact lower_degree hc hlt
    have hle : factor a * mon (powers a) p ≤ 0 := by
      refine le_of_tendsto_of_tendsto hc (lower_degree hl hlt) ?_
      filter_upwards [hb] with m hm
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
    have hh : ¬∀ i, 0 < slots a i := by
      intro h'
      rw [factor,ite_eq_left h',mon] at hle
      apply (lt_irrefl (0 : ℝ))
      refine lt_of_lt_of_le (mul_pos (inv_pos.mpr ?_) ?_) hle
      · exact Finset.prod_pos fun _ _ => by positivity
      · exact Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hp i)) _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [empty_row a hp hh] with m hm
    simp [hm]

def rank (k : Type*) [Field k] [Algebra k F] (x : Fin r → Fin s → F) (p : Fin r → ℕ) (m : ℕ) :=
  Module.finrank k (Submodule.span k (value x '' {e | weight e = fun i => m*p i}))

private lemma eventual_count {x : Fin r → Fin s → F}
    (test : ∀ e, bad k x e ↔ bad k x (base (trim N e)))
    {p : Fin r → ℕ} (hp : ∀ i, 0 < p i) :
    ∀ᶠ m : ℕ in atTop, rank k x p m = ∑ a : Valid k x N, count a.val p m := by
  filter_upwards [eventually_ge_atTop (s*N)] with m hm
  exact rank_formula test (d := fun i => m*p i) (fun i => hm.trans (Nat.le_mul_of_pos_right _ (hp i)))

private lemma sum_limit {ι : Type} [Fintype ι] (a : ι → Pattern r s N)
    {p : Fin r → ℕ} (hp : ∀ i, 0 < p i) {L : ℝ} {f : ℕ → ℕ}
    (he : ∀ᶠ m : ℕ in atTop, f m = ∑ i, count (a i) p m)
    (hl : Tendsto (fun m : ℕ => (f m : ℝ) / (m : ℝ)^n) atTop (𝓝 L)) :
    L = ∑ i, coeff n (a i) * mon (powers (a i)) p := by
  have h (i : ι) : ∀ᶠ m : ℕ in atTop, count (a i) p m ≤ f m := by
    filter_upwards [he] with m hm
    rw [hm]
    exact Finset.single_le_sum (f := fun j => count (a j) p m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine tendsto_nhds_unique hl ?_
  refine (tendsto_finsetSum Finset.univ (fun i : ι => fun _ =>
    lower_count (a i) hp (h i) hl)).congr' ?_
  filter_upwards [he] with m hm
  rw [hm,Nat.cast_sum,Finset.sum_div]

theorem leading {x : Fin r → Fin s → F} (test : ∀ e, bad k x e ↔ bad k x (base (trim N e)))
    {p : Fin r → ℕ} (hp : ∀ i, 0 < p i) {L : ℝ}
    (hl : Tendsto (fun m : ℕ => (rank k x p m : ℝ) / (m : ℝ)^n) atTop (𝓝 L)) :
    L = ∑ a : Valid k x N, coeff n a.val * mon (powers a.val) p := by
  exact sum_limit (fun a : Valid k x N => a.val) hp (eventual_count test hp) hl

end BCHM.Session1.Multi
end
