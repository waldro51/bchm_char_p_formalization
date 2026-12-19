module

public import BCHM.Types.Systems
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! An index estimate from bounded integral rows. The number of rows
is unrestricted. Only the number of exceptional columns matters. -/
@[expose] public noncomputable section
open scoped Classical
namespace BCHM.Bounded.Index
variable {ι : Type*} [Fintype ι] {B s C : ℕ}

private theorem approximate (hB : 0 < B) (hs : Fintype.card ι ≤ s) (a : ι → ℝ) :
    ∃ (d : ℕ) (u : ι → ℤ), 0 < d ∧ d ≤ B^s ∧
      ∀ i, |d*a i - u i| * B < 1 := by
  let n := B^s
  let t (j : Fin (n+1)) (i : ι) := (B:ℝ) * Int.fract (j.val*a i)
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have ht (j i) : 0 ≤ t j i := mul_nonneg hb.le (Int.fract_nonneg _)
  have ht' (j i) : ⌊t j i⌋₊ < B :=
    (Nat.floor_lt (ht j i)).mpr (mul_lt_of_lt_one_right hb (Int.fract_lt_one _))
  let g (j i) : Fin B := ⟨_,ht' j i⟩
  obtain ⟨y,x,hne,hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right hB hs))
  suffices ∀ x y : Fin (n+1), x < y → g x = g y →
      ∃ (d : ℕ) (u : ι → ℤ), 0 < d ∧ d ≤ B^s ∧
        ∀ i, |d*a i - u i| * B < 1 by
    rcases lt_or_gt_of_ne hne with h|h
    · exact this _ _ h hg
    exact this _ _ h hg.symm
  intro x y hxy he
  have h : x.val < y.val := hxy
  refine ⟨y.val-x.val,fun i => ⌊y.val*a i⌋ - ⌊x.val*a i⌋,by omega,
    (Nat.sub_le ..).trans (Nat.le_of_lt_succ y.isLt),fun i => ?_⟩
  have ha : ⌊t x i⌋₊ = ⌊t y i⌋₊ := congrArg Fin.val (congrFun he i)
  rw [← abs_of_pos hb, ← abs_mul, Nat.cast_sub h.le,Int.cast_sub]
  have hstep :
      (((y.val:ℝ)-x.val) * a i - ((⌊y.val*a i⌋:ℝ) - ⌊x.val*a i⌋)) * B =
        t y i - t x i := by unfold t Int.fract; ring
  rw [hstep,abs_lt]
  have hu := Nat.lt_floor_add_one (t x i)
  have hv := Nat.floor_le (ht x i)
  rw [ha] at hu hv
  constructor <;> linarith only [hu,hv,Nat.lt_floor_add_one (t y i),Nat.floor_le (ht y i)]

private theorem small_row {d : ℕ} {a : ι → ℝ} {u : ι → ℤ} {q : ℝ}
    (hs : Fintype.card ι ≤ s) (hB : (s+1)*C < B)
    (hu : ∀ i, |d*a i - u i| * B < 1) (hq : (d:ℝ)*B < q)
    (x : ℝ) (v : ι → ℤ) (hx : |x| ≤ C) (hv : ∀ i, |(v i:ℝ)| ≤ C)
    (z : ℤ) (he : (z:ℝ) = x/q + ∑ i, a i * v i) :
    (d:ℝ)/q * x + ∑ i, (d*a i - u i) * v i = 0 := by
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hB)
  have hq' : 0 < q := lt_of_le_of_lt (by positivity) hq
  let r := (d:ℤ)*z - ∑ i, u i * v i
  have hr : (r:ℝ) = (d:ℝ)/q * x + ∑ i, (d*a i - u i) * v i := by
    simp only [r,Int.cast_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,he,mul_add,
      Finset.mul_sum,sub_mul,Finset.sum_sub_distrib,mul_assoc]
    ring
  have hl : |(d:ℝ)/q * x| * B ≤ C := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ d/q),mul_right_comm,div_mul_eq_mul_div]
    exact (mul_le_of_le_one_left (abs_nonneg x) ((div_lt_one hq').mpr hq).le).trans hx
  have ht : |∑ i, ((d:ℝ)*a i - u i) * v i| * B ≤ (s:ℝ)*C := by
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hb.le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ (C:ℝ) ?_).trans ?_
    · intro i _
      rw [abs_mul,mul_right_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hu i).le).trans (hv i)
    · rw [nsmul_eq_mul,Finset.card_univ]
      gcongr
  have hl' : |(r:ℝ)| * B < 1 * (B:ℝ) := by
    rw [hr]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) hb.le) ?_
    rw [add_mul,one_mul]
    have hh : ((s:ℝ)+1)*C < B := by exact_mod_cast hB
    linarith only [hl,ht,hh]
  have hz := Int.abs_lt_one_iff.mp (show |r| < 1 by exact_mod_cast lt_of_mul_lt_mul_right hl' hb.le)
  rw [← hr,hz,Int.cast_zero]

def bound (s C : ℕ) := ((s+1)*C+1)^(s+1)

theorem bounded_rows {Row : Type*} (hs : Fintype.card ι ≤ s)
    (x : Row → ℝ) (v : Row → ι → ℤ) (hx : ∀ j, |x j| ≤ C)
    (hv : ∀ j i, |(v j i:ℝ)| ≤ C)
    (ind : ∀ (t : ℝ) (b : ι → ℝ), (∀ j, t*x j + ∑ i, b i * v j i = 0) → t = 0)
    (a : ι → ℝ) {q : ℝ} (h : ∀ j, ∃ z : ℤ, (z:ℝ) = x j/q + ∑ i, a i * v j i) :
    q ≤ bound s C := by
  let B := (s+1)*C+1
  obtain ⟨d,u,hd,hd',hu⟩ := approximate (B := B) (Nat.succ_pos _) hs a
  by_contra! hq
  have hq' : (d:ℝ)*B < q := by
    refine lt_of_le_of_lt ?_ hq
    unfold bound
    exact_mod_cast (show d*B ≤ B^(s+1) by rw [pow_succ];gcongr)
  have hq0 : 0 < q := lt_of_le_of_lt (by positivity) hq'
  refine (div_pos (Nat.cast_pos.mpr hd) hq0).ne' (ind _ (fun i => d*a i - u i) ?_)
  intro j
  obtain ⟨z,hz⟩ := h j
  exact small_row hs (Nat.lt_succ_self _) hu hq' _ _ (hx j) (hv j) z hz

end BCHM.Bounded.Index
end
