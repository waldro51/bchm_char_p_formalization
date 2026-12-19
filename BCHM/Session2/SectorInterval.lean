module

public import BCHM.Session2.SectorAmple
import BCHM.Session2.WallCoefficients
import BCHM.Session2.ResolutionFanBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A supporting divisor for the finite chart. The Plücker relation
makes the difference with the final wall vanish on the entire left
interval and nonnegative on the right interval. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallChart
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ} {F : Fan m}
  {w v : Fin m} {j l : Fin (m+1)}

def length (F : Fan m) (w : Fin m) (j : Fin (m+1)) : ℕ :=
  if w.castSucc < j ∧ j ≠ Fin.last m then (det (F.v w.castSucc) (F.v j)).toNat else 0

def width (F : Fan m) (w : Fin m) : ℕ := ∑ j, length F w j

theorem width_pos {ρ : ℚ} (z : Center F w ρ) : 0 < width F w := by
  have hw : w.castSucc < w.succ := Fin.castSucc_lt_succ
  have h : length F w w.succ = 1 := by rw [length,if_pos ⟨hw,z.inner.ne⟩,F.regular]; rfl
  exact (show 0 < length F w w.succ from h.symm ▸ one_pos).trans_le
    (Finset.single_le_sum (f := length F w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

def early (F : Fan m) (w : Fin m) (E : Fin (m+1) → Prime X) : Divisor X :=
  ∑ j, if j ≠ 0 ∧ j ≤ w.castSucc then left F E j else 0

def finish (F : Fan m) (w : Fin m) (E : Fin (m+1) → Prime X) : Divisor X :=
  width F w • adjusted F w E (Fin.last m) + (F.v w.castSucc).1 • early F w E

def gap (F : Fan m) (w v : Fin m) (E : Fin (m+1) → Prime X) : Divisor X :=
  finish F w E - (F.v w.castSucc).1 • Sector.polar F w E v

theorem det_identity (x y z : Ray) :
    (det x z : ℝ) * y.1 - (x.1:ℝ) * det y z = (z.1:ℝ) * det x y := by
  unfold det
  push_cast
  ring

theorem before (U : FanModel F W) (hj : w.castSucc < j) (hl : l ≤ w.castSucc) :
    adjusted F w U.E j (U.E l) =
      (det (F.v w.castSucc) (F.v j) : ℝ) * (det (F.v l) (F.v w.succ) : ℝ) := by
  have hw : w.castSucc < w.succ := Fin.castSucc_lt_succ
  have hs : w.succ ≤ j := Nat.succ_le_of_lt hj
  have hf : (factor F w j:ℝ) = (det (F.v w.succ) (F.v j):ℝ) := by
    rcases hs.eq_or_lt with rfl|he
    · simp [factor,det,mul_comm]
    rw [factor,← Int.cast_natCast,Int.toNat_of_nonneg (FanBase.positive F _ _ he).le]
  have h : (det (F.v w.castSucc) (F.v w.succ) : ℝ) = 1 := by rw [F.regular];norm_num
  have he : left F U.E w.castSucc (U.E l) = (det (F.v l) (F.v w.castSucc) : ℝ) := by
    rw [leftAt]
    rcases hl.eq_or_lt with rfl|hl
    · simp [det,mul_comm]
    rw [if_pos hl]
  rw [adjusted,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,leftAt,if_pos (hl.trans_lt hj),
    hf,he]
  unfold det at *
  push_cast at *
  linear_combination -(((F.v l).1:ℝ) * (F.v j).2 - (F.v l).2 * (F.v j).1) * h

theorem after (U : FanModel F W) (j : Fin (m+1)) (hl : w.castSucc ≤ l) :
    adjusted F w U.E j (U.E l) =
      if l < j then (det (F.v l) (F.v j) : ℝ) else 0 := by
  rw [adjusted,Finsupp.add_apply,Finsupp.smul_apply,leftAt,leftAt,if_neg hl.not_gt,
    smul_zero,add_zero]

theorem difference (U : FanModel F W) (hj : w.castSucc < j) (he : j ≠ Fin.last m)
    (l : Fin (m+1)) :
    let t := (length F w j:ℝ) * adjusted F w U.E (Fin.last m) (U.E l) -
      (F.v w.castSucc).1 * adjusted F w U.E j (U.E l)
    0 ≤ t ∧ (l ≤ w.castSucc ∨ l = Fin.last m → t = 0) := by
  dsimp only
  rw [length,if_pos ⟨hj,he⟩,← Int.cast_natCast,Int.toNat_of_nonneg (FanBase.positive F _ _ hj).le]
  rcases le_or_gt l w.castSucc with hl|hl
  · rw [before U (Fin.castSucc_lt_last w) hl,before U hj hl,F.last]
    simp only [det,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    constructor
    · exact le_of_eq (by ring)
    intro _; ring
  rw [after U _ hl.le,after U _ hl.le]
  by_cases hle : l = Fin.last m
  · rw [hle,if_neg (lt_irrefl _),if_neg (not_lt_of_ge (Fin.le_last j))]
    simp
  rw [if_pos (lt_of_le_of_ne (Fin.le_last _) hle)]
  have ha : (det (F.v l) (F.v (Fin.last m)) : ℝ) = (F.v l).1 := by simp [F.last,det]
  rw [ha]
  refine ⟨?_,fun h => ((not_or.mpr ⟨hl.not_ge,hle⟩) h).elim⟩
  split
  · rw [det_identity]
    exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (FanBase.positive F _ _ hl).le)
  rw [mul_zero,sub_zero]
  exact mul_nonneg (by exact_mod_cast (FanBase.positive F _ _ hj).le) (Nat.cast_nonneg _)

end BCHM.Comparison.Sector
end
