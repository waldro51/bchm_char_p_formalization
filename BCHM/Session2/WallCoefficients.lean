module

public import BCHM.Session2.WallRecords
import BCHM.Session2.ResolutionFanBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coefficients of a wall at the current and neighboring labels.
The determinant bound accounts for every earlier ray at once. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {W : Variety k} {m : ℕ} {F : Fan m}

theorem leftAt (U : FanModel F W) (j l) : left F U.E j (U.E l) =
    if l < j then (det (F.v l) (F.v j) : ℝ) else 0 := by
  rw [left,Finsupp.finsetSum_apply,Finset.sum_eq_single l]
  · split <;> simp [Prime.divisor,zsmul_eq_mul]
  · intro b _ hb
    split <;> simp [Prime.divisor,U.distinct.eq_iff,hb]
  simp

theorem rightAt (U : FanModel F W) (j l) : right F U.E j (U.E l) =
    if j < l then (det (F.v j) (F.v l) : ℝ) else 0 := by
  rw [right,Finsupp.finsetSum_apply,Finset.sum_eq_single l]
  · split <;> simp [Prime.divisor,zsmul_eq_mul]
  · intro b _ hb
    split <;> simp [Prime.divisor,U.distinct.eq_iff,hb]
  simp

theorem wallOff (U : FanModel F W) (i : Fin m) (P : Prime U.Y)
    (hp : P ∉ Set.range U.E) : wall F U.E i P = 0 := by
  have h (l) : U.E l ≠ P := fun he => hp ⟨l,he⟩
  rw [wall,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · rfl
  split
  · rw [left,Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    split <;> simp [Prime.divisor,h]
  rw [right,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  split <;> simp [Prime.divisor,h]

theorem wallZero (U : FanModel F W) (i : Fin m) (l : Fin (m+1))
    (hl : i.castSucc ≤ l) (hl' : l ≤ i.succ) : wall F U.E i (U.E l) = 0 := by
  rw [wall,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · rfl
  split
  next h => rw [leftAt,if_neg (h.trans hl).not_gt]
  next h =>
    have hj : i.succ ≤ j := lt_of_not_ge h
    rw [rightAt,if_neg (hl'.trans hj).not_gt]

theorem wallBefore (U : FanModel F W) (i j : Fin m) (hj : j.succ = i.castSucc) :
    wall F U.E i (U.E j.castSucc) = 1 := by
  have ha : j.castSucc < i.castSucc := hj ▸ (show j.castSucc < j.succ from Nat.lt_succ_self _)
  have hz : i.castSucc ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt ha)
  rw [wall,Finsupp.finsetSum_apply,Finset.sum_eq_single i.castSucc]
  · rw [if_neg (not_or.mpr ⟨hz,(Fin.castSucc_lt_last i).ne⟩),if_pos le_rfl,
      leftAt,if_pos ha,← hj,F.regular,Int.cast_one]
  · intro l _ hl
    split
    · rfl
    split
    next h =>
      have h' : l ≤ j.castSucc := by
        have hh := h.lt_of_ne hl
        rw [← hj] at hh
        exact Nat.le_of_lt_succ hh
      rw [leftAt,if_neg h'.not_gt]
    next h => rw [rightAt,if_neg (ha.trans (lt_of_not_ge h)).not_gt]
  simp

theorem wallBound (U : FanModel F W) (i : Fin m) (l : Fin (m+1)) :
    0 ≤ (det (F.v i.castSucc) (F.v l) : ℝ) + wall F U.E i (U.E l) := by
  let f (j : Fin (m+1)) : Divisor U.Y := if j = 0 ∨ j = Fin.last m then 0
    else if j ≤ i.castSucc then left F U.E j else right F U.E j
  have h (j) : 0 ≤ f j := by
    unfold f
    split
    · exact le_rfl
    split
    · exact FanBase.left_eff _ _ _
    exact FanBase.right_eff _ _ _
  have hs : f i.castSucc ≤ wall F U.E i :=
    Finset.single_le_sum (f := f) (fun j _ => h j) (Finset.mem_univ _)
  rcases lt_trichotomy l i.castSucc with hl|hl|hl
  · have hz : i.castSucc ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hl)
    have he := hs (U.E l)
    rw [show f i.castSucc = _ from if_neg (not_or.mpr ⟨hz,(Fin.castSucc_lt_last i).ne⟩),
      if_pos le_rfl,leftAt,if_pos hl] at he
    have hd : det (F.v i.castSucc) (F.v l) = -det (F.v l) (F.v i.castSucc) := by
      unfold det
      ring
    rw [hd,Int.cast_neg]
    linarith only [he]
  · rw [hl,show det (F.v i.castSucc) (F.v i.castSucc) = 0 by unfold det;ring,
      Int.cast_zero,zero_add]
    exact ((h _).trans hs) _
  exact add_nonneg (by exact_mod_cast (FanBase.positive F _ _ hl).le) (((h _).trans hs) _)

end BCHM.Comparison.WallChart
end
