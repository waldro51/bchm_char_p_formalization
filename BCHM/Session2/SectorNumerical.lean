module

public import BCHM.Session2.WallPassed
import BCHM.Session1.EffectiveDegree
import BCHM.Session4.ExPullback
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A wall sequence starting at an interior ray of slope zero. Add a
multiple of the left divisor at the preceding ray to the subsequent left
divisors. The correction misses all components from the central ray onwards.
On earlier components the two slope contributions cancel. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart Session1 Session4
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ} {F : Fan m}
  {w i : Fin m} {ρ : ℚ}

structure Center (F : Fan m) (w : Fin m) (ρ : ℚ) : Prop where
  inner : w.succ < Fin.last m
  zero : slope ρ (F.v w.succ) = 0

namespace Center
variable (z : Center F w ρ)

include z in
theorem first : 0 < (F.v w.succ).1 := by
  simpa [F.last,det] using FanBase.positive F w.succ _ z.inner

include z in
theorem formula (j : Fin (m+1)) :
    (F.v w.succ).1 * slope ρ (F.v j) = (det (F.v w.succ) (F.v j) : ℚ) := by
  have h := z.zero
  unfold slope at *
  unfold det
  push_cast
  linear_combination ((F.v j).1 : ℚ) * h

include z in
theorem later {j : Fin (m+1)} (hj : w.succ < j) : 0 < slope ρ (F.v j) := by
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (F.v w.succ).1)
  rw [z.formula]
  exact_mod_cast FanBase.positive F _ _ hj

include z in
theorem earlier {j : Fin (m+1)} (hj : j ≤ w.succ) : slope ρ (F.v j) ≤ 0 := by
  rcases hj.eq_or_lt with rfl|hj
  · exact z.zero.le
  apply nonpos_of_mul_nonpos_right _ (Nat.cast_pos.mpr z.first : (0:ℚ) < (F.v w.succ).1)
  rw [z.formula,show det (F.v w.succ) (F.v j) = -det (F.v j) (F.v w.succ) by unfold det;ring]
  exact_mod_cast neg_nonpos.mpr (FanBase.positive F _ _ hj).le

end Center

def factor (F : Fan m) (w : Fin m) (j : Fin (m+1)) : ℕ :=
  (det (F.v w.succ) (F.v j)).toNat

theorem factor_zero {j : Fin (m+1)} (hj : j ≤ w.succ) : factor F w j = 0 := by
  rcases hj.eq_or_lt with rfl|hj
  · simp [factor,det,mul_comm]
  have h := FanBase.positive F _ _ hj
  unfold factor
  rw [show det (F.v w.succ) (F.v j) = -det (F.v j) (F.v w.succ) by unfold det;ring]
  omega

theorem Center.cancel (z : Center F w ρ) {j : Fin (m+1)} (hj : w.succ < j) :
    (F.v j).2 + (ρ:ℝ) * (F.v j).1 + (factor F w j : ℝ) *
      ((F.v w.castSucc).2 + (ρ:ℝ) * (F.v w.castSucc).1) = 0 := by
  have h : slope ρ (F.v j) + (factor F w j : ℚ) * slope ρ (F.v w.castSucc) = 0 := by
    apply mul_left_cancel₀ (Nat.cast_pos.mpr z.first : (0:ℚ) < (F.v w.succ).1).ne'
    rw [mul_add,mul_left_comm (_:ℚ) (factor F w j:ℚ),z.formula,z.formula,mul_zero,
      show det (F.v w.succ) (F.v w.castSucc) = -1 by
        rw [← F.regular w]; unfold det; ring,
      ← Int.cast_natCast (factor F w j),factor,
      Int.toNat_of_nonneg (FanBase.positive F _ _ hj).le]
    ring
  unfold slope at h
  exact_mod_cast h

def adjusted (F : Fan m) (w : Fin m) (E : Fin (m+1) → Prime X) (j : Fin (m+1)) : Divisor X :=
  left F E j + factor F w j • left F E w.castSucc

theorem unchanged (E : Fin (m+1) → Prime X) {j : Fin (m+1)} (hj : j ≤ w.succ) :
    adjusted F w E j = left F E j := by rw [adjusted,factor_zero hj,zero_smul,add_zero]

variable [IsAlgClosed k] (T : FanModel F W) (hy : IsNormal T.Y.S)
  (z : Center F w ρ) (hs : QPrincipal (FanBase.second F T.E + (ρ:ℝ) • T.total))

include hy hs in
theorem leftInitial (hn : Nef T.f.f (-T.total)) (j : Fin (m+1))
    (hj : slope ρ (F.v j) ≤ 0) : Nef T.f.f (left F T.E j) := by
  have rc := realCartierOfFactorial T.fac
  apply (nefCurveCriterion _ T.f.projective hy _ (rc _)).mpr
  intro A ha
  by_cases h : A.f (genericPoint A.T.S) ∈ support (left F T.E j)
  · have hr := effective_degree hy A (rc _) (FanBase.right_eff F T.E j)
      (Set.disjoint_left.mp (FanBase.apart F T.E T.apart j) h)
    have ht := (nefCurveCriterion _ T.f.projective hy _ hn.1).mp hn A ha
    rw [degreeNeg hy A (rc _),neg_nonneg] at ht
    rw [rightDegree T hy ρ hs j A ha,sub_nonneg] at hr
    exact (mul_nonneg_of_nonpos_of_nonpos (by unfold slope at hj; exact_mod_cast hj) ht).trans hr
  exact effective_degree hy A (rc _) (FanBase.left_eff F T.E j) h

include hy in
theorem leftAbsent {j l : Fin (m+1)} (hj : j < l) (A : Curve T.Y)
    (hl : A.f (genericPoint A.T.S) ∈ (T.E l).locus) :
    degree A (left F T.E j) = 0 := by
  have hq : QCartier (left F T.E j) := by
    apply T.fac
    intro P
    choose a ha using fun i => primeIntegral (T.E i) P
    refine ⟨∑ i, if i < j then det (F.v i) (F.v j) * a i else 0,?_⟩
    rw [left,Finsupp.finsetSum_apply,Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp [zsmul_eq_mul,ha]
  refine zeroAway hy A _ hq fun x hx => ?_
  obtain ⟨r,hr,hx⟩ := leftIndex T _ _ hx
  exact Set.disjoint_left.mp (T.apart r l (by omega)) hx
    (((genericPoint_specializes x).map A.f.continuous).mem_closed isClosed_closure hl)

include hy in
theorem degreeAdjusted (w : Fin m) (j : Fin (m+1)) (A : Curve T.Y) :
    degree A (adjusted F w T.E j) = degree A (left F T.E j) +
      (factor F w j : ℝ) * degree A (left F T.E w.castSucc) := by
  rw [adjusted,← Nat.cast_smul_eq_nsmul ℝ,
    linearDegree hy A _ _ _ (realCartierOfFactorial T.fac _) (realCartierOfFactorial T.fac _)]

include hy z hs in
theorem newNef {j : Fin (m+1)} (hj : w.succ < j)
    (hp : ∀ l, w.succ ≤ l → l < j → ∀ A : Curve T.Y, A.Vertical T.f.f →
      Set.range A.f ⊆ (T.E l).locus → 0 ≤ degree A T.total) :
    Nef T.f.f (adjusted F w T.E j) := by
  have rc := realCartierOfFactorial T.fac
  apply (nefCurveCriterion _ T.f.projective hy _ (rc _)).mpr
  intro A ha
  rw [degreeAdjusted T hy]
  let x := A.f (genericPoint A.T.S)
  by_cases h : x ∈ support (left F T.E j)
  · have hr := effective_degree hy A (rc _) (FanBase.right_eff F T.E j)
      (Set.disjoint_left.mp (FanBase.apart F T.E T.apart j) h)
    by_cases hn : x ∈ support (right F T.E w.castSucc)
    · obtain ⟨l,hl,hx⟩ := leftIndex T _ _ h
      obtain ⟨r,hr',hx'⟩ := rightIndex T _ _ hn
      have hsuc : w.succ.val = w.val+1 := rfl
      have hcs : w.castSucc.val = w.val := rfl
      have hlt : w.castSucc < w.succ := Fin.castSucc_lt_succ
      have hmem : ∃ d, w.succ ≤ d ∧ d < j ∧ x ∈ (T.E d).locus := by
        by_cases hb : w.succ ≤ l
        · exact ⟨l,hb,hl,hx⟩
        have he : r = w.succ := by
          by_contra hne
          exact Set.disjoint_left.mp (T.apart l r (by omega)) hx hx'
        exact ⟨r,he.ge,he.symm ▸ hj,hx'⟩
      obtain ⟨d,hd₀,hd₁,hd₂⟩ := hmem
      rw [leftAbsent T hy (hlt.trans_le hd₀) A hd₂,mul_zero,add_zero]
      have ht := hp d hd₀ hd₁ A ha (by
        rintro _ ⟨a,rfl⟩
        exact ((genericPoint_specializes a).map A.f.continuous).mem_closed isClosed_closure hd₂)
      rw [rightDegree T hy ρ hs j A ha,sub_nonneg] at hr
      have hd := (z.later hj).le
      unfold slope at hd
      exact (mul_nonneg (by exact_mod_cast hd) ht).trans hr
    have hw := effective_degree hy A (rc _) (FanBase.right_eff F T.E w.castSucc) hn
    have hsum := add_nonneg hr (mul_nonneg (Nat.cast_nonneg (factor F w j) (α := ℝ)) hw)
    rw [rightDegree T hy ρ hs j A ha,rightDegree T hy ρ hs w.castSucc A ha] at hsum
    convert hsum using 1
    linear_combination degree A T.total * z.cancel hj
  have hw : x ∉ support (left F T.E w.castSucc) := by
    intro hx
    obtain ⟨l,hl,hx⟩ := leftIndex T _ _ hx
    have he : left F T.E j (T.E l) = (det (F.v l) (F.v j) : ℝ) := by
      rw [left,Finsupp.finsetSum_apply,Finset.sum_eq_single l]
      · simp [hl.trans ((show w.castSucc < w.succ from Fin.castSucc_lt_succ).trans hj),Prime.divisor,zsmul_eq_mul]
      · intro a _ hne
        split <;> simp [Prime.divisor,T.distinct.ne hne]
      · simp
    have hn : left F T.E j (T.E l) ≠ 0 := by
      rw [he]
      exact_mod_cast (FanBase.positive F _ _ (hl.trans ((show w.castSucc < w.succ from Fin.castSucc_lt_succ).trans hj))).ne'
    exact h (Set.mem_iUnion₂.mpr ⟨_,Finsupp.mem_support_iff.mpr hn,hx⟩)
  exact add_nonneg (effective_degree hy A (rc _) (FanBase.left_eff F T.E j) h)
    (mul_nonneg (Nat.cast_nonneg _) (effective_degree hy A (rc _) (FanBase.left_eff F T.E _) hw))

end BCHM.Comparison.Sector
end
