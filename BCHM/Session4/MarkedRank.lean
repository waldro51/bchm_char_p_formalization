module

import all BCHM.Session4.Divisorial
public import BCHM.Session4.Mobile
public import BCHM.Session4.ExPullback
public import BCHM.GeographySteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k} {a : Modification X Y}
    {E : Prime X} {D : Divisor X}

/-- Positivity on one contracted curve tests ampleness in relative rank one. -/
theorem positiveRankOne (hx : IsNormal X.S) (hr : RankOne a.f)
    (hd : RCartier D) (C : Curve X) (hc : C.Vertical a.f) (h : 0 < degree C D) :
    Ample a.f D := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx a.projective
  have ha := ampleOfCartier hH
  have hhr := realCartier hH.1
  obtain ⟨r,hr₀,hr'⟩ := Geography.positiveDegree hx H ha
  have hpos := hr₀.trans_le (hr' C hc)
  let t := degree C D / degree C H
  have ht : 0 < t := div_pos h hpos
  have hn : Nef a.f (D - t • H) := by
    refine (nefCurveCriterion _ a.projective hx _ (realSub hd (realSmul hhr _))).mpr fun T hv => ?_
    rw [degreeSub hx T hd (realSmul hhr _),degree_smul hx T hhr,
      show t = degree C D / degree C H from rfl,div_mul_eq_mul_div,degreeProportional hx hr hd hhr C hc T hv,
      mul_div_cancel_left₀ _ hpos.ne',sub_self]
  simpa only [add_sub_cancel] using ampleAddNef _ a.projective hx _ _ (ampleScale ha ht) hn

theorem exceptionalAntiAmple (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (hr : RankOne a.f) (he : Exceptional a E) :
    Ample a.f (-E.divisor) := by
  obtain ⟨C,hc,hneg⟩ := negativeTest hx hy hf he
  exact positiveRankOne hx hr (realCartierOfFactorial hf _) C hc
    (by rw [degreeNeg hx C (realCartierOfFactorial hf _)]; exact neg_pos.mpr hneg)

/-- On a divisorial contraction a positive divisor with zero coefficient
on the exceptional prime has nonnegative degree on the contracted ray. -/
theorem degreeOffExceptional (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : QFactorial X) (hf' : QFactorial Y) (hr : RankOne a.f) (he : Exceptional a E)
    (hd : 0 ≤ D) (hz : D E = 0) (C : Curve X) (hc : C.Vertical a.f) :
    0 ≤ degree C D := by
  obtain ⟨G,hG,_⟩ := pushforwardUnique a hy hx D
  have hg : 0 ≤ G := by
    intro Q
    obtain ⟨x,hx'⟩ := Resolution.surjective a Q.val
    let F : Prime X := ⟨x,Resolution.coheight_one a hy _ (by rw [hx',Q.property])⟩
    rw [Finsupp.zero_apply,← hG Q F hx']
    exact hd F
  have hrG := realCartierOfFactorial hf' G
  obtain ⟨M,hM,_,hm⟩ := pullbackExists hy hx a G hrG
  have hm' : 0 ≤ M := effectivePullback a hy hx _ _ hrG hg hM
  have heq : M = D + M E • E.divisor := by
    ext P
    by_cases hp : Exceptional a P
    · rw [uniqueExceptional hx hy hf hr he hp]
      simp [hz,Prime.divisor]
    have hne : E ≠ P := by rintro rfl; contradiction
    let Q : Prime Y := ⟨a.f P.val,not_not.mp hp⟩
    simp [Prime.divisor,hne,(hm Q P rfl).trans (hG Q P rfl).symm]
  have h₁ := degreePullConstant a hy hx C hc hrG hM
  rw [heq,linearDegree hx C D E.divisor (M E) (realCartierOfFactorial hf _)
    (realCartierOfFactorial hf _)] at h₁
  obtain ⟨r,hpos,hmin⟩ := Geography.positiveDegree hx _ (exceptionalAntiAmple hx hy hf hr he)
  have h₂ := hpos.trans_le (hmin C hc)
  rw [degreeNeg hx C (realCartierOfFactorial hf _),neg_pos] at h₂
  have h₃ : 0 ≤ M E := hm' E
  linarith [mul_nonpos_of_nonneg_of_nonpos h₃ h₂.le]

end BCHM.Session4
end
