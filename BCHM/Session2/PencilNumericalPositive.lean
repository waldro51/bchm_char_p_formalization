module
public import BCHM.Session2.PencilNumericalRank
import BCHM.Session4.ExPullback
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Evaluate the two desired ample classes on the lifted curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {J : PencilWeights C} {B : Pencil J}

theorem polarization (hy : QFactorial B.Y) (hr : RankOne B.f.f)
    {F : Curve B.Y} (hv : F.Vertical B.f.f)
    (hn : ∃ x y : F.T.S, B.r.f (F.f x) ≠ B.r.f (F.f y)) :
    Ample B.f.f (-B.P) := by
  have hx := D.dlt.1.2.1.1
  have rc := realCartierOfFactorial D.factorial
  have hy' := realCartierOfFactorial hy
  have h := principalDegree hx D.f.projective
    (show (curveImage B.r F hn).Vertical D.f.f from overBase B hv) C.divt
  rw [degreeSub hx _ (rc _) (rc _)] at h
  apply ample B.gx.1 B.f.projective hr hv (hy' _)
  rw [degreeNeg B.gx.1 F (hy' _),degreePullNonconstant B.r hx B.gx.1 F hn (rc _) B.pull,
    ← sub_eq_zero.mp h,neg_pos]
  exact negative hv hn

theorem adjoint (hy : QFactorial B.Y) (hr : RankOne B.f.f)
    {F : Curve B.Y} (hv : F.Vertical B.f.f)
    (hn : ∃ x y : F.T.S, B.r.f (F.f x) ≠ B.r.f (F.f y))
    {S A : Prime B.Y} (hs : degree F S.divisor = 0) (ha : degree F A.divisor = 0)
    (K Δ : Divisor B.Y)
    (he : PullsTo B.r (D.K + D.S.divisor + D.A.divisor + D.B)
      (K + S.divisor + A.divisor + B.E.divisor + Δ)) (δ : ℚ) :
    Ample B.f.f (-(K + ((1-(δ:ℝ)) • (S.divisor+A.divisor) + B.E.divisor + Δ))) := by
  have hx := D.dlt.1.2.1.1
  have rc := realCartierOfFactorial D.factorial
  have ry := realCartierOfFactorial hy
  have h := qdegree hx D.f.projective
    (show (curveImage B.r F hn).Vertical D.f.f from overBase B hv) D.adjoint
  rw [degreeSub hx _ (rc _) (rc _),degree_smul hx _ (rc _)] at h
  apply ample B.gx.1 B.f.projective hr hv (ry _)
  have eq : K + ((1-(δ:ℝ)) • (S.divisor+A.divisor) + B.E.divisor + Δ) =
      K + S.divisor + A.divisor + B.E.divisor + Δ - (δ:ℝ) • (S.divisor + A.divisor) := by
    rw [sub_smul,one_smul]
    abel
  rw [degreeNeg B.gx.1 _ (ry _),eq,degreeSub B.gx.1 _ (ry _) (ry _),
    degreePullNonconstant B.r hx B.gx.1 F hn (rc _) he,degree_smul B.gx.1 _ (ry _),
    addDegree B.gx.1 _ (ry _) (ry _),hs,ha,zero_add,mul_zero,sub_zero,neg_pos,sub_eq_zero.mp h]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast D.pos) (negative hv hn)

end BCHM.Comparison.PencilNumerical
end
