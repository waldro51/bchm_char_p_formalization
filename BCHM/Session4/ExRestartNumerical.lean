module

public import BCHM.Session4.ExEffectiveSupport
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Raising the boundary toward the positive representative leaves a
numerical relation between the original adjoint, the scaling divisor, and
the part supported on the floor. -/
theorem numericalRelationOfRaise (hx : IsNormal X.S) (hfac : QFactorial X)
    {D N C F : Divisor X} (r : ℝ) (hNum : NumEq π D N) (hSum : r • N = C+F) :
    NumEq π (r • D) (C+F) := by
  have hReal := realCartierOfFactorial hfac
  refine ⟨hReal _, fun Z hZ => ?_⟩
  rw [← hSum,← smul_sub,Session1.degree_smul hx Z hNum.1,hNum.2 Z hZ,mul_zero]

/-- At a nef upper parameter, a ray negative for the unscaled adjoint is
negative on the floor-supported remainder. -/
theorem floorRayOfRaise (hx : IsNormal X.S) (hfac : QFactorial X) (hπ : ProjectiveOver π)
    (D B C F : Divisor X) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hNum : NumEq π (r • D) (C+F)) (hNef : Nef π (D+v • C))
    (hF : 0 ≤ F) (hUnit : ∀ P, F P ≠ 0 → B P = 1)
    (α : CurveClass X) (hα : Extremal π α) (hNeg : α D < 0) :
    ∃ P, B P = 1 ∧ α P.divisor < 0 := by
  have hReal := realCartierOfFactorial hfac
  have hEq := Session1.cone_eq (hReal (r • D)) (hReal (C+F))
    (fun Z hZ => Session1.degree_eq hx (hReal _) (hReal _) hNum hZ) hα.1
  have hZero : α 0 = 0 := by
    simpa using (Session1.cone_linear hx (Session1.realZero (X := X)) Session1.realZero 1 hα.1).symm
  have hMul : α (r • D) = r*α D := by
    simpa only [zero_add,hZero] using Session1.cone_linear hx Session1.realZero (hReal D) r hα.1
  have hAdd : α (C+F) = α C+α F := by
    simpa only [one_mul,one_smul] using Session1.cone_linear hx (hReal C) (hReal F) 1 hα.1
  rw [hMul,hAdd] at hEq
  have hUp := Session1.cone_nonneg hNef.1
    ((nefCurveCriterion π hπ hx _ hNef.1).mp hNef) hα.1
  rw [Session1.cone_linear hx (hReal D) (hReal C) v hα.1] at hUp
  have hC : 0 < α C := by
    by_contra! hC
    exact (not_lt_of_ge (hUp.trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hv.le hC)))) hNeg
  have hFneg : α F < 0 := by
    have hMulNeg := mul_neg_of_pos_of_neg hr hNeg
    linarith only [hEq,hMulNeg,hC]
  have hFF : NumEq π F F := by
    simp only [NumEq,sub_self]
    exact ⟨Session1.realZero,fun Z _ => Session1.degree_zero hx Z⟩
  exact floorRayOfEffectiveSupport hx hfac F B F (hReal F) hF hFF hUnit α hα hFneg

end BCHM.Session4
end
end
