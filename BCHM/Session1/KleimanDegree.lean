module

public import BCHM.Session1.KleimanPicard
public import BCHM.Session1.KleimanRatio
public import StacksFrontier.AlgebraicGeometry.Picard.CurveDegreeHom
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveAmple
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Tactic.Positivity

/-! Compare the two degree conventions on each parametrizing curve.
The argument uses positivity on the ample cone. No choice of a
generator of the image of the Picard degree map is necessary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.Picard
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} (C : Curve X)

def deg : ofScheme C.T.S →+ ℤ :=
  let _ := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  invertibleCurveDegreeHom k C.T.toSpec C.dim.le

theorem ample_iff (D : integral C.T) :
    AmpleCartier (toBase C.T) D.val ↔ 0 < deg C (pic C.normal D) := by
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have : IsCurve k C.T.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk,C.dim⟩
  have hd : Cartier D.val := D.property
  have hI : IsInvertibleModule C.T.S (sheaf C.normal D.val) := invertible C.normal _ hd
  have : AlgebraicGeometry.SheafOfModules.IsInvertible C.T.S.presheaf C.T.S.ringCatSheaf.property
      (sheaf C.normal D.val) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mp hI
  refine (absolute_ample C.normal C.proper hd).symm.trans
    ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).symm.trans ?_)
  refine (isAmple_iff_invertibleCurveDegree_pos k C.T.toSpec C.dim.le
    (sheaf C.normal D.val)).trans ?_
  exact iff_of_eq (congrArg (fun z : ℤ => 0 < z)
    (invertibleCurveDegreeHom_picardClass k C.T.toSpec C.dim.le
      (sheaf C.normal D.val) (invertible C.normal _ hd)).symm)

theorem scale [IsAlgClosed k] :
    ∃ c : ℝ, 0 < c ∧ ∀ D : integral C.T, total C.T D.val = c * deg C (pic C.normal D) := by
  let u := (deg C).comp (pic C.normal)
  let v := (total C.T).toAddMonoidHom.comp (integral C.T).subtype
  obtain ⟨H,hh,_⟩ := effectiveAmple C.normal (projective C.proper)
  refine proportional u v ?_ ⟨H,hh.1⟩ ((ample_iff C ⟨H,hh.1⟩).mp hh)
  intro D h
  let Z : Curve C.T :=
    ⟨C.T,C.normal,C.dim,C.proper,𝟙 _,Category.id_comp _,by
      obtain ⟨x,y,hxy⟩ := C.nonconstant
      exact ⟨x,y,fun e => hxy (congrArg C.f e)⟩⟩
  have hv : Z.Vertical (toBase C.T) := fun x y =>
    Subsingleton.elim (C.T.toSpec x) (C.T.toSpec y)
  have he := of_pull C.normal C.normal (𝟙 C.T.S) D D (schemePullbackClass_id _ _)
  exact ampleCurveTotal (X := C.T) (C := Z) (E := D.val) C.normal ((ample_iff C D).mpr h) hv he

theorem test_degree [IsAlgClosed k] (hx : IsNormal X.S) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : integral X,
      degree C D.val = c * deg C (schemePullbackClass C.f (pic hx D)) := by
  obtain ⟨c,hh,he⟩ := scale C
  refine ⟨c,hh,fun D => ?_⟩
  obtain ⟨F,hF⟩ := represented C.normal (schemePullbackClass C.f (pic hx D))
  rw [degree_cartier hx C (of_pull hx C.normal C.f D F hF.symm),he F,hF]

theorem ample_of_degree [IsAlgClosed k] (D : integral C.T) (h : 0 < total C.T D.val) :
    AmpleCartier (toBase C.T) D.val := by
  obtain ⟨c,hh,he⟩ := scale C
  rw [he] at h
  exact (ample_iff C D).mpr (Int.cast_pos (R := ℝ) |>.mp
    (pos_of_mul_pos_right h hh.le))

end BCHM.Session1.Kleiman
end
