module

public import BCHM.Session4.PointOrders
public import BCHM.Session4.StagePoint
public import BCHM.Session1.BBApproximate
public import BCHM.Session1.RealDegree
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Session1
variable {k : Type u} [Field k] {X Z U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}

theorem pointJets [IsAlgClosed k] (R : BPF.Quotient π L)
    (H : Divisor R.Y) (ha : AmpleCartier R.v H) : BaseJets R H := by
  intro c δ hc hδ Z g hg E P' H' he hp hh
  have hZ := normalPointBlowup R g hg
  have hy := R.contraction.2.1
  have hEC : Cartier E := by
    intro x
    obtain ⟨A,hx,t,_,he⟩ := he x
    exact ⟨A.val,_,hx,he⟩
  have hP := pullRCartier g hy hZ R.nef.1 hp
  have hH := pullRCartier g hy hZ (realCartier ha.1) hh
  have hpj : ProjectiveOver (g.f ≫ R.v) := ⟨IsProjectiveMorphism.comp g.projective.1 R.projective.1,
    by rw [Category.assoc,R.projective.2,g.projective.2]⟩
  have hi := pointStructureIso R.point
  have hu := pointSubsingleton R.point
  have hpr := projectiveOfPoint R.projective (isAffine_of_isAffineHom U.toSpec) R.point
  have hl : AbsNef R.P := ⟨R.nef.1,fun C =>
    (nefCurveCriterion _ R.projective hy _ R.nef.1).mp R.nef C (fun _ _ => Subsingleton.elim _ _)⟩
  have hA : AbsAmple ((δ : ℝ) • H) := ⟨U,R.v,hi,R.projective,0,fun _ => δ,fun _ => H,
    fun _ => ⟨by change (0 : ℝ) < δ; exact_mod_cast hδ,ha⟩,by simp⟩
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (ShortCurve.pointSlope hy hpr R.z R.closed
    (R.smooth R.z) R.P _ hl hA R.pos (c : ℝ))
  refine ⟨n₀,fun n hn' => ?_⟩
  have hNP : RCartier (n • P') := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realSmul hP _
  have hNH := realAdd hNP (realSmul hH (δ : ℝ))
  have hCE := realSmul (realCartier hEC) (c : ℝ)
  apply (nefCurveCriterion _ hpj hZ _ (realSub hNH hCE)).mpr
  intro C _
  rw [degreeSub hZ C hNH hCE,degree_smul hZ C (realCartier hEC),
    linearDegree hZ C _ _ _ hNP hH,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hZ C hP]
  by_cases hv : C.Vertical g.f
  · rw [degreePullConstant g hy hZ C hv R.nef.1 hp,
      degreePullConstant g hy hZ C hv (realCartier ha.1) hh,mul_zero,mul_zero,zero_add]
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (exceptionalNonpositive g hZ he C hv))
  simp only [Curve.Vertical,not_forall] at hv
  rw [degreePullNonconstant g hy hZ C hv R.nef.1 hp,
    degreePullNonconstant g hy hZ C hv (realCartier ha.1) hh]
  obtain ⟨m,hm,hord,hmiss⟩ := exceptionalPointOrder R g hZ he C hv
  rw [hm]
  apply sub_nonneg.mpr
  let B := curveImage g C hv
  by_cases hb : NV.Meets B R.z
  · have hs := hn n hn' B m hb hord
    rw [← Nat.cast_smul_eq_nsmul ℝ,
      linearDegree hy B _ _ _ (realSmul hl.1 _) (realCartier ha.1),degree_smul hy B hl.1] at hs
    exact hs
  rw [hmiss hb,Nat.cast_zero,mul_zero]
  exact add_nonneg (mul_nonneg (by positivity) (hl.2 B))
    (mul_nonneg (by positivity) (BB.positiveCartier hy hi ha B).le)

end BCHM.Session4
end
end
