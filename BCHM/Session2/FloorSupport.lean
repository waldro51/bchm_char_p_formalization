module
public import BCHM.Session2.FloorGraph
import BCHM.Session2.ChartBase
import BCHM.Session2.Uniform
import BCHM.Session2.Sections
import BCHM.Session3.GStepsSupport
import BCHM.Session3.GStepsExceptional
import BCHM.Session4.ExPullback
import BCHM.Session1.Restriction
import BCHM.Session1.BBRestriction
import BCHM.Session1.CurveBounds
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.EffectiveDegree
import BCHM.Session5.Ample
import Mathlib.Tactic.Linarith

/-! A prime in the comparison target with zero graph error cannot
be exceptional over the Stein factor. On a curve avoiding the error
the old restricted degree is nonpositive and the new one positive. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} {A : Setup k n}
  {X Y Z : Variety k}

theorem negative (A : Setup k n) {P : Divisor A.S}
    (hp : Restriction A.ν.ι A.P P) (C : Curve A.S) (hv : C.Vertical A.g.f) :
    degree C P ≤ 0 := by
  have hx := A.normalX
  obtain ⟨m,hm,hc,hc',h⟩ := hp
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hr : RestrictsCartier A.ν.ι (m • A.P) (m • P) := by
    refine ⟨hc,hc',1,1,?_,one_ne_zero,fun Q => ?_⟩
    · refine ⟨⟨(support A.P)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,?_,
        one_ne_zero,fun Q hQ => ?_⟩
      · rw [A.ν.generic]
        exact Refinement.primeOutside A.Pavoids
      · have hz : A.P Q = 0 := Classical.byContradiction fun hh => hQ (Graphs.support_of_coeff hh)
        simp [hz,ord]
    · obtain ⟨t,s,ht,hu,hu',hord⟩ := h Q
      exact ⟨t,s,ht,by simpa using hu,hu',by simpa [nsmul_eq_mul] using hord⟩
  have hreal := realSmul (realCartier hc') (m:ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm'] at hreal
  apply nonpos_of_mul_nonpos_right _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  rw [← degree_smul A.ν.normal C hreal,Nat.cast_smul_eq_nsmul]
  by_cases hh : ∃ x y, (C.f ≫ A.ν.ι) x ≠ (C.f ≫ A.ν.ι) y
  · let B : Curve A.X := ⟨C.T,C.normal,C.dim,C.proper,C.f ≫ A.ν.ι,
      by rw [Category.assoc,A.ν.overK,C.overK],hh⟩
    have hver : B.Vertical A.smallMap.f := by
      change C.Vertical (A.ν.ι ≫ A.smallMap.f)
      rw [A.comm]
      exact fun x y => congrArg A.base (hv x y)
    obtain ⟨H,hH⟩ := restrictCartier_exists hx (C.f ≫ A.ν.ι) hc
    have hn := Session5.nefOfAmple A.ample
    have hi : RCartier A.P := by simpa using realSmul hn.1 (-1)
    rw [degree_cartier A.ν.normal C (restrictCartierThrough hx hr hH),
      ← degree_cartier hx B hH,← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx B hi]
    have hneg := (nefCurveCriterion _ A.smallMap.projective hx _ hn.1).mp hn B hver
    rw [degreeNeg hx B hi] at hneg
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonneg.mp hneg)
  push Not at hh
  have hf : RestrictsCartier (C.f ≫ A.ν.ι) (m • A.P) 0 := by
    obtain ⟨O,t,ho,ht,hu⟩ := hc ((C.f ≫ A.ν.ι) (genericPoint C.T.S))
    refine ⟨hc,cartierZero,t,1,⟨O,ho,ht,hu⟩,one_ne_zero,fun E => ?_⟩
    refine ⟨t,1,⟨O,?_,ht,hu⟩,⟨1,by rw [map_one,div_self ht],map_one _⟩,
      one_ne_zero,by simp [ord]⟩
    rw [hh _ (genericPoint C.T.S)]
    exact ho
  rw [degree_cartier A.ν.normal C (restrictCartierThrough hx hr hf)]
  simp [total]

theorem nonconstant (a : Modification Y X) (C : Curve Y)
    (V : X.S.Opens) (hi : IsIso (a.f ∣_ V)) (hv : a.f (C.f (genericPoint C.T.S)) ∈ V) :
    ∃ x y, a.f (C.f x) ≠ a.f (C.f y) := by
  by_contra! he
  have h (x) : C.f x ∈ a.f ⁻¹ᵁ V := by
    change a.f (C.f x) ∈ V
    rwa [he x (genericPoint C.T.S)]
  obtain ⟨x,y,hne⟩ := C.nonconstant
  apply hne
  suffices (⟨C.f x,h x⟩ : a.f ⁻¹ᵁ V) = ⟨C.f y,h y⟩ from congrArg Subtype.val this
  apply (a.f ∣_ V).homeomorph.injective
  exact Subtype.ext ((morphismRestrict_base_coe a.f V ⟨C.f x,h x⟩).trans
    ((he x y).trans (morphismRestrict_base_coe a.f V ⟨C.f y,h y⟩).symm))

theorem positiveDegree (a : Modification X Z) (hx : IsNormal X.S)
    {H : Divisor X} (hH : Ample a.f H) (C : Curve X) (hc : C.Vertical a.f) :
    0 < degree C H := by
  obtain ⟨D,hd,_⟩ := effectiveAmple hx a.projective
  have hn : C.cls ≠ 0 := by
    intro e
    have hh := congrFun e D
    simp [Curve.cls,realCartier hd.1] at hh
    exact (ample_degree hx hd hc).ne hh.symm
  simpa only [Curve.cls,if_pos (ampleReal hH)] using
    ample_positive _ a.projective hx hH C.cls (curve_mem hc) hn

theorem notExceptional (T : Target A) (E : Prime T.V) (P : Prime T.T)
    (he : T.π.f E.val = P.val) (hz : T.F E = 0) :
    Order.coheight (T.τ.f P.val) = 1 := by
  by_contra hbad
  let a := Resolution.compose T.τ T.π
  have hexc : Exceptional a E := by
    change Order.coheight (T.τ.f (T.π.f E.val)) ≠ 1
    rwa [he]
  obtain ⟨V,hv,hi⟩ := T.π.isoAtPrime T.normal P
  let O : T.V.S.Opens := T.π.f ⁻¹ᵁ V ⊓ ⟨(support T.F)ᶜ,(Graphs.support_closed _).isOpen_compl⟩
  have hO : E.val ∈ O :=
    ⟨show T.π.f E.val ∈ V by rwa [he],Refinement.primeOutside hz⟩
  obtain ⟨C,hc,_,hx⟩ := Graphs.covered_by_curves a A.normalU E hexc O hO
  have hn := nonconstant T.π C V hi hx.1
  have hp := positiveDegree T.τ T.normal T.ample (curveImage T.π C hn) hc
  obtain ⟨D,Q,H,hd,hq,hh,hf⟩ := T.graph
  have hr := ampleReal T.ample
  rw [← degreePullNonconstant T.π T.normal T.normalV C hn hr hh] at hp
  obtain ⟨m,hm,_,hm',_⟩ := id hd
  have hd' := realOfIndex _ m hm hm'
  have hq' := pullRCartier T.r A.ν.normal T.normalV hd' hq
  have hh' := pullRCartier T.π T.normal T.normalV hr hh
  have hq0 : degree C Q ≤ 0 := by
    by_cases h : ∃ x y, T.r.f (C.f x) ≠ T.r.f (C.f y)
    · rw [degreePullNonconstant T.r A.ν.normal T.normalV C h hd' hq]
      apply negative A hd
      change C.Vertical (T.r.f ≫ A.g.f)
      rw [T.comm]
      exact hc
    push Not at h
    exact (degreePullConstant T.r A.ν.normal T.normalV C h hd' hq).le
  have hfr : RCartier T.F := hf.symm ▸ realSub hq' hh'
  have heff := effective_degree T.normalV C hfr T.effective hx.2
  rw [hf, degreeSub T.normalV C hq' hh'] at heff
  linarith

end BCHM.Comparison.FloorInput
end
