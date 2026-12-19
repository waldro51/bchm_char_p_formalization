module

public import BCHM.Session4.PointModel
public import BCHM.Session4.PointDegrees
public import BCHM.Foundations
public import BCHM.Session5.Ample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open BPF Session1 NV
variable {k : Type u} [Field k] {X U Z V : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
  {R : BPF.Quotient π L}

private theorem normalOfReplacement (T : Replacement R) : IsNormal X.S := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro x
  by_cases h : x ∈ R.V
  · obtain ⟨y,rfl⟩ := Resolution.surjective R.a x
    let w : R.a.f ⁻¹ᵁ R.V := ⟨y,h⟩
    have : IsIso (R.a.f.stalkMap y) :=
      (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
        (morphismRestrictStalkMap R.a.f R.V w)).mp
          (((isIso_iff_isIso_stalkMap _).mp R.openGraph.1).2 w)
    let e := (asIso (R.a.f.stalkMap y)).symm.commRingCatIsoToRingEquiv
    exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (R.normal.stalk_normal y)⟩
  obtain ⟨O,i,j,hi,hj,_,_,he,_,_⟩ := T.outside
  obtain ⟨u,rfl⟩ : x ∈ Set.range i := by rw [he]; exact fun hm => h (R.support hm)
  let e := ((asIso (j.stalkMap u)).trans (asIso (i.stalkMap u)).symm).commRingCatIsoToRingEquiv
  exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (T.klt.1.1.stalk_normal _)⟩

private theorem realOfQPull {D : Divisor X} {P : Divisor U} (h : QPull π D P) : RCartier D := by
  obtain ⟨m,G,hm,hG,s,hs⟩ := h
  exact realOfQ ⟨m,hm,by
    have hc := Comparison.cartierAdd (cartierPrincipal hs) hG.2.1
    rwa [sub_add_cancel] at hc⟩

variable [IsAlgClosed k]

theorem replacementDegree (T : Replacement R) (hV : IsNormal V.S) (r : Modification V T.W)
    (C : Curve V) :
    mapDeg C (C.f ≫ r.f ≫ T.b.f) T.L' = mapDeg C (C.f ≫ r.f ≫ T.a.f ≫ R.b) R.P := by
  obtain ⟨M,H,hm,ha,hb⟩ := T.same
  obtain ⟨G,hg,hg'⟩ := R.desc
  have he : M = G := by ext P; exact (hm P).unique (hg P) (normalOfReplacement T)
  subst G
  have hc : (C.f ≫ r.f) ≫ T.W.toSpec = C.T.toSpec := by
    rw [Category.assoc,r.projective.2,C.overK]
  have hv : (C.f ≫ r.f ≫ T.a.f) ≫ R.W.toSpec = C.T.toSpec := by
    rw [← Category.assoc C.f,Category.assoc _ T.a.f,T.a.projective.2,hc]
  have h1 := mapDegPull hV T.normal T.klt.1.1 C hc (realOfQ T.index) hb
  have h2 := mapDegPull hV T.normal R.normal C hc (realOfQPull hg') ha
  have h3 := mapQPull hV R.normal R.contraction.2.1 C hv R.contraction.1.2
    (realOfQPull hg') R.nef.1 hg'
  simp only [Category.assoc] at h1 h2 h3
  exact (h1.symm.trans h2).trans h3

private theorem liftEffective {Y : Variety k} (hv : IsNormal V.S) (hy : IsNormal Y.S)
    {f : V.S ⟶ Y.S} (hs : Function.Surjective f)
    {D : Divisor Y} (hd : Cartier D) (he : 0 ≤ D) :
    ∃ G : Divisor V, RestrictsCartier f D G ∧ 0 ≤ G ∧ support G = f ⁻¹' support D := by
  apply restrictEffectiveCartier hv hy hd he
  obtain ⟨y,hy⟩ := hs (genericPoint Y.S)
  intro hn
  apply genericOutside D
  rw [← hy]
  exact ((genericPoint_specializes y).map f.continuous).mem_closed (supportClosed D) hn

private theorem mapCartierDegree {Y : Variety k} (hv : IsNormal V.S) (hy : IsNormal Y.S)
    (C : Curve V) {f : V.S ⟶ Y.S} (hf : f ≫ Y.toSpec = V.toSpec)
    {D : Divisor Y} {G : Divisor V} (h : RestrictsCartier f D G) :
    degree C G = mapDeg C (C.f ≫ f) D :=
  mapDegRestriction hv hv hy C C.overK hf
    ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => h,by simp,by simp⟩

theorem pointBoundOfVertical (T : Replacement R) (c : ℕ) (hc : 0 < c) (hn : Nef T.v (c • T.L' - T.S))
    (g : Modification Z R.Y) (hg : BlowupOf (PointIdeal R) g.f)
    {E P : Divisor Z} (he : IdealDivisor ((PointIdeal R).comap g.f) E)
    (hr : PullsTo g R.P P) (hEA : ∀ C : Curve Z, C.Vertical g.f → degree C E ≤ 0) : ∃ ε : ℚ, 0 < ε ∧ Nef (g.f ≫ R.v) (P - (ε : ℝ) • E) := by
  have hZ := normalPointBlowup R g hg
  have ht := T.klt.1.1
  have hy := R.contraction.2.1
  have hEC : Cartier E := by
    intro x
    obtain ⟨A,hx,t,_,he⟩ := he x
    exact ⟨A.val,_,hx,he⟩
  obtain ⟨hE,hES⟩ := idealSupport hZ he
  have hP := pullRCartier g hy hZ R.nef.1 hr
  obtain ⟨V,r,f,hV,hf,hs,heq⟩ := pointModel R T g hg
  obtain ⟨m,hm,hS⟩ := T.rational
  obtain ⟨G,hG,hG0,hGS⟩ := liftEffective hV ht
    (show Function.Surjective (r.f ≫ T.b.f) from
      (Resolution.surjective T.b).comp (Resolution.surjective r)) hS (nsmul_nonneg T.effective m)
  obtain ⟨D,hD,hD0,hDS⟩ := liftEffective hV hZ hs hEC hE
  have hsame : support D = support G := by
    have heq' : support E = g.f ⁻¹' {R.z} := by
      rw [hES,Scheme.IdealSheafData.support_comap]
      change g.f ⁻¹' ((PointIdeal R).support : Set R.Y.S) = _
      rw [PointIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    rw [hDS,hGS,heq',supportNsmul hm]
    change (f ≫ g.f) ⁻¹' {R.z} = r.f ⁻¹' (T.b.f ⁻¹' support T.S)
    rw [heq,T.fibre]
    rfl
  obtain ⟨n,hn',hle⟩ := orderBound hG0 hsame.le
  let ε : ℚ := ((n : ℚ) * m * c)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hneg := realSub hP (realSmul (realCartier hEC) (ε : ℝ))
  have hp : ProjectiveOver (g.f ≫ R.v) := ⟨IsProjectiveMorphism.comp g.projective.1 R.projective.1,
    by rw [Category.assoc,R.projective.2,g.projective.2]⟩
  refine ⟨ε,hε,(nefCurveCriterion _ hp hZ _ hneg).mpr fun C hv => ?_⟩
  rw [degreeSub hZ C hP (realSmul (realCartier hEC) _),degree_smul hZ C (realCartier hEC)]
  by_cases hg' : C.Vertical g.f
  · have he' := hEA C hg'
    rw [degreePullConstant g hy hZ C hg' R.nef.1 hr]
    exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) he')
  obtain ⟨B,u,hu,hu',huC,_⟩ := Foundations.liftCurve (g.f ≫ R.v) f hf hs C hv
  have hnot : ¬ Set.range B.f ⊆ support G := by
    intro hh
    have hconstant (x : C.T.S) : g.f (C.f x) = R.z := by
      obtain ⟨w,rfl⟩ := hu' x
      have h := hh (Set.mem_range_self w)
      rw [← hsame,hDS,hES,Scheme.IdealSheafData.support_comap] at h
      change g.f (f (B.f w)) ∈ ((PointIdeal R).support : Set R.Y.S) at h
      rw [PointIdeal,Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
      change g.f ((u ≫ C.f) w) = R.z
      rw [huC]
      exact h
    exact hg' (fun x y => (hconstant x).trans (hconstant y).symm)
  have hbound := effectiveOrderDegree hV hD.2.1 hG.2.1 hsame.le hle B hnot
  have hT : (r.f ≫ T.b.f) ≫ T.T.toSpec = V.toSpec := by
    rw [Category.assoc,T.b.projective.2,r.projective.2]
  have hb : (B.f ≫ r.f ≫ T.b.f) ≫ T.T.toSpec = B.T.toSpec := by
    rw [Category.assoc,hT,B.overK]
  have hdeg := mapCartierDegree hV ht B hT hG
  rw [mapScale hV ht B hb (realOfQ T.rational)] at hdeg
  rw [mapCartierDegree hV hZ B hf.2 hD,hdeg,← huC] at hbound
  have := pointSubsingleton R.point
  have hval := nefMapBound hV ht B hb T.projective (fun _ _ => Subsingleton.elim _ _)
    T.nef.1 (realOfQ T.rational) hn
  have hcomp : mapDeg B (B.f ≫ r.f ≫ T.a.f ≫ R.b) R.P = mapDeg B (u ≫ C.f) P := by
    rw [← heq,← Category.assoc,← huC]
    exact (mapDegPull hV hZ hy B
      (by rw [huC,Category.assoc,hf.2,B.overK] : (u ≫ C.f) ≫ Z.toSpec = B.T.toSpec)
      R.nef.1 hr).symm
  rw [replacementDegree T hV r B,hcomp] at hval
  obtain ⟨d,e,hd,he',hd'⟩ := coverDegree (T := C.T) (R := B.T) u hu'
  have huh : u ≫ C.T.toSpec = B.T.toSpec := by
    rw [← C.overK,← Category.assoc,huC,Category.assoc,hf.2,B.overK]
  rw [mapDegCover hV hZ hZ B C C.overK huh hu' d e he' hd' (realCartier hEC)] at hbound
  rw [mapDegCover hV hZ hZ B C C.overK huh hu' d e he' hd' hP] at hval
  have hineq := hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  change (d : ℝ) * degree C E ≤ n * (m * (c * (d * degree C P))) at hineq
  apply sub_nonneg.mpr
  unfold ε
  push_cast
  apply (inv_mul_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  convert hineq using 1 <;> ring

end BCHM.Session4
end
end
