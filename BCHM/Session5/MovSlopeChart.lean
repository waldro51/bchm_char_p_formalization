module

public import BCHM.Session4.StageRestrict
public import BCHM.Session5.MovBases
public import BCHM.Session5.Raise
public import BCHM.Session5.SteinBase
import BCHM.Session1.FrameRelations
import BCHM.Session2.ResolutionLocus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Comparing two polarizations on one graph over the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Y Z W U R : Variety k} {π : X.S ⟶ U.S}
variable {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
variable {s t : ℝ} {S : PositivePart P s} {T : PositivePart P t}
variable {G G' : Polarized ζ} {a : Modification W X}

theorem liftContraction (Q : MapGraph ζ) (hw : IsNormal W.S) (r : W.S ⟶ Q.W.S)
    (hd : Contraction (r ≫ Q.a.f)) : Contraction r := by
  have := Q.a.projective.1.isSeparated
  have hr : ProjectiveOver r := ⟨IsProjectiveMorphism.of_comp _ Q.a.f hd.1.1,
    by rw [← Q.a.projective.2,← Category.assoc,hd.1.2]⟩
  obtain ⟨Y,f,g,hf,hg,hfg,he⟩ := Applications.projectiveStein r hr hw
  have hp : ProjectiveOver (g ≫ Q.a.f) :=
    ⟨IsProjectiveMorphism.comp hg.1 Q.a.projective.1,
      by rw [Category.assoc,Q.a.projective.2,hg.2]⟩
  obtain ⟨O,hO,hiso⟩ := Resolution.iso_generic Q.a
  obtain ⟨x,hx⟩ := Resolution.surjective Q.a (genericPoint Z.S)
  have hs : ((g ≫ Q.a.f) ⁻¹' {genericPoint Z.S}).Finite := by
    refine (g.finite_preimage_singleton x).subset fun y hy => ?_
    exact graphPointUnique Q O (by rwa [hx]) ((show Q.a.f (g y) = _ from hy).trans hx.symm)
  obtain ⟨b,hb⟩ := birationalOfFiniteFibre hd f hf hp (by rw [← Category.assoc,he]) _ hs
  obtain ⟨c,hc⟩ := graphModification Q b g hb.symm
  rw [← he,← hc]
  exact contractionComp hf (contractionOfModification c Q.normal)

namespace ComparisonStage

theorem contraction (hw : IsNormal W.S) (A : ComparisonStage T G a) :
    Contraction A.r := by
  apply liftContraction G.toMapGraph hw
  rw [A.source]
  exact contractionComp (contractionOfModification a P.normal) P.contraction

theorem coincidentVertical (A : ComparisonStage T G a) (B : ComparisonStage S G' a) :
    ∃ O : W.S.Opens, (O : Set W.S).Nonempty ∧
      ∀ C : Curve W, C.f (genericPoint C.T.S) ∈ O → (C.Vertical A.r ↔ C.Vertical B.r) := by
  obtain ⟨V,hV,hv⟩ := Resolution.iso_generic G.a
  obtain ⟨L,hL,hl⟩ := Resolution.iso_generic G'.a
  let d := a.f ≫ P.f
  have hs : Function.Surjective d := P.contraction.2.2.1.comp (Resolution.surjective a)
  obtain ⟨x,hx⟩ := hs (genericPoint Z.S)
  refine ⟨d ⁻¹ᵁ (V ⊓ L),⟨x,show d x ∈ V ⊓ L from hx.symm ▸ And.intro hV hL⟩,?_⟩
  intro C hC
  let η := genericPoint C.T.S
  have h₁ : A.r ≫ G.a.f = d := A.source
  have h₂ : B.r ≫ G'.a.f = d := B.source
  have h (M : MapGraph ζ) (r : W.S ⟶ M.W.S) (hr : r ≫ M.a.f = d)
      (O : Z.S.Opens) [IsIso (M.a.f ∣_ O)] (ho : d (C.f η) ∈ O) :
      C.Vertical r ↔ C.Vertical d := by
    constructor
    · intro hc u v
      rw [← hr]
      exact congrArg M.a.f (hc u v)
    intro hc
    have he (y : C.T.S) : r (C.f y) = r (C.f η) := by
      apply graphPointUnique M O
      · rw [← Scheme.Hom.comp_apply,hr]
        exact ho
      · change (r ≫ M.a.f) (C.f y) = (r ≫ M.a.f) (C.f η)
        rw [hr]
        exact hc y η
    exact fun u v => (he u).trans (he v).symm
  exact (h G.toMapGraph A.r h₁ V hC.1).trans (h G'.toMapGraph B.r h₂ L hC.2).symm

theorem common [IsAlgClosed k] (hw : IsNormal W.S)
    (A : ComparisonStage T G a) (B : ComparisonStage S G' a) :
    ∃ (R : Variety k) (p : Modification R G.W) (q : Modification R G'.W)
      (h : W.S ⟶ R.S), Contraction h ∧ h ≫ p.f = A.r ∧ h ≫ q.f = B.r ∧
        p.f ≫ G.a.f = q.f ≫ G'.a.f := by
  obtain ⟨O,ho,h⟩ := A.coincidentVertical B
  exact commonContractions G.a.projective G'.a.projective A.r B.r (A.contraction hw)
    (B.contraction hw) hw (A.source.trans B.source.symm) O ho h

theorem pullsFromGraph (hw : IsNormal W.S) (A : ComparisonStage T G a)
    (p : Modification R G.W) {h : W.S ⟶ R.S} (hc : Contraction h)
    (hp : h ≫ p.f = A.r) :
    ∃ (D : Divisor R) (D' : Divisor W), ProperRestriction (p.f ≫ G.b) G.L D ∧
      ProperRestriction h D D' ∧ A.part-D' ∈ principalSpace W := by
  have heq : h ≫ (p.f ≫ G.b) ≫ A.j.hom = A.b.f ≫ T.g := by
    rw [Category.assoc,← Category.assoc h,hp,A.target]
  have hs : Function.Surjective (p.f ≫ G.b) := by
    intro y
    obtain ⟨z,hz⟩ := T.stein.2.2.1 (A.j.hom y)
    obtain ⟨w,hw⟩ := Resolution.surjective A.b z
    refine ⟨h w,A.j.hom.homeomorph.injective ?_⟩
    change (h ≫ (p.f ≫ G.b) ≫ A.j.hom) w = A.j.hom y
    rw [heq,Scheme.Hom.comp_apply,hw,hz]
  have hu : Function.Surjective A.j.hom := A.j.hom.homeomorph.surjective
  obtain ⟨L,hL,hL'⟩ := properExists hu T.stein.2.1 (ampleReal T.ample)
  obtain ⟨D,hD,hpD⟩ := properExists hs G.normalY (ampleReal G.ample)
  obtain ⟨D',_,hpD'⟩ := properExists hc.2.2.1 hc.2.1 hD
  obtain ⟨E,hE,hpE⟩ := properExists hs G.normalY hL
  obtain ⟨E',_,hpE'⟩ := properExists hc.2.2.1 hc.2.1 hE
  have hJ := principalActual hs G.normalY (properSub hpD hpE)
    (principalDifference hu T.stein.2.1 A.frame hL')
  have hJ' := principalActual hc.2.2.1 hc.2.1 (properSub hpD' hpE') hJ
  have h₁ := properComposition hu hs T.stein.2.1 G.normalY hL' hpE
  have hs' : Function.Surjective ((p.f ≫ G.b) ≫ A.j.hom) := hu.comp hs
  have h₂ := properComposition hs' hc.2.2.1 T.stein.2.1 hc.2.1 h₁ hpE'
  rw [heq] at h₂
  have h₃ := framedPullback A.b hw T.stein T.φ.normal T.pull T.neg.1.1
    (pullbackLinear A.b _ _ _ _ A.pulls.1 A.pulls.2 t) h₂
  refine ⟨D,D',hpD,hpD',?_⟩
  change A.part-E' ∈ principalSpace W at h₃
  simpa only [sub_sub_sub_cancel_right] using (principalSpace W).sub_mem h₃ hJ'

end ComparisonStage
end BCHM.NV
end

/-! The lower secant comparison descends to the base after a real
principal adjustment. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X Y Z W U R : Variety k} {π : X.S ⟶ U.S}
variable {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}

structure SlopeChart (G G' : Polarized ζ) (A : Divisor Z) (δ : ℝ) where
  R : Variety k
  normal : IsNormal R.S
  p : Modification R G.W
  q : Modification R G'.W
  eq : p.f ≫ G.a.f = q.f ≫ G'.a.f
  H : Divisor R
  E : Divisor R
  D : Divisor R
  K : Divisor R
  pulls : ProperRestriction (p.f ≫ G.a.f) A H
  earlier : ProperRestriction (p.f ≫ G.b) G.L E
  later : ProperRestriction (q.f ≫ G'.b) G'.L D
  principal : K ∈ principalSpace R
  lower : 0 ≤ E-(D+δ • H)+K

theorem slopeChart [IsAlgClosed k] (M : MovingSequence P) {i j : ℕ} (hlt : M.t j < M.t i) :
    Nonempty (SlopeChart (M.G i) (M.G j) P.A (M.t i-M.t j)) := by
  let δ := M.t i - M.t j
  obtain ⟨W,a,hw,⟨A⟩,⟨B⟩,-⟩ := ComparisonStage.triple M i j j
  obtain ⟨R,p,q,h,hc,hp,hq,he⟩ := ComparisonStage.common hw A B
  obtain ⟨E,E',hE,hE',h₁⟩ := ComparisonStage.pullsFromGraph hw A p hc hp
  obtain ⟨D,D',hD,hD',h₂⟩ := ComparisonStage.pullsFromGraph hw B q hc hq
  let b := chainMod p (M.G i).a
  have hbase : h ≫ b.f = a.f ≫ P.f := by
    change h ≫ p.f ≫ (M.G i).a.f = _
    rw [← Category.assoc,hp,A.source]
  obtain ⟨H,hH,hpH⟩ := properExists (Resolution.surjective b) P.contraction.2.1 (realCartier P.ample.1)
  obtain ⟨H',_,hH'⟩ := properExists hc.2.2.1 hc.2.1 hH
  have hpH' := properComposition (Resolution.surjective b) hc.2.2.1 P.contraction.2.1 hc.2.1 hpH hH'
  rw [hbase] at hpH'
  obtain ⟨F,hF,-⟩ := pullbackExists P.normal hw a P.H P.nefH.1
  have h₃ := framedPullback a hw P.contraction P.normal P.pullH P.nefH.1 hF hpH'
  have hFA := polarizationComparison P (M.T i) a A.b hw A.c A.over hF A.pulls.2
  have hsec := (secantInequalities (M.T j).pos hlt (ComparisonStage.bound hw B A)
    (ComparisonStage.bound hw A B)).2.1
  have hf : B.part + δ • F ≤ A.part :=
    (add_le_add_right (smul_le_smul_of_nonneg_left hFA (sub_nonneg.mpr hlt.le)) _).trans hsec
  let J := (A.part-E') - ((B.part-D')+δ • (F-H'))
  have hJ : J ∈ principalSpace W := (principalSpace W).sub_mem h₁
    ((principalSpace W).add_mem h₂ ((principalSpace W).smul_mem _ h₃))
  have hl : 0 ≤ E'-(D'+δ • H')+J := by
    rw [show E'-(D'+δ • H')+J = A.part-(B.part+δ • F) from by unfold J; rw [smul_sub]; abel]
    exact sub_nonneg.mpr hf
  have hh := properSub hE' (properLinear hD' hH' δ)
  have hhor (Q : Prime W) (hQ : h Q.val = genericPoint R.S) : 0 ≤ J Q := by
    have hz := properHorizontal hc.2.2.1 hh Q hQ
    simpa only [Finsupp.zero_apply,Finsupp.add_apply,hz,zero_add] using (hl Q)
  obtain ⟨K,hK,hK'⟩ := principalDescends hc hw hJ hhor
  exact ⟨⟨R,hc.2.1,p,q,he,H,E,D,K,hpH,hE,hD,hK,
    properReflects hc.2.2.1 hc.2.1 hw (properAdd hh hK') hl⟩⟩

end BCHM.NV
end

/-! Effectivity on a subvariety meeting the complement of the support.
No generic dominance is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingJet
open Session1
variable {k : Type u} [Field k] {X Y U W : Variety k} {f : Y.S ⟶ X.S}

theorem scaleRestriction {D : Divisor X} {E : Divisor Y}
    (h : Restricts f D E) (a : ℝ) : Restricts f (a • D) (a • E) := by
  obtain ⟨m,c,A,B,hh,rfl,rfl⟩ := h
  exact ⟨m,fun i => a*c i,A,B,hh,by simp only [Finset.smul_sum,smul_smul],
    by simp only [Finset.smul_sum,smul_smul]⟩

theorem effectiveOnOpen (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} (hd : RCartier D) (he : 0 ≤ D)
    (hg : f (genericPoint Y.S) ∉ support D) :
    ∃ B : Divisor Y, Restricts f D B ∧ 0 ≤ B := by
  obtain ⟨m,c,A,hA,hD⟩ := hd
  let P : Set (Fin m → ℝ) := {x | ∃ B : Divisor Y, Restricts f (∑ i, x i • A i) B ∧ 0 ≤ B}
  have hp : Convex ℝ P := by
    rintro x ⟨B,hB,heB⟩ y ⟨C,hC,heC⟩ a b ha hb _
    change ∃ G : Divisor Y, Restricts f (∑ i, (a*x i + b*y i) • A i) G ∧ 0 ≤ G
    simp only [add_smul,Finset.sum_add_distrib,← smul_smul,← Finset.smul_sum]
    exact ⟨_,restrictLinear (scaleRestriction hB a) hC b,
      add_nonneg (smul_nonneg ha heB) (smul_nonneg hb heC)⟩
  rw [hD]
  change c ∈ P
  rw [← hp.convexHull_eq]
  apply Session5.rationalHull c (D.support.image D)
  intro φ _ hφ hr
  obtain ⟨N,l,hN,hl⟩ := rationalRealMultiple _ hr
  let G := ∑ i, φ (c i) • A i
  have hG (Q : Prime X) : G Q = φ (D Q) := by
    unfold G
    rw [hD,Finsupp.finsetSum_apply,Finsupp.finsetSum_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨n,hn⟩ := coeff_integer (hA i) Q
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hn,smul_eq_mul,smul_eq_mul,
      mul_comm (c i),← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_comm]
  have hc : Cartier ((N : ℝ) • G) := by
    have e : (N : ℝ) • G = ∑ i, l i • A i := by
      unfold G
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul,hl,Int.cast_smul_eq_zsmul]
    rw [e]
    exact Comparison.cartierSum _ _ fun i => Comparison.cartierInt (hA i) _
  have hpos : 0 ≤ (N : ℝ) • G := by
    apply smul_nonneg (Nat.cast_nonneg _)
    intro Q
    change 0 ≤ G Q
    rw [hG]
    by_cases hz : D Q = 0
    · rw [hz,map_zero]
    exact (hφ _ (Finset.mem_image_of_mem D (Finsupp.mem_support_iff.mpr hz))
      (lt_of_le_of_ne (he Q) (Ne.symm hz))).le
  have havoid : f (genericPoint Y.S) ∉ support ((N : ℝ) • G) := by
    simp only [support,Set.mem_iUnion] at *
    rintro ⟨Q,hQ,hQ'⟩
    apply hg
    refine ⟨Q,Finsupp.mem_support_iff.mpr (fun hz => ?_),hQ'⟩
    exact (Finsupp.mem_support_iff.mp hQ) (by rw [Finsupp.smul_apply,hG,hz,map_zero,smul_zero])
  obtain ⟨E,hE,heE,_⟩ := BPF.restrictEffectiveCartier hy hx hc hpos havoid
  have hr' : Restricts f ((N : ℝ) • G) E :=
    ⟨1,fun _ => 1,fun _ => _,fun _ => E,fun _ => hE,by simp,by simp⟩
  have h' := scaleRestriction hr' (N : ℝ)⁻¹
  rw [inv_smul_smul₀ (by positivity : (N : ℝ) ≠ 0)] at h'
  exact ⟨_,h',smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) heE⟩

theorem principalDegree [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hf : f ≫ X.toSpec = Y.toSpec) {K : Divisor X} (hk : K ∈ principalSpace X)
    (C : Curve Y) : mapDeg C (C.f ≫ f) K = 0 := by
  obtain ⟨r,c,A,hA,hK⟩ := (show RLinEq K 0 from hk)
  rw [sub_zero] at hK
  have h (i) := principalCartier (hA i).choose_spec
  by_cases he : ∃ x y, (C.f ≫ f) x ≠ (C.f ≫ f) y
  · let B : Curve X := { C with f := C.f ≫ f, overK := by rw [Category.assoc,hf,C.overK], nonconstant := he }
    change degree B K = 0
    rw [hK,degree_sum hx B _ _ (fun i => realSmul (realCartier (h i)) _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [degree_smul hx B (realCartier (h i)),BPF.degreePrincipal hx B (hA i).choose_spec,mul_zero]
  push Not at he
  exact mapDegVertical hy C he ⟨r,c,A,h,hK⟩

end BCHM.NV.MovingJet
end
