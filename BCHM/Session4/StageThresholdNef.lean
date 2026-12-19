module

public import BCHM.Session4.StageThresholdRun
import BCHM.Session1.SystemsPush
public import BCHM.Session4.StageNegativeRelative
public import BCHM.Session4.StageFaceConnected
public import BCHM.Session4.StageRelativePull
import BCHM.Session4.Negativity
import BCHM.Session4.DirRestart

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {W X U : Variety k} {π : X.S ⟶ U.S}

theorem relativeLinFactor {Y : Variety k} (g : Y.S ⟶ X.S)
    {A D : Divisor Y} (hr : RelLinEq (g ≫ π) A D) : RelLinEq g A D := by
  obtain ⟨n,c,J,hJ,he⟩ := hr
  exact ⟨n,c,J,fun i => baseTwistFactor g π (hJ i),he⟩

/-- Pullbacks from the base have identical coefficients on the common graph. -/
theorem thresholdGraphWeight (w : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (φ : BirationalContraction w.f) (g : Modification φ.Y X)
    (hg : g.f = φ.ρ) {L : Divisor X} (hL : RCartier L)
    {M : Divisor W} {M' : Divisor φ.Y} (hM : PullsTo w L M) (hM' : PullsTo g L M') :
    TransformsTo φ M M' ∧ ∃ T, PullsTo φ.a M T ∧ PullsTo φ.b M' T := by
  have hcomp : φ.a.f ≫ w.f = φ.b.f ≫ g.f := hg.symm ▸ φ.overBase
  have hMr := pullRCartier w hx hw hL hM
  have hM'r := pullRCartier g hx φ.normal hL hM'
  obtain ⟨M₀,hM₀,_,_⟩ := pullbackExists hw φ.normalW φ.a M hMr
  obtain ⟨M₁,hM₁,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b M' hM'r
  let u := composeModification φ.a w
  let v := composeModification φ.b g
  have hu : PullsTo u L M₀ := pullbackComposite w φ.a u rfl hx hw φ.normalW
    L M M₀ hL hM hM₀
  have hv : PullsTo v L M₁ := pullbackComposite g φ.b v rfl hx φ.normal φ.normalW
    L M' M₁ hL hM' hM₁
  rw [← modificationEqOfMap u v hcomp] at hv
  have he := samePullback u hx φ.normalW hL hu hv
  have hM₁' : PullsTo φ.b M' M₀ := he.symm ▸ hM₁
  refine ⟨?_,M₀,hM₀,hM₁'⟩
  intro I E F hI hF
  exact ((hM₁'.pushesTo φ.normal φ.normalW) F I hF).symm.trans
    ((hM₀.pushesTo hw φ.normalW) E I hI)

private theorem negativeCancelWeight (φ : BirationalContraction π) (hx : IsNormal X.S)
    {D M : Divisor X} {D' M' : Divisor φ.Y} {T : Divisor φ.W}
    (hD : RCartier D) (hD' : RCartier D') (hM : PullsTo φ.a M T)
    (hM' : PullsTo φ.b M' T) (hn : Negative φ (M+D) (M'+D')) :
    Negative φ D D' := by
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx φ.normalW φ.a D hD
  obtain ⟨B,hB,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b D' hD'
  have hX : PullsTo φ.a (M+D) (T+A) := by
    simpa only [one_smul] using pullbackLinear φ.a _ _ _ _ hM hA 1
  have hY : PullsTo φ.b (M'+D') (T+B) := by
    simpa only [one_smul] using pullbackLinear φ.b _ _ _ _ hM' hB 1
  refine ⟨⟨hD',fun E => ?_⟩,fun E hE he => ?_⟩
  · obtain ⟨a,b,ha,hb,hle,he⟩ := hn.1.2 E
    rw [ha.unique (hX E) hx,hb.unique (hY E) φ.normal,Finsupp.add_apply,Finsupp.add_apply] at hle he
    exact ⟨A E,B E,hA E,hB E,(add_le_add_iff_left _).mp hle,
      fun h => (add_left_cancel (he h))⟩
  · obtain ⟨a,b,ha,hb,hlt⟩ := hn.2 E hE he
    rw [ha.unique (hX E) hx,hb.unique (hY E) φ.normal,Finsupp.add_apply,Finsupp.add_apply] at hlt
    exact ⟨A E,B E,hA E,hB E,(add_lt_add_iff_left _).mp hlt⟩

set_option maxHeartbeats 1600000 in
/-- On the nef endpoint the positive exceptional part vanishes. The
original strict comparison gives a comparison for the negative remainder. -/
theorem thresholdNefRemainder (w : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (hπ : ProjectiveOver π)
    (φ : BirationalContraction w.f) (g : Modification φ.Y X) (hg : g.f = φ.ρ)
    (hfac : QFactorial φ.Y) {L : Divisor X} (hL : QCartier L) {K B M P C : Divisor W}
    {J G : Divisor φ.Y} (b : ℝ) (hK : TransformsTo φ K J) (hG : TransformsTo φ B G)
    (hn : Nef g.f (J+G)) (hneg : Negative φ (K+B) (J+G))
    (hB : RCartier (K+B)) (hM : PullsTo w L M) (hP : 0 ≤ P)
    (hPpush : PushesTo w P 0) (hC : 0 ≤ C) (hPC : ∀ E, P E ≠ 0 → C E = 0)
    (hrel : RelLinEq (w.f ≫ π) (K+B) (b • M+P-C))
    (hPR : RCartier P) (hCR : RCartier C) :
    ∃ C' M' : Divisor φ.Y, 0 ≤ C' ∧ Nef g.f (-C') ∧ PullsTo g L M' ∧
      TransformsTo φ C C' ∧ RelLinEq (g.f ≫ π) (J+G) (b • M'-C') ∧
      Negative φ (P-C) (-C') ∧
      ∀ (I : Prime φ.W) (E : Prime W) (F : Prime φ.Y), φ.a.f I.val = E.val → φ.b.f I.val = F.val → P E = 0 := by
  have hcomp : φ.a.f ≫ w.f = φ.b.f ≫ g.f := hg.symm ▸ φ.overBase
  have hproj : ProjectiveOver (g.f ≫ π) := ⟨IsProjectiveMorphism.comp g.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,g.projective.2]⟩
  let ψ : BirationalContraction (w.f ≫ π) :=
    ⟨φ.Y,φ.normal,g.f ≫ π,hproj,φ.W,φ.normalW,φ.a,φ.b,
      by rw [← Category.assoc,hcomp,Category.assoc],φ.noExtraction⟩
  obtain ⟨C',hC',_⟩ := transformUnique hw φ C
  obtain ⟨P',hP',_⟩ := transformUnique hw φ P
  obtain ⟨M',hM',hM'r,_⟩ := pullbackExists hx φ.normal g L (qCartierReal hL)
  have hMr := pullRCartier w hx hw (qCartierReal hL) hM
  obtain ⟨hMt,T,hT,hT'⟩ := thresholdGraphWeight w hx hw φ g hg (qCartierReal hL) hM hM'
  have hAdj : TransformsTo ψ (K+B) (J+G) := by
    intro I E F hi hf
    simp only [Finsupp.add_apply,hK I E F hi hf,hG I E F hi hf]
  have hDiv : TransformsTo ψ (b • M+P-C) (b • M'+P'-C') := by
    intro I E F hi hf
    simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,
      hMt I E F hi hf,hP' I E F hi hf,hC' I E F hi hf]
  have hR := (transportRelation hw ψ hrel hAdj hDiv).1
  have hnPC : Nef g.f (P'-C') := by
    have h := nefOfEquivalent g.projective φ.normal hn (realCartierOfFactorial hfac _)
      (relativeLinFactor g.f hR)
    apply (nefCurveCriterion g.f g.projective φ.normal _ (realCartierOfFactorial hfac _)).mpr
    intro Z hZ
    have hdeg := (nefCurveCriterion g.f g.projective φ.normal _ h.1).mp h Z hZ
    rw [show b • M'+P'-C' = (P'-C')+b • M' by abel,
      linearDegree φ.normal Z _ _ _ (realCartierOfFactorial hfac _) hM'r,
      degreePullConstant g hx φ.normal Z hZ (qCartierReal hL) hM',mul_zero,add_zero] at hdeg
    exact hdeg
  have hP'push : PushesTo g P' 0 := by
    intro Q F hf
    obtain ⟨I,hI⟩ := (φ.b.primeOver φ.normal F).exists
    let E : Prime W := ⟨_,φ.noExtraction I (hI.symm ▸ F.property)⟩
    have he : w.f E.val = Q.val := by
      change (φ.a.f ≫ w.f) I.val = _
      rw [hcomp,Scheme.Hom.comp_apply,hI,hf]
    rw [hP' I E F rfl hI]
    exact hPpush Q E he
  have hC'0 := Directed.transform_nonneg φ hC' hC
  have hnon := nefNonpositive g hx φ.normal hnPC (fun Q F hf => by
    rw [Finsupp.sub_apply,hP'push Q F hf,Finsupp.zero_apply,zero_sub]
    exact neg_nonpos.mpr (hC'0 F))
  have hP'0 : P' = 0 := by
    ext F
    by_contra hne
    obtain ⟨I,E,hI,hF⟩ := Bounded.Marked.lifted φ F
    have he : C' F = 0 := by
      rw [hC' I E F hI hF]
      exact hPC E (by rwa [← hP' I E F hI hF])
    have hp := hnon F
    rw [Finsupp.sub_apply,he,sub_zero] at hp
    exact hne (le_antisymm hp (Directed.transform_nonneg φ hP' hP F))
  rw [hP'0,zero_sub] at hnPC
  have hR' : RelLinEq (g.f ≫ π) (J+G) (b • M'-C') := by simpa [hP'0] using hR
  have hn' : Negative ψ (b • M+P-C) (b • M'-C') :=
    negativeOfRelLinTransport ψ hw hB
      (realSub (realAdd (realSmul hMr b) hPR) hCR) (realCartierOfFactorial hfac _)
      hAdj (by simpa [hP'0] using hDiv) hrel hneg
  have hn'' : Negative φ (b • M+(P-C)) (b • M'+(-C')) := by
    have he₁ : b • M+P-C = b • M+(P-C) := by abel
    have he₂ : b • M'-C' = b • M'+(-C') := sub_eq_add_neg _ _
    rw [he₁,he₂] at hn'
    exact hn'
  exact ⟨C',M',hC'0,hnPC,hM',hC',hR',negativeCancelWeight φ hw
    (realSub hPR hCR) (realCartierOfFactorial hfac _) (pullsSmul φ.a hT b)
    (pullsSmul φ.b hT' b) hn'',fun I E F he hf => by
      rw [← hP' I E F he hf,hP'0,Finsupp.zero_apply]⟩

end BCHM.BPF
end
