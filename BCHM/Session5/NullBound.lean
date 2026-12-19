module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.NullMovable
public import BCHM.Session5.DesRealOrder
public import BCHM.LimitSteps
import BCHM.Session2.DilutionRegular
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Absolute movability and bounds for the corrected traces. The choice of
twist is independent of the index, so the original error sequence has
finite limits even on vertical primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.NV
open Session1 Dimension.CurveTheory
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

/-- The same absolute correction pulls back to the trace model independently
of the positive part. In particular all error inequalities survive on
arbitrary higher models. -/
def IsCorrected {P : LimitProblem π ζ} (S : MovingSequence P) (i : ℕ)
    (a : Modification W X) (M : Divisor W) (R : TraceSystem (absoluteMap W)) : Prop :=
  ∃ (c : Modification R.Y (S.T i).φ.W) (N G : Divisor R.Y),
    R.a.f ≫ a.f = c.f ≫ (S.T i).φ.a.f ∧ R.P = G + N ∧
    PullsTo R.a M N ∧ PullsTo (chainMod c (S.T i).φ.b) ((S.T i).D + S.t i • (S.T i).H) G

theorem freeTraces {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hs : Function.Surjective π) (P : LimitProblem π ζ) (S : MovingSequence P)
    (a : Modification W X) (hw : Regular W) (T : ErrorTraces S a) :
    ∃ M : Divisor W, NumEq (a.f ≫ π) M 0 ∧
      ∀ i : ℕ, (∀ A : Divisor W, AbsAmple A →
        MovingSum (T.D + S.t i • T.H - T.N i + M + A)) ∧
        ∃ R : TraceSystem (absoluteMap W), R.T = T.D + S.t i • T.H - T.N i + M ∧
          IsCorrected S i a M R := by
  have hn := normalOfRegular hw
  have hu := projectiveImage P.projective hs P.totalProjective
  obtain ⟨G,hG,h⟩ := uniformTwistFree hp hr hs P S
  rw [NumEq,sub_zero] at hG
  obtain ⟨M,hM,hc,_⟩ := pullbackExists P.normal hn a G hG.1
  refine ⟨M,?_,fun i => ?_⟩
  · rw [NumEq,sub_zero]
    refine ⟨hc,fun C hC => ?_⟩
    rcases degreeAlong a P.normal hn (a.f ≫ π) π (𝟙 U.S) (Category.comp_id _) hG.1 hM C hC with
      h0 | ⟨E,he,hd⟩
    · exact h0
    exact hd.trans (hG.2 E he)
  obtain ⟨L,hL,hl,hfree,J,hJa,hJb⟩ := h i
  let φ := (S.T i).φ
  have hp' : IsHProjective φ.Y.toSpec := by
    rw [← φ.projective.2]
    exact IsProjectiveMorphism.comp φ.projective.1 hu
  obtain ⟨Y,b,c,R,hy,hbc,hR,ht⟩ := T.traced i
  obtain ⟨J',hJ',hJ,_⟩ := pullbackExists P.normal φ.normalW φ.a G hG.1
  have hJJ := equalPulls P.normal φ.normalW hG.1 hJa hJ'
  rw [← hJJ] at hJ
  obtain ⟨N,hN,_,_⟩ := pullbackExists φ.normalW hy c J hJ
  obtain ⟨N',hN',_,_⟩ := pullbackExists hn hy b M hc
  have hNN := equalPulls P.normal hy hG.1
    (pullbackComposite a b (chainMod c φ.a) hbc P.normal hn hy G M N' hG.1 hM hN')
    (pullbackComposite φ.a c (chainMod c φ.a) rfl P.normal φ.normalW hy G J N hG.1 hJa hN)
  rw [hNN] at hN'
  have hl' := pullbackComposite φ.b c (chainMod c φ.b) rfl φ.normal φ.normalW hy L J N hL hJb hN
  have hr' := properPull (chainMod c φ.b) hR
  have hpull := pullbackLinear (chainMod c φ.b) _ _ _ _ hr' hl' 1
  simp only [one_smul] at hpull
  have ht' : PushesTo b (R+N) (T.D + S.t i • T.H - T.N i + M) := by
    intro F E hE
    rw [Finsupp.add_apply,Finsupp.add_apply,ht F E hE,pullPush b hn hN' F E hE]
  refine ⟨fun A ha => movingOfTraceNef b (chainMod c φ.b) hw hy φ.normal hp' hl hpull ht' ha,?_⟩
  have hfree' := MovingPlace.pullSemiample (chainMod c φ.b) φ.normal hy hfree hl.1 hpull
  rw [show (chainMod c φ.b).f ≫ absoluteMap φ.Y = b.f ≫ absoluteMap W from
      (chainMod c φ.b).projective.2.trans b.projective.2.symm] at hfree'
  exact ⟨⟨Y,b,hy,R+N,_,hfree',ht'⟩,rfl,c,N,R,hbc,rfl,hN',hr'⟩

theorem correctedTraces {p : ℕ} [CharP k p] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hs : Function.Surjective π) (P : LimitProblem π ζ) (S : MovingSequence P)
    (a : Modification W X) (hw : Regular W) (T : ErrorTraces S a) :
    ∃ M : Divisor W, NumEq (a.f ≫ π) M 0 ∧
      ∀ (i : ℕ) (A : Divisor W), AbsAmple A →
        MovingSum (T.D + S.t i • T.H - T.N i + M + A) := by
  obtain ⟨M,hM,h⟩ := freeTraces hp hr hs P S a hw T
  exact ⟨M,hM,fun i => (h i).1⟩

theorem MovingSum.lower {T : Divisor W} (ht : MovingSum T) (Q : Prime W) :
    ∃ B, RLinEq B 0 ∧ 0 ≤ T + B := by
  obtain ⟨n,c,A,h,rfl⟩ := ht
  choose s hs hs' using fun i => (h i).2.2 Q
  choose E hE _ using fun i => principalExists (s i) (hs' i).1
  refine ⟨_,⟨n,c,E,fun i => ⟨s i,hE i⟩,sub_zero _⟩,fun P => ?_⟩
  rw [Finsupp.zero_apply,Finsupp.add_apply,Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  have hv := (unroundedSectionTest _ _ _ _ (hs' i).1).mp (hs i) P trivial
  rw [Nat.cast_one,one_mul,add_comm] at hv
  rw [Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,← mul_add,(hE i).2]
  exact mul_nonneg (h i).1 hv

theorem absoluteBound (P : LimitProblem π ζ) (S : MovingSequence P)
    (a : Modification W X) (hw : Regular W) (T : ErrorTraces S a) {M : Divisor W}
    (ht : ∀ (i : ℕ) (A : Divisor W), AbsAmple A →
        MovingSum (T.D + S.t i • T.H - T.N i + M + A))
    (Q : Prime W) : BddAbove (Set.range fun i => T.N i Q) := by
  have hn := normalOfRegular hw
  have hp : IsHProjective W.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 P.totalProjective
  have hproj := absoluteProjective hp
  obtain ⟨H,hH,_⟩ := effectiveAmple hn hproj
  have hA : AbsAmple H := ⟨point k,absoluteMap W,
    inferInstanceAs (IsIso (𝟙 _)),hproj,ampleOfCartier hH⟩
  let D := T.D + M + H + S.t 0 • (T.H ⊔ 0)
  obtain ⟨O,hO,hv,_⟩ := exists_isAffineOpen_mem_and_subset
    (Opens.mem_top (absoluteMap W Q.val))
  let V : (point k).S.affineOpens := ⟨O,hO⟩
  obtain ⟨G,A,hg,ha,hDA⟩ := generatedDominates hproj hw D V Q.val hv
  have hq : absoluteMap W Q.val = genericPoint (point k).S :=
    Subsingleton.elim (α := PrimeSpectrum k) _ _
  obtain ⟨C,hC⟩ := horizontalRealOrder hproj hn Q hq V hv hg
  refine ⟨G Q+C,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨B,hb,hAB⟩ := (ht i H hA).lower Q
  have hle (F : Prime W) (hf : absoluteMap W F.val ∈ V.val) :
      T.N i F ≤ G F + (A+B) F := by
    have h₂ : T.H F ≤ (T.H ⊔ 0) F := (le_sup_left : T.H ≤ T.H ⊔ 0) F
    have h₃ : 0 ≤ (T.H ⊔ 0) F := (le_sup_right : 0 ≤ T.H ⊔ 0) F
    have h₄ := mul_le_mul_of_nonneg_left h₂ (S.T i).pos.le
    have h₅ := mul_le_mul_of_nonneg_right (S.decreasing.antitone (Nat.zero_le i)) h₃
    have h₆ := hAB F
    have h₇ := hDA F hf
    simp only [D,Finsupp.zero_apply,Finsupp.add_apply,Finsupp.sub_apply,
      Finsupp.smul_apply,smul_eq_mul] at h₆ h₇ ⊢
    linarith
  exact (hle Q hv).trans (add_le_add_right
    (hC _ (principalAdd ha hb) (fun F hf => (T.eff i F).trans (hle F hf))) _)

end BCHM.NV
end
