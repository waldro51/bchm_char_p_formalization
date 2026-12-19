module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExRestoreEndpoint
import BCHM.Session4.ExAmpleAvoid
import BCHM.Session4.ExGraph
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirRestart
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}

/-- A strict nef model of the raised boundary, with losses measured in
the original effective representative. -/
structure RaisedModel (start : Stage U) (M : Divisor start.X) where
  upper : ℝ
  nonneg : 0 ≤ upper
  bound : upper ≤ 1
  φ : BirationalContraction start.π
  fac : QFactorial φ.Y
  K : Divisor φ.Y
  B : Divisor φ.Y
  dlt : Dlt K B
  hK : TransformsTo φ start.K K
  hB : TransformsTo φ (start.B+upper • start.C) B
  nef : Nef φ.ρ (K+B)
  strict : Negative φ (start.D+upper • start.C) (K+B)
  loss : ∀ E P, φ.a.f E.val = P.val → Exceptional φ.b E → 0 < M P

private theorem transformedFraction {start : Stage U} (φ : BirationalContraction start.π)
    {A B : Divisor start.X} {A' B' : Divisor φ.Y}
    (hA : TransformsTo φ A A') (hB : TransformsTo φ B B') (h : A ≤ Fraction B) :
    A' ≤ Fraction B' := by
  intro Q
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  let P : Prime start.X := ⟨_,φ.noExtraction E (hE.symm ▸ Q.property)⟩
  rw [hA E P Q rfl hE,Fraction,Finsupp.filter_apply,hB E P Q rfl hE]
  simpa only [Fraction,Finsupp.filter_apply] using h P

private theorem raisedGraphAtEndpoint {start : Stage U} {M : Divisor start.X}
    (S : RaisedModel start M) (E J : Divisor S.φ.W)
    (hE : GraphDifference S.φ start.D E) (hJ : GraphDifference S.φ start.C J) :
    ∃ A₀ B₀, PullsTo S.φ.a (start.D+S.upper • start.C) A₀ ∧
      PullsTo S.φ.b (S.K+S.B) B₀ ∧ B₀ ≤ A₀ ∧ StrictOnLost S.φ (E+S.upper • J) := by
  obtain ⟨G,A₀,B₀,hG,hA₀,hB₀,hEq⟩ := graphAffine S.φ start.D start.C E J hE hJ S.upper
  have hDTr : TransformsTo S.φ (start.D+S.upper • start.C) (S.K+S.B) := by
    intro E P Q hP hQ
    have hB := S.hB E P Q hP hQ
    simp only [Finsupp.add_apply] at hB
    simp only [Stage.D,Finsupp.add_apply,S.hK E P Q hP hQ,hB,add_assoc]
  have hGe := (transformUnique start.pair.1.2.1.1 S.φ (start.D+S.upper • start.C)).unique hG hDTr
  rw [hGe] at hB₀
  refine ⟨A₀,B₀,hA₀,hB₀,?_,?_⟩
  · intro Q
    obtain ⟨a,b,ha,hb,hle,_⟩ := S.strict.1.2 Q
    simpa only [← (hA₀ Q).unique ha start.pair.1.2.1.1,
      ← (hB₀ Q).unique hb S.φ.normal] using hle
  · intro Q hQ
    obtain ⟨a,b,ha,hb,hlt⟩ := S.strict.2 Q (Classical.not_not.mp hQ.1) hQ.2
    rw [hEq,Finsupp.sub_apply]
    simpa only [← (hA₀ Q).unique ha start.pair.1.2.1.1,
      ← (hB₀ Q).unique hb S.φ.normal] using sub_pos.mpr hlt

set_option maxHeartbeats 2000000 in
private theorem openRestartPhase {start : Stage U} {M F : Divisor start.X}
    (S : RaisedModel start M) (hPos : 0 < S.upper)
    (hC : 0 ≤ start.C) (hCtl : ∃ δ : ℝ, 0 < δ ∧ δ • start.C ≤ Fraction start.B)
    {A : Divisor start.X} (hA : 0 ≤ A) (hAq : QCartier A) (hAa : Ample start.π A)
    (hAf₀ : A ≤ Fraction start.B) (hAf : A ≤ Fraction (start.B+S.upper • start.C))
    (hOrigDlt : Dlt start.K (start.B+S.upper • start.C)) :
    ∃ initial : RestartPhaseState start M F S.upper,
      (0 ≤ initial.C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • initial.C ≤ Fraction initial.B) ∧
      Restart initial.stage initial.upper := by
  have hx := start.pair.1.2.1.1
  have hf := realCartierOfFactorial start.fac
  have hF := realCartierOfFactorial S.fac
  obtain ⟨C,hCt,_⟩ := transformUnique hx S.φ start.C
  let B := S.B-S.upper • C
  have hBe : B+S.upper • C = S.B := by simp [B]
  have hBt : TransformsTo S.φ start.B B := by
    intro E P Q hP hQ
    have hB := S.hB E P Q hP hQ
    simp only [B,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,hB,hCt E P Q hP hQ,
      add_sub_cancel_right]
  have hScaled (t : ℝ) : TransformsTo S.φ (start.B+t • start.C) (B+t • C) := by
    intro E P Q hP hQ
    simp only [Finsupp.add_apply,Finsupp.smul_apply,hBt E P Q hP hQ,hCt E P Q hP hQ]
  have hC₀ := Directed.transform_nonneg S.φ hCt hC
  have hBound (t : ℝ) (ht : t ≤ S.upper) : B+t • C ≤ S.B := by
    rw [← hBe]
    exact add_le_add_right (smul_le_smul_of_nonneg_right ht hC₀) B
  have hLower (t : ℝ) (ht : t ∈ Set.Ico 0 S.upper) : Dlt S.K (B+t • C) :=
    Directed.dlt_lower S.dlt (hF _) (Directed.transform_nonneg S.φ (hScaled t)
      (add_nonneg start.pair.1.1 (smul_nonneg ht.1 hC))) (hBound t ht.2.le)
  obtain ⟨E,hE⟩ := graphDifferenceExists hx S.φ S.fac start.D (hf _)
  obtain ⟨J,hJ⟩ := graphDifferenceExists hx S.φ S.fac start.C (hf _)
  have hUpperNef : Nef S.φ.ρ (S.K+B+S.upper • C) := by
    rw [add_assoc,hBe]
    exact S.nef
  have hUpperLc : LC S.K (B+S.upper • C) := by simpa only [hBe] using S.dlt.1
  obtain ⟨A₀,B₀,hA₀,hB₀,hle,hStrict⟩ := raisedGraphAtEndpoint S E J hE hJ
  obtain ⟨v,hv,hNear⟩ := strictOnLostBefore S.φ E J S.upper hPos hStrict
  let T : RestartPhaseState start M F S.upper := ⟨S.φ,S.fac,S.K,B,C,S.hK,hBt,hCt,S.loss,
    S.upper,hPos,le_rfl,hLower,hUpperLc,hUpperNef,E,J,hE,hJ,⟨v,hv,fun x hx => hNear x ⟨hx.1,hx.2.le⟩⟩⟩
  obtain ⟨δ,hδ,hδC⟩ := hCtl
  have hCtl' : δ • C ≤ Fraction B := by
    apply transformedFraction S.φ _ hBt hδC
    intro E P Q hP hQ
    simp only [Finsupp.smul_apply,hCt E P Q hP hQ]
  obtain ⟨A',hAt,_⟩ := transformUnique hx S.φ A
  have hAf₀' := transformedFraction S.φ hAt hBt hAf₀
  have hB₀' : PullsTo S.φ.b (S.K+B+S.upper • C) B₀ := by rwa [add_assoc,hBe]
  have hB' : TransformsTo S.φ (start.B+S.upper • start.C) (B+S.upper • C) := by
    simpa only [hBe] using S.hB
  have hPair : Dlt S.K B := by
    simpa only [zero_smul,add_zero] using hLower 0 ⟨le_rfl,hPos⟩
  have hSourcePull : PullsTo S.φ.a (start.K+(start.B+S.upper • start.C)) A₀ := by
    simpa only [Stage.D,add_assoc] using hA₀
  refine ⟨T,⟨hC₀,δ,hδ,hCtl'⟩,?_⟩
  change Restart (⟨S.φ.Y,S.φ.ρ,S.φ.projective,S.fac,S.K,B,C,hPair⟩ : Stage U) S.upper
  exact restartFromComparison S.φ start.proj start.fac S.fac start.K (start.B+S.upper • start.C) A
    hOrigDlt S.K B C A' hPair S.upper S.hK hB' A₀ B₀ hSourcePull hB₀' hle hA hAq hAa
    hAf hAt hAf₀'

set_option maxHeartbeats 800000 in
/-- The support of the scaling divisor is finite. Each given source
prime can therefore undergo at most one strict-to-zero restoration. -/
theorem finishRaisedModels {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) {start : Stage U}
    (hr : InScope p start.X) (M F A : Divisor start.X) (r : ℝ) (hR : 0 < r)
    (hM : 0 ≤ M) (hNum : NumEq start.π start.D M) (hF : 0 ≤ F)
    (hRel : NumEq start.π (r • start.D) (start.C+F))
    (hFloor : ∀ P, F P ≠ 0 → start.B P = 1)
    (hC : 0 ≤ start.C) (hCtl : ∃ δ : ℝ, 0 < δ ∧ δ • start.C ≤ Fraction start.B)
    (hA : 0 ≤ A) (hAq : QCartier A) (hAa : Ample start.π A)
    (hAf : ∀ t : ℝ, t ∈ Set.Icc 0 1 → A ≤ Fraction (start.B+t • start.C))
    (hOrigDlt : ∀ t : ℝ, t ∈ Set.Icc 0 1 → Dlt start.K (start.B+t • start.C))
    (hCoeff : ∀ t : ℝ, t ∈ Set.Ico 0 1 → ∀ P, start.C P ≠ 0 →
      0 < (start.B+t • start.C) P ∧ (start.B+t • start.C) P < 1)
    (hFlip : FloorFlipInput (p := p) U) (initial : RaisedModel start M) :
    ∃ φ : BirationalContraction start.π, StrictDlt φ start.K start.B M := by
  by_contra hNo
  let terminal (S : RaisedModel start M) : Prop := S.upper = 0
  have hNot (S : RaisedModel start M) : ¬ terminal S := by
    intro he
    change S.upper = 0 at he
    have hB : TransformsTo S.φ start.B S.B := by simpa only [he,zero_smul,add_zero] using S.hB
    have hNeg : Negative S.φ start.D (S.K+S.B) := by
      simpa only [he,zero_smul,add_zero] using S.strict
    exact hNo ⟨S.φ,S.fac,S.K,S.B,S.dlt,S.hK,hB,S.nef,hNeg,S.loss⟩
  have next (S : RaisedModel start M) (_ : ¬ terminal S) :
      ∃ (T : RaisedModel start M) (t : ℝ) (P : Prime start.X),
        T.upper < t ∧ t < S.upper ∧ P ∈ start.C.support ∧
        Avoidable start.π (start.D+T.upper • start.C) A P ∧
        ¬ Avoidable start.π (start.D+t • start.C) A P := by
    have hPos : 0 < S.upper := S.nonneg.lt_of_ne (fun he => hNot S he.symm)
    have hAf₀ : A ≤ Fraction start.B := by
      simpa only [zero_smul,add_zero] using hAf 0 ⟨le_rfl,zero_le_one⟩
    obtain ⟨initial,hCtl',hStart⟩ := openRestartPhase (start := start) (F := F) S hPos hC hCtl hA hAq hAa
      hAf₀ (hAf S.upper ⟨S.nonneg,S.bound⟩)
      (hOrigDlt S.upper ⟨S.nonneg,S.bound⟩)
    have hdim : topologicalKrullDim initial.stage.X.S = topologicalKrullDim start.X.S :=
      (dimensionOfModification initial.φ.b).symm.trans (dimensionOfModification initial.φ.a)
    have hr' : InScope p initial.stage.X := ⟨hr.1,by rw [hdim]; exact hr.2⟩
    rcases finiteRestartPhase hp hr hR hM hNum hF hRel hFloor hC hFlip initial hr' hCtl' hStart with
      hDone | ⟨T,w,hw,x,hx,hnw,hnx,he,hle,J,hJ,hJzero⟩
    · exact (hNo hDone).elim
    · have hTop : x < S.upper := hx.2.trans_le T.bound
      have hw' : w ∈ Set.Ico 0 1 := ⟨hw.1,(hx.1.trans hTop).trans_le S.bound⟩
      obtain ⟨φ,L,G,C,hFac,hDlt,hL,hG,_,hNef,hNeg,hLoss⟩ :=
        restoreMarkedEndpoint hp hr hC T hw hx.1 hnw he hle (hCoeff w hw')
      let T' : RaisedModel start M :=
        ⟨w,hw.1,hw'.2.le,φ,hFac,L,G,hDlt,hL,hG,hNef,hNeg,hLoss⟩
      let P : Prime start.X := ⟨_,Classical.not_not.mp hJ.1⟩
      have hP := restoredPrimeAtGraphZero T.φ start.pair.1.2.1.1 T.fac start.C
        (realCartierOfFactorial start.fac _) T.graphC hC hx.1 J P rfl hJzero (hle J hJ)
      have hNefW : NefOn T.φ (start.D+w • start.C) := ⟨_,T.transformsScaled w,hnw⟩
      have hEffW := nonnegativeScaledGraph T w hnw he
      have hEffX := nonnegativeScaledGraph T x hnx (fun E hE => (hle E hE).le)
      have hAvoid := avoidsOfZeroCoefficient start.proj start.pair.1.2.1.1 start.fac T.φ T.fac
        (start.D+w • start.C) A hAa _ (T.graphScaled w) hEffW hNefW P J rfl hJzero
      have hKeep : ¬ Avoidable start.π (start.D+x • start.C) A P := fun ha =>
        (hle J hJ).ne' (avoidableCoefficient start.proj start.pair.1.2.1.1 start.fac T.φ T.fac
          (start.D+x • start.C) A _ (T.graphScaled x) hEffX P J rfl ha)
      exact ⟨T',x,P,hx.1,hTop,hP,hAvoid,hKeep⟩
  obtain ⟨S,hS⟩ := terminalOfRestarts start.proj start.D start.C A (fun S : RaisedModel start M =>
    S.upper) terminal initial next
  exact hNot S hS

end BCHM.Session4
end
end
