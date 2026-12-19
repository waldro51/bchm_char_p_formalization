module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExRestartRun
import BCHM.Session4.ExRestartNumerical
import BCHM.Session4.ExDiscrepancyComparison
import BCHM.Session4.ExWallInterval
public import BCHM.Session4.ExStrictGraph
public import BCHM.Session4.ExRayWall
import BCHM.Session4.ExGraph
import BCHM.Session4.DirRestart

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}

structure RestartPhaseState (start : Stage U) (M F : Divisor start.X) (v₀ : ℝ) where
  φ : BirationalContraction start.π
  fac : QFactorial φ.Y
  K : Divisor φ.Y
  B : Divisor φ.Y
  C : Divisor φ.Y
  K_tr : TransformsTo φ start.K K
  B_tr : TransformsTo φ start.B B
  C_tr : TransformsTo φ start.C C
  loss : ∀ E P, φ.a.f E.val = P.val → Exceptional φ.b E → 0 < M P
  upper : ℝ
  pos : 0 < upper
  bound : upper ≤ v₀
  dlt : ∀ x ∈ Set.Ico 0 upper, Dlt K (B+x • C)
  lc : LC K (B+upper • C)
  nef : Nef φ.ρ (K+B+upper • C)
  A : Divisor φ.W
  E : Divisor φ.W
  graphAdj : GraphDifference φ start.D A
  graphC : GraphDifference φ start.C E
  strictNear : ∃ v ∈ Set.Ico 0 upper, ∀ x ∈ Set.Ioo v upper, StrictOnLost φ (A+x • E)

abbrev RestartPhaseState.stage {start : Stage U} {M F : Divisor start.X} {v₀ : ℝ}
    (S : RestartPhaseState start M F v₀) : Stage U :=
  ⟨S.φ.Y,S.φ.ρ,S.φ.projective,S.fac,S.K,S.B,S.C,by simpa using S.dlt 0 ⟨le_rfl,S.pos⟩⟩

theorem RestartPhaseState.transformsScaled {start : Stage U} {M F : Divisor start.X} {v₀ : ℝ}
    (S : RestartPhaseState start M F v₀) (x : ℝ) :
    TransformsTo S.φ (start.D+x • start.C) (S.K+S.B+x • S.C) := by
  intro E P Q hP hQ
  simp only [Stage.D,Finsupp.add_apply,Finsupp.smul_apply,
    S.K_tr E P Q hP hQ,S.B_tr E P Q hP hQ,S.C_tr E P Q hP hQ]

theorem RestartPhaseState.graphScaled {start : Stage U} {M F : Divisor start.X} {v₀ : ℝ}
    (S : RestartPhaseState start M F v₀) (x : ℝ) :
    GraphDifference S.φ (start.D+x • start.C) (S.A+x • S.E) :=
  graphAffine S.φ start.D start.C S.A S.E S.graphAdj S.graphC x

theorem RestartPhaseState.nefBetween {start : Stage U} {M F : Divisor start.X} {v₀ : ℝ}
    (S : RestartPhaseState start M F v₀) {a x : ℝ} (hax : a ≤ x) (hxu : x ≤ S.upper)
    (hn : Nef S.stage.π (S.stage.D+a • S.stage.C)) :
    Nef S.stage.π (S.stage.D+x • S.stage.C) :=
  nefBetweenParameters S.φ.projective S.φ.normal S.fac (S.K+S.B) S.C hax hxu hn S.nef

private theorem phaseFloorRay {start : Stage U} {M F : Divisor start.X} {v₀ r : ℝ}
    (hR : 0 < r) (hF : 0 ≤ F) (hRel : NumEq start.π (r • start.D) (start.C+F))
    (hFloor : ∀ P, F P ≠ 0 → start.B P = 1)
    (S : RestartPhaseState start M F v₀) (α : CurveClass S.stage.X) (hα : Extremal S.stage.π α)
    (hNeg : α S.stage.D < 0) : ∃ P, S.stage.B P = 1 ∧ α P.divisor < 0 := by
  have hx := start.pair.1.2.1.1
  have hreal := realCartierOfFactorial start.fac
  obtain ⟨F',hF',_⟩ := transformUnique hx S.φ F
  have ht : TransformsTo S.φ (r • start.D) (r • S.stage.D) := by
    intro E P Q hP hQ
    have he := S.transformsScaled 0 E P Q hP hQ
    simp only [zero_smul,add_zero] at he
    simp only [Finsupp.smul_apply,he]
  have ht' : TransformsTo S.φ (start.C+F) (S.C+F') := by
    intro E P Q hP hQ
    simp only [Finsupp.add_apply,S.C_tr E P Q hP hQ,hF' E P Q hP hQ]
  have hUnit (Q : Prime S.stage.X) (hQ : F' Q ≠ 0) : S.B Q = 1 := by
    obtain ⟨P,hP⟩ := (S.φ.b.primeOver S.φ.normal Q).exists
    let E : Prime start.X := ⟨_,S.φ.noExtraction P (hP.symm ▸ Q.property)⟩
    rw [S.B_tr P E Q rfl hP]
    exact hFloor E ((hF' P E Q rfl hP) ▸ hQ)
  exact floorRayOfRaise S.φ.normal S.fac S.φ.projective S.stage.D S.B S.C F' hR S.pos
    (numericalStrictTransform S.φ hx S.fac (hreal _) (hreal _) ht ht' hRel)
    S.nef (Directed.transform_nonneg S.φ hF' hF) hUnit α hα hNeg

/-- One wall for the raised-boundary programme. Its lower model stays dlt
throughout the interval below the new wall. -/
private theorem nextRestartWall {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    {start : Stage U} {M F : Divisor start.X} {v₀ r : ℝ} (hr : InScope p start.X)
    (hR : 0 < r) (hF : 0 ≤ F) (hRel : NumEq start.π (r • start.D) (start.C+F))
    (hFloor : ∀ P, F P ≠ 0 → start.B P = 1) (hC : 0 ≤ start.C)
    (hFlip : FloorFlipInput (p := p) U) (S : RestartPhaseState start M F v₀)
    (hNeg : ¬ Nef S.stage.π S.stage.D) :
    ∃ (u : ℝ) (t : Stage U) (w : Wall S.stage t u), 0 < u ∧ u ≤ S.upper ∧ w.FloorNegative ∧
      LC t.K (t.B+u • t.C) ∧ Nef t.π (t.D+u • t.C) ∧ ∀ x ∈ Set.Ico 0 u, Dlt t.K (t.B+x • t.C) := by
  have hdim : topologicalKrullDim S.φ.Y.S = topologicalKrullDim start.X.S :=
    (dimensionOfModification S.φ.b).symm.trans (dimensionOfModification S.φ.a)
  have hrange : InScope p S.stage.X := ⟨hr.1,by change topologicalKrullDim S.φ.Y.S < _; rw [hdim]; exact hr.2⟩
  obtain ⟨u,t,w,hu,huv,hw,hNef⟩ := nextFloorWall hp S.stage hrange S.upper S.pos S.lc S.nef hNeg
    (phaseFloorRay hR hF hRel hFloor S)
    (fun Z f hc hs hr' hA P hP hP' => hFlip S.stage Z f hrange hc hs hr' hA P hP hP')
  have hC' := Directed.transform_nonneg S.φ S.C_tr hC
  have hlc : LC S.K (S.B+u • S.C) := lcLower S.lc (realCartierOfFactorial S.fac _)
    (add_nonneg S.stage.pair.1.1 (smul_nonneg hu.le hC'))
    (add_le_add_right (smul_le_smul_of_nonneg_right huv hC') S.B)
  exact ⟨u,t,w,hu,huv,hw,upperLcAtWall w hu hlc,hNef,
    fun x hx => dltBelowWall w hu x hx.2 (S.dlt x ⟨hx.1,hx.2.trans_le huv⟩)⟩

private theorem phaseAdvance {start : Stage U} {M F : Divisor start.X} {v₀ u : ℝ}
    (hM : 0 ≤ M) (hNum : NumEq start.π start.D M)
    (S : RestartPhaseState start M F v₀) (t : Stage U) (w : Wall S.stage t u)
    (hu : 0 < u) (huv : u ≤ S.upper) (hlc : LC t.K (t.B+u • t.C))
    (hn : Nef t.π (t.D+u • t.C)) (hdlt : ∀ x ∈ Set.Ico 0 u, Dlt t.K (t.B+x • t.C))
    (hStrict : ∀ x ∈ Set.Ico u S.upper, StrictOnLost S.φ (S.A+x • S.E)) :
    ∃ T : RestartPhaseState start M F v₀, T.upper = u ∧ T.stage = t := by
  have hx := start.pair.1.2.1.1
  have hy := S.φ.normal
  have hreal := realCartierOfFactorial start.fac
  have hReal := realCartierOfFactorial S.fac
  have hReal' := realCartierOfFactorial t.fac
  let ψ := mapOfWall w
  have hD : TransformsTo ψ S.stage.D t.D := by
    intro E P Q hP hQ
    change (t.K+t.B) Q = (S.K+S.B) P
    have he : t.K Q = S.K P := transformsWallCanonical w E P Q hP hQ
    simp only [Finsupp.add_apply,he,w.boundary E P Q hP hQ]
  have hD' : TransformsTo S.φ start.D S.stage.D := by simpa using S.transformsScaled 0
  obtain ⟨M',hM',_⟩ := transformUnique hx S.φ M
  have hNum' := numericalStrictTransform S.φ hx S.fac (hreal _) (hreal M) hD' hM' hNum
  have hM'eff := Directed.transform_nonneg S.φ hM' hM
  obtain ⟨R,a,b,hR,hComm⟩ := commonModel hy S.φ.b ψ.a
  let θ := composedContraction S.φ ψ a b hR hComm
  have hTransform {J : Divisor start.X} {L : Divisor S.stage.X} {H : Divisor t.X}
      (hJ : TransformsTo S.φ J L) (hH : TransformsTo ψ L H) : TransformsTo θ J H :=
    transformsComposed S.φ ψ a b hR hComm hJ hH
  obtain ⟨A,hA⟩ := graphDifferenceExists hx θ t.fac start.D (hreal _)
  obtain ⟨E,hE⟩ := graphDifferenceExists hx θ t.fac start.C (hreal _)
  have hLoss (J : Prime θ.W) (P : Prime start.X) (hP : θ.a.f J.val = P.val)
      (hExc : Exceptional θ.b J) : 0 < M P := by
    change S.φ.a.f (a.f J.val) = P.val at hP
    let I : Prime S.φ.W := ⟨a.f J.val, Resolution.coheight_one S.φ.a hx _ (hP.symm ▸ P.property)⟩
    by_cases hI : Exceptional S.φ.b I
    · exact S.loss I P hP hI
    · let Q : Prime S.stage.X := ⟨S.φ.b.f I.val,Classical.not_not.mp hI⟩
      have hQ : ψ.a.f (b.f J.val) = Q.val :=
        (congrArg (fun f : R.S ⟶ S.stage.X.S => f J.val) hComm).symm
      let J' : Prime ψ.W := ⟨b.f J.val, Resolution.coheight_one ψ.a hy _ (hQ.symm ▸ Q.property)⟩
      have hJ' : Exceptional w.f Q := by
        intro hF
        have he : w.f.f Q.val = w.g.f (w.b.f J'.val) := by
          calc
            _ = w.f.f (w.a.f J'.val) := congrArg w.f.f hQ.symm
            _ = _ := congrArg (fun f : w.W.S ⟶ w.Z.S => f J'.val) w.comm
        exact hExc (Resolution.coheight_one w.g w.cg.2.1 _ (he ▸ hF))
      have hQpos := contractedPrimeInRepresentative w.f w.cf hy S.fac w.q w.left
        w.neg hM'eff hNum' Q hJ'
      exact (hM' I P Q hP rfl) ▸ hQpos
  have hBefore : ∃ v ∈ Set.Ico 0 u, ∀ x ∈ Set.Ioo v u, StrictOnLost S.φ (S.A+x • S.E) := by
    rcases huv.eq_or_lt with he | he
    · simpa only [he] using S.strictNear
    · obtain ⟨v,hv,hv'⟩ := strictOnLostBefore S.φ S.A S.E u hu (hStrict u ⟨le_rfl,he⟩)
      exact ⟨v,hv,fun x hx => hv' x ⟨hx.1,hx.2.le⟩⟩
  obtain ⟨v,hv,hv'⟩ := hBefore
  have hNear (x : ℝ) (hxu : x ∈ Set.Ioo v u) : StrictOnLost θ (A+x • E) := by
    have hDψ : TransformsTo ψ (S.stage.D+x • S.C) (t.D+x • t.C) := by
      intro J P Q hP hQ
      change (t.D+x • t.C) Q = (S.stage.D+x • S.C) P
      simp only [Finsupp.add_apply,Finsupp.smul_apply,hD J P Q hP hQ,w.scaling J P Q hP hQ]
    have hDS := S.transformsScaled x
    obtain ⟨L,M',N',hL,hM'',hN',he⟩ := S.graphScaled x
    have hL' := (transformUnique hx S.φ (start.D+x • start.C)).unique hL hDS
    subst L
    obtain ⟨J,B,C,hJ,hB,hC,he'⟩ := graphAffine θ _ _ _ _ hA hE x
    have hJ' := (transformUnique hx θ (start.D+x • start.C)).unique hJ (hTransform hDS hDψ)
    subst J
    rw [he']
    exact strictOnLostComposed hx S.φ ψ a b hR hComm (hreal _) (hReal _) (hReal' _)
      hDS hM'' hN' (he ▸ hv' x hxu) (negativeBelowWall w hu x hxu.2) hB hC
  let T : RestartPhaseState start M F v₀ := ⟨θ,t.fac,t.K,t.B,t.C,
    hTransform S.K_tr (transformsWallCanonical w),hTransform S.B_tr w.boundary,
    hTransform S.C_tr w.scaling,hLoss,u,hu,huv.trans S.bound,hdlt,hlc,hn,A,E,hA,hE,⟨v,hv,hNear⟩⟩
  refine ⟨T,rfl,?_⟩
  cases t
  rfl

/-- A nonnegative comparison at a lower parameter with a lost prime
of coefficient zero. The same prime was strict at a larger nef parameter. -/
def ReadyToRestore {start : Stage U} {M F : Divisor start.X} {v₀ : ℝ}
    (S : RestartPhaseState start M F v₀) : Prop :=
  ∃ w ∈ Set.Ico 0 S.upper, ∃ x ∈ Set.Ioo w S.upper,
    Nef S.stage.π (S.stage.D+w • S.C) ∧ Nef S.stage.π (S.stage.D+x • S.C) ∧
    (∀ P, LostPrime S.φ P → 0 ≤ (S.A+w • S.E) P) ∧
    StrictOnLost S.φ (S.A+x • S.E) ∧ ∃ P, LostPrime S.φ P ∧ (S.A+w • S.E) P = 0

/-- Directed termination of one restart phase up to the first restored
prime, or the strict nef model at parameter zero. -/
theorem finiteRestartPhase {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) {start : Stage U}
    {M F : Divisor start.X} {v₀ r : ℝ} (hr : InScope p start.X)
    (hR : 0 < r) (hM : 0 ≤ M) (hNum : NumEq start.π start.D M)
    (hF : 0 ≤ F) (hRel : NumEq start.π (r • start.D) (start.C+F))
    (hFloor : ∀ P, F P ≠ 0 → start.B P = 1) (hC : 0 ≤ start.C)
    (hFlip : FloorFlipInput (p := p) U) (initial : RestartPhaseState start M F v₀)
    (hr' : InScope p initial.stage.X)
    (hControl : 0 ≤ initial.C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • initial.C ≤ Fraction initial.B)
    (hRestart : Restart initial.stage initial.upper) :
    (∃ φ : BirationalContraction start.π, StrictDlt φ start.K start.B M) ∨
    ∃ S : RestartPhaseState start M F v₀, ReadyToRestore S := by
  by_contra hnone
  have hFinal : ¬ ∃ φ : BirationalContraction start.π, StrictDlt φ start.K start.B M :=
    fun h => hnone (Or.inl h)
  have hRestore (S : RestartPhaseState start M F v₀) : ¬ ReadyToRestore S :=
    fun h => hnone (Or.inr ⟨S,h⟩)
  have hNo (S : RestartPhaseState start M F v₀) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ S.upper)
      (hNef : Nef S.stage.π (S.stage.D+u • S.C)) :
      ∀ x ∈ Set.Ico u S.upper, StrictOnLost S.φ (S.A+x • S.E) := by
    rcases strictIntervalOrFirstZero S.φ S.A S.E hu hu' S.strictNear with hzero | hall
    · obtain ⟨w,hw,x,hx,h₀,h₁,h₂⟩ := hzero
      exact (hRestore S ⟨w,⟨hu.trans hw.1,hw.2⟩,x,hx,
        S.nefBetween hw.1 hw.2.le hNef,S.nefBetween (hw.1.trans hx.1.le) hx.2.le hNef,
        h₀,h₁,h₂⟩).elim
    · exact hall
  have next (S : RestartPhaseState start M F v₀) :
      ∃ T : RestartPhaseState start M F v₀, 0 < T.upper ∧ T.upper ≤ S.upper ∧
        ∃ w : Wall S.stage T.stage T.upper, w.FloorNegative := by
    have hn : ¬ Nef S.stage.π S.stage.D := by
      intro hNef
      have hStrict : StrictOnLost S.φ S.A := by
        simpa only [zero_smul,add_zero] using hNo S 0 le_rfl S.pos.le
          (by simpa using hNef) 0 ⟨le_rfl,S.pos⟩
      have hx := start.pair.1.2.1.1
      have hReal := realCartierOfFactorial start.fac
      have hD : TransformsTo S.φ start.D S.stage.D := by simpa using S.transformsScaled 0
      have hEff := graphEffective hx start.fac S.φ S.fac start.D S.A S.graphAdj
        ⟨S.stage.D,hD,hNef⟩ (fun P hP => by
          by_cases hP' : Exceptional S.φ.b P
          · exact (hStrict P ⟨hP,hP'⟩).le
          · exact le_of_eq ((graphDifferencePush hx S.φ S.fac (hReal _) S.graphAdj)
              ⟨_,Classical.not_not.mp hP'⟩ P rfl).symm)
      obtain ⟨G,A,B,hG,hA,hB,he⟩ := S.graphAdj
      have hEq := (transformUnique hx S.φ start.D).unique hG hD
      rw [hEq] at hB
      rw [he] at hEff hStrict
      exact hFinal ⟨S.φ,S.fac,S.K,S.B,S.stage.pair,S.K_tr,S.B_tr,hNef,
        negativeOfStrictGraph hx S.φ (hReal _) hNef.1 hD hA hB (sub_nonneg.mp hEff) hStrict,S.loss⟩
    obtain ⟨u,t,w,hu,huv,hw,hlc,hn',hdlt⟩ :=
      nextRestartWall hp hr hR hF hRel hFloor hC hFlip S hn
    obtain ⟨T,hTu,hT⟩ := phaseAdvance hM hNum S t w hu huv hlc hn' hdlt
      (hNo S u hu.le huv w.nef)
    exact ⟨T,hTu.symm ▸ hu,hTu.symm ▸ huv,by rw [hTu,hT]; exact ⟨w,hw⟩⟩
  exact noFloorSuccessorsAfterRestart hp
    (fun S : RestartPhaseState start M F v₀ => S.stage) (fun S => S.upper) initial
    hr' hControl hRestart next

end BCHM.Session4
end
end
