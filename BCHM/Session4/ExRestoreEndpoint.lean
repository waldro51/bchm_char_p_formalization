module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExRestoreGraph
import BCHM.Session4.ExStrictGraph
public import BCHM.Session4.ExRestartPhase
import BCHM.Session4.ExFloorFlip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import BCHM.Session4.ExGraph
import BCHM.Session4.Places

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {start : Stage U} {M F : Divisor start.X} {v₀ : ℝ}

/-- If the transform is nef, nonnegativity at lost source primes implies
nonnegativity on the entire comparison graph. -/
theorem nonnegativeScaledGraph (S : RestartPhaseState start M F v₀) (x : ℝ)
    (hn : Nef S.stage.π (S.stage.D+x • S.C))
    (hLost : ∀ P, LostPrime S.φ P → 0 ≤ (S.A+x • S.E) P) : 0 ≤ S.A+x • S.E := by
  have hx := start.pair.1.2.1.1
  exact graphEffective hx start.fac S.φ S.fac _ _ (S.graphScaled x)
    ⟨S.stage.D+x • S.C,S.transformsScaled x,hn⟩ (fun P hP => by
      by_cases hP' : Exceptional S.φ.b P
      · exact hLost P ⟨hP,hP'⟩
      · exact le_of_eq ((graphDifferencePush hx S.φ S.fac (realCartierOfFactorial start.fac _)
          (S.graphScaled x)) ⟨_,Classical.not_not.mp hP'⟩ P rfl).symm)

/-- Restore all the vanishing lost primes simultaneously. Their positive
slope ensures they come from the fractional scaling support. -/
theorem restoreMarkedEndpoint {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hr : InScope p start.X) (hCeff : 0 ≤ start.C)
    (S : RestartPhaseState start M F v₀) {w x : ℝ}
    (hw : w ∈ Set.Ico 0 S.upper) (hwx : w < x)
    (hn : Nef S.stage.π (S.stage.D+w • S.C))
    (hle₀ : ∀ P, LostPrime S.φ P → 0 ≤ (S.A+w • S.E) P)
    (hStrict : StrictOnLost S.φ (S.A+x • S.E))
    (hCoeff : ∀ P, start.C P ≠ 0 → 0 < (start.B+w • start.C) P ∧
      (start.B+w • start.C) P < 1) :
    ∃ (θ : BirationalContraction start.π) (L G C : Divisor θ.Y), QFactorial θ.Y ∧
      Dlt L G ∧ TransformsTo θ start.K L ∧ TransformsTo θ (start.B+w • start.C) G ∧
      TransformsTo θ start.C C ∧ Nef θ.ρ (L+G) ∧ Negative θ (start.D+w • start.C) (L+G) ∧
      (∀ E P, θ.a.f E.val = P.val → Exceptional θ.b E → 0 < M P) := by
  let G₀ := S.B+w • S.C
  let D := start.D+w • start.C
  let J := S.A+w • S.E
  have hx := start.pair.1.2.1.1
  have hReal := realCartierOfFactorial start.fac
  have hOld := S.dlt w hw
  have hGood : 0 ≤ J := nonnegativeScaledGraph S w hn hle₀
  obtain ⟨G₁,A,B,hG,hA,hB,hJ⟩ := S.graphScaled w
  have he := (transformUnique hx S.φ D).unique hG (S.transformsScaled w)
  rw [he] at hB
  have hB₀ : PullsTo S.φ.b (S.K+G₀) B := by simpa only [G₀,add_assoc] using hB
  have hA₀ : PullsTo S.φ.a (start.K+(start.B+w • start.C)) A := by
    simpa only [Stage.D,add_assoc] using hA
  let I := ((S.A+x • S.E).support.filter (fun E => LostPrime S.φ E ∧ J E = 0))
  let v (E : Prime S.φ.W) : Place S.φ.Y := ⟨_,S.φ.normalW,S.φ.b,E⟩
  let marks := I.image v
  have hv (E : Prime S.φ.W) (hE : LostPrime S.φ E) (he : J E = 0) : v E ∈ marks :=
    Finset.mem_image.mpr ⟨E,Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (hStrict E hE).ne',hE,he⟩,rfl⟩
  have hData (E : Prime S.φ.W) (hE : LostPrime S.φ E) (he : J E = 0)
      (P : Prime start.X) (hP : S.φ.a.f E.val = P.val) :
      LogDiscrepancy S.φ.b S.K G₀ E (1-(start.B+w • start.C) P) ∧
      0 < 1-(start.B+w • start.C) P ∧ 1-(start.B+w • start.C) P < 1 := by
    have hP' := restoredPrimeAtGraphZero S.φ hx S.fac start.C (hReal _) S.graphC hCeff hwx
      E P hP he (hStrict E hE)
    have ⟨hlo,hhi⟩ := hCoeff P (Finsupp.mem_support_iff.mp hP')
    have hEq : A E = B E := sub_eq_zero.mp (show (A-B) E = 0 by
      rw [← hJ]
      exact he)
    have hSub : SubPair start.K (start.B+w • start.C) :=
      ⟨hx,start.pair.1.2.1.2.1,hReal _⟩
    exact ⟨discrepancyOfGraphZero S.φ hSub hOld.1.2.1 S.K_tr hA₀ hB₀ E P hP hEq,
      sub_pos.mpr hhi,sub_lt_self _ hlo⟩
  have hMarks (a : Place S.φ.Y) (ha : a ∈ marks) :
      Exceptional a.a a.E ∧ ∃ d, LogDiscrepancy a.a S.K G₀ a.E d ∧ 0 < d ∧ d < 1 := by
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,hLost,hZero⟩ := Finset.mem_filter.mp hE
    let P : Prime start.X := ⟨_,Classical.not_not.mp hLost.1⟩
    exact ⟨hLost.2,_,hData E hLost hZero P rfl⟩
  have hdim : topologicalKrullDim S.φ.Y.S = topologicalKrullDim start.X.S :=
    (dimensionOfModification S.φ.b).symm.trans (dimensionOfModification S.φ.a)
  have hrange : InScope p S.φ.Y := ⟨hr.1,by rw [hdim]; exact hr.2⟩
  obtain ⟨Y,g,L,G,hfac,hDlt,hl,hg,hLG,hMark⟩ :=
    extractDltBelowOne hp hrange S.fac hOld marks hMarks (primeFloorFlipInput hp S.φ.Y)
  have hy := hDlt.1.2.1.1
  obtain ⟨R,r,s,hR,hc⟩ := commonModel S.φ.normal S.φ.b g
  have hPick (Q : Prime Y) (hQ : Exceptional g Q) :
      ∃ E : Prime S.φ.W, LostPrime S.φ E ∧ J E = 0 ∧ ∀ t, ord Q (g.pull t) = ord E (S.φ.b.pull t) := by
    obtain ⟨a,ha,he⟩ := hMark.2 Q hQ
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨E,(Finset.mem_filter.mp hE).2.1,(Finset.mem_filter.mp hE).2.2,he⟩
  have hMark' (Q : Prime Y) (hQ : Exceptional g Q) :
      ∃ E : Prime S.φ.W, ¬ Exceptional S.φ.a E ∧ ∀ t, ord Q (g.pull t) = ord E (S.φ.b.pull t) :=
    (hPick Q hQ).imp fun E hE => ⟨hE.1.1,hE.2.2⟩
  let θ := contractionAfterExtraction S.φ g hy r s hR hc hMark'
  have hK : TransformsTo θ start.K L := canonicalAfterExtraction S.φ g hy r s hR hc hx hMark'
    start.pair.1.2.1.2.1 hOld.1.2.1.2.1 hDlt.1.2.1.2.1 S.K_tr hl
  have htG₀ : TransformsTo S.φ (start.B+w • start.C) G₀ := by
    intro E P Q hP hQ
    simp only [G₀,Finsupp.add_apply,Finsupp.smul_apply,S.B_tr E P Q hP hQ,S.C_tr E P Q hP hQ]
  have hG : TransformsTo θ (start.B+w • start.C) G := by
    apply transformsAfterExtraction S.φ g hy r s hR hc hx hMark' htG₀ hg
    intro Q hQ E P hP hEq
    obtain ⟨E',hE',hZero,hSame⟩ := hPick Q hQ
    have he : E = E' := by
      apply Subtype.ext
      let a := Modification.identity S.φ.W
      exact centreOfEqualOrder S.φ.normalW ⟨_,S.φ.normalW,a,E⟩ E' (fun t => by
        obtain ⟨u,rfl⟩ := S.φ.b.pull.surjective t
        exact (hEq u).symm.trans (hSame u))
    subst E'
    have hd := (hData E hE' hZero P hP).1
    have hLog : LogDiscrepancy g S.K G₀ Q (1-G Q) := ⟨L,hDlt.1.2.1.2.1,hl,by
      simpa only [Finsupp.add_apply,show 1+L Q-(1-G Q) = L Q+G Q by ring] using hLG Q⟩
    have hDis := compareMarkedPlace g hy Q (v E) hEq hOld.1.2.1 hLog hd
    linarith only [hDis.2]
  obtain ⟨C,hC,_⟩ := transformUnique hx θ start.C
  have hNef : Nef θ.ρ (L+G) := nefAfterExtraction S.φ g hy (by simpa only [G₀,add_assoc] using hn) hLG
  have htD : TransformsTo θ D (L+G) := by
    intro E P Q hP hQ
    simp only [D,Stage.D,Finsupp.add_apply,Finsupp.smul_apply,hK E P Q hP hQ,
      hG E P Q hP hQ,add_assoc]
  have hAr := pullRCartier S.φ.a hx S.φ.normalW (hReal D) hA
  have hBr := pullRCartier S.φ.b S.φ.normal S.φ.normalW hOld.1.2.1.2.2 hB₀
  obtain ⟨A',hA',_,hAp⟩ := pullbackExists S.φ.normalW hR r A hAr
  obtain ⟨B',hB',_,hBp⟩ := pullbackExists S.φ.normalW hR r B hBr
  have hAθ : PullsTo θ.a D A' :=
    pullbackComposite S.φ.a r θ.a rfl hx S.φ.normalW hR _ _ _ (hReal D) hA hA'
  have hBθ : PullsTo θ.b (L+G) B' := by
    let b₀ := composeModification r S.φ.b
    let b₁ := composeModification s g
    have hB₀' := pullbackComposite S.φ.b r b₀ rfl S.φ.normal S.φ.normalW hR
      _ _ _ hOld.1.2.1.2.2 hB₀ hB'
    rw [modificationEqOfMap b₀ b₁ hc] at hB₀'
    obtain ⟨J',hJ',_,_⟩ := pullbackExists hy hR s (L+G) hNef.1
    have hB₁' := pullbackComposite g s b₁ rfl S.φ.normal hy hR
      _ _ _ hOld.1.2.1.2.2 hLG hJ'
    rw [samePullback b₁ S.φ.normal hR hOld.1.2.1.2.2 hB₀' hB₁']
    exact hJ'
  have hB'A' : B' ≤ A' := sub_nonneg.mp (effectivePullback r S.φ.normalW hR
    (A-B) (A'-B') (Session1.realSub hAr hBr) (hJ ▸ hGood) (pullsSub r hA' hB'))
  have hLost (E : Prime R) (P : Prime start.X) (hP : θ.a.f E.val = P.val)
      (hE : Exceptional θ.b E) :
      ∃ I : Prime S.φ.W, r.f E.val = I.val ∧ S.φ.a.f I.val = P.val ∧ LostPrime S.φ I ∧ 0 < J I := by
    change S.φ.a.f (r.f E.val) = P.val at hP
    let I : Prime S.φ.W := ⟨r.f E.val,Resolution.coheight_one S.φ.a hx _ (hP.symm ▸ P.property)⟩
    have hLost' : LostPrime S.φ I := by
      constructor
      · intro he
        apply he
        change Order.coheight (S.φ.a.f (r.f E.val)) = 1
        rw [hP]
        exact P.property
      · intro he
        have hCentre : S.φ.b.f I.val = g.f (s.f E.val) :=
          congrArg (fun f : R.S ⟶ S.φ.Y.S => f E.val) hc
        exact hE (Resolution.coheight_one g S.φ.normal _ (hCentre ▸ he))
    refine ⟨I,rfl,hP,hLost',lt_of_le_of_ne (hGood I) ?_⟩
    intro he
    obtain ⟨Q,hQ⟩ := hMark.1 (v I) (hv I hLost' he.symm)
    exact hE ((centreOnRestoredModel S.φ g hy r s hR hc E I Q rfl hQ).symm ▸ Q.property)
  have hs : StrictOnLost θ (A'-B') := by
    intro E hE
    let P : Prime start.X := ⟨_,Classical.not_not.mp hE.1⟩
    obtain ⟨I,hI,_,_,hPos⟩ := hLost E P rfl hE.2
    change 0 < (S.A+w • S.E) I at hPos
    rw [hJ,Finsupp.sub_apply] at hPos
    simpa only [Finsupp.sub_apply,hAp I E hI,hBp I E hI] using hPos
  refine ⟨θ,L,G,C,hfac,hDlt,hK,hG,hC,hNef,negativeOfStrictGraph hx θ (hReal D) hNef.1
    htD hAθ hBθ hB'A' hs,?_⟩
  intro E P hP hE
  obtain ⟨I,_,hIP,hLost',_⟩ := hLost E P hP hE
  exact S.loss I P hIP hLost'.2

end BCHM.Session4
end
end
