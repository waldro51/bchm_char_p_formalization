module

public import BCHM.Session1.CriticalContraction
public import BCHM.Session1.CriticalTermination
public import BCHM.Session1.SystemsThresholdFloor
public import BCHM.Session4.ExFloorThreshold
public import BCHM.Induction
public import BCHM.Session4.ExReservedFloorWall

import all BCHM.Session4.ExMarkedFloorRun
import BCHM.Session4.ExRayWallGiven
import BCHM.Session4.ExMarkedModification
import BCHM.Session4.ExRunBuild
import BCHM.Session4.ExFloorWall
import BCHM.Session4.ExFullFloorTransform

/-! From a rational lc pair without a crepant model to an infinite
controlled scaling run. We keep the positive reserve from Session 4
and apply the length estimate only on rays meeting a negative floor.
The flip is supplied separately by the two-floor and graph arguments. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
def FloorFlipInput_through_char {p : ℕ} [CharP k p] (U : Variety k) : Prop :=
  ∀ (s : Stage U) (Z : Variety k) (f : Modification s.X Z), ThroughChar p s.X →
    Contraction f.f → Small f → RankOne f.f → Ample f.f (-s.D) →
    ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) → FlipExists f s.K s.B

theorem floorWallAtThreshold_through_char {p : ℕ} [CharP k p] (hp : p.Prime) (s : Stage U)
    (hr : ThroughChar p s.X) (u : ℝ) (hNef : Nef s.π (s.D+u • s.C))
    (α : CurveClass s.X) (hα : Extremal s.π α) (hαneg : α s.D < 0)
    (hwall : α (s.D+u • s.C) = 0) (hP : Graphs.SeesFloor s.B α)
    (hFlip : ∀ (Z : Variety k) (f : Modification s.X Z), Contraction f.f → Small f → RankOne f.f →
      Ample f.f (-s.D) → ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) →
      FlipExists f s.K s.B) :
    ∃ (t : Stage U) (w : Wall s t u), w.FloorNegative ∧ Nef t.π (t.D+u • t.C) := by
  obtain ⟨n,hdim,_⟩ := s.pair.1.2.1.2.1
  obtain ⟨C,hC,_,hOn,hneg,_⟩ :=
    Graphs.criticalLengthOn hp hr n hdim s.fac s.π s.proj s.K s.B s.pair α hα hP hαneg
  exact floorWallFromContraction s u hNef α hα hαneg hwall hP
    (Graphs.contractFloorCritical hp hr s.fac s.π s.proj s.K s.B s.pair α hα hP hαneg)
    ⟨C,hC,hOn,hneg⟩ hFlip

end BCHM.Session4
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
theorem nextReservedFloorWall_through_char {p : ℕ} [CharP k p] (hp : p.Prime) (s : Stage U)
    (hr : ThroughChar p s.X) (v : ℝ) (hv : 0 < v)
    (hC : 0 ≤ s.C) (hControl : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hnef : Nef s.π (s.D+v • s.C)) (hn : ¬ Nef s.π s.D)
    (hFloor : ∀ α, Extremal s.π α → α s.D < 0 → Graphs.SeesFloor s.B α)
    (hFlip : ∀ (Z : Variety k) (f : Modification s.X Z), Contraction f.f → Small f → RankOne f.f →
      Ample f.f (-s.D) → ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) →
      FlipExists f s.K s.B) :
    ∃ (u : ℝ) (t : Stage U) (w : Wall s t u), 0 < u ∧ u ≤ v ∧ w.FloorNegative ∧
      Nef t.π (t.D+u • t.C) := by
  obtain ⟨n,hDim,_⟩ := s.pair.1.2.1.2.1
  obtain ⟨u,α,hu,huv,hleast,hα,hαneg,hwall⟩ :=
    floorScalingThresholdOfLengths (n := n) hp s.proj s.fac s.K s.B s.C hv s.pair hC hControl hnef hn hFloor
      (fun E hE => Graphs.criticalLengthOn hp hr n hDim s.fac s.π s.proj s.K E hE)
  obtain ⟨t,w,hw,ht⟩ := floorWallAtThreshold_through_char hp s hr u hleast.1.2 α hα hαneg hwall
    (hFloor α hα hαneg) hFlip
  exact ⟨u,t,w,hu,huv,hw,ht⟩

end BCHM.Session4
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session4
open ExceptionalSteps
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K B : Divisor X}
private def ReservedWallInput_through_char {p : ℕ} [CharP k p] (X : Variety k) : Prop :=
  ∀ (s : Stage X) (hr : ThroughChar p s.X) (v : ℝ), 0 < v → LC s.K (s.B+v • s.C) →
    0 ≤ s.C → (∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B) →
    Nef s.π (s.D+v • s.C) → ¬ Nef s.π s.D →
    (∀ α, Extremal s.π α → α s.D < 0 → Graphs.SeesFloor s.B α) →
    (∀ (Z : Variety k) (f : Modification s.X Z), Contraction f.f → Small f → RankOne f.f →
      Ample f.f (-s.D) → ∀ P : Prime s.X, s.B P = 1 →
      Ample f.f (-P.divisor) → FlipExists f s.K s.B) →
    ∃ (u : ℝ) (t : Stage X) (w : Wall s t u), 0 < u ∧ u ≤ v ∧ w.FloorNegative ∧
      Nef t.π (t.D+u • t.C)

private theorem nextMarkedFloorStage_through_char {p : ℕ} [CharP k p] (hp : p.Prime)
    (hr : ThroughChar p X) (h : SubPair K B) (hf : QFactorial X ∨ LC K B)
    (hkeep : ∀ (T : Variety k) (a : Modification T X) (R : FullFloor a K B),
      ∃ Q, 0 < R.error Q) (hflip : FloorFlipInput_through_char (p := p) X)
    (hNext : ReservedWallInput_through_char (p := p) X) {δ : ℝ} (hδ : 0 ≤ δ) (S : MarkedFloorStage X K B δ) :
    ∃ T : MarkedFloorStage X K B δ, 0 < T.upper ∧ T.upper ≤ S.upper ∧
      ∃ w : Wall S.stage T.stage T.upper, w.FloorNegative := by
  have hx := S.stage.pair.1.2.1.1
  have hdim : ThroughChar p S.stage.X := ⟨hr.1, by rw [dimensionOfModification S.a]; exact hr.2⟩
  have hAdj : S.stage.D = S.floor.L+S.floor.G+δ • S.stage.C := by
    rw [Stage.D, S.canonical, S.boundary, ← add_assoc]
  have hNonNef : ¬ Nef S.stage.π S.stage.D := by
    intro hn
    obtain ⟨Q,hQ⟩ := hkeep _ S.a S.floor
    have hs := shiftedErrorSign h S.floor S.J S.stage.C S.supportJ S.correction δ
      (by rwa [S.overBase, ← hAdj]) Q
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at hs
    exact (not_lt_of_ge (sub_nonpos.mp hs)) (S.reserve Q hQ)
  have hFloor (α : CurveClass S.stage.X) (hα : Extremal S.stage.π α) (hαn : α S.stage.D < 0) :
      ∃ Q, S.stage.B Q = 1 ∧ α Q.divisor < 0 := by
    have hu : Nef S.a.f (S.floor.L+S.floor.G+(δ+S.upper) • S.stage.C) := by
      rw [S.overBase, add_smul, ← add_assoc, ← hAdj]
      exact S.nef
    have hAmb (Q : Prime S.stage.X) (hQ : S.floor.G Q = 1) :
        (S.floor.G+δ • S.stage.C) Q = 1 := by
      have hh : S.floor.G Q ≤ (S.floor.G+δ • S.stage.C) Q :=
        le_add_of_nonneg_right (smul_nonneg hδ S.Ceff) Q
      exact le_antisymm (S.boundary ▸ S.stage.pair.1.2.bound Q) (hQ ▸ hh)
    have hα' : Extremal S.a.f α := by rwa [S.overBase]
    rw [hAdj] at hαn
    simpa only [← S.boundary] using shiftedFloorRay h hf S.floor S.stage.C hδ
      (lt_add_of_pos_right δ S.pos) hu hAmb α hα' hαn
  obtain ⟨u,t,w,hu,hule,hFloor',hNef⟩ := hNext S.stage hdim S.upper S.pos
    S.lc S.Ceff S.control S.nef hNonNef hFloor (fun Z f hf hs hr hn P hP hPn =>
      hflip S.stage Z f hdim hf hs hr hn P hP hPn)
  let q := factorModification S.a w.f w.q w.proj (w.left.trans S.overBase.symm)
  let b := composeModification w.g q
  have hj : (composeModification w.f q).f = S.a.f := w.left.trans S.overBase.symm
  have hOld := modificationEqOfMap _ _ hj
  have hComm : w.a.f ≫ S.a.f = w.b.f ≫ b.f := by
    change w.a.f ≫ S.a.f = w.b.f ≫ (w.g.f ≫ w.q)
    rw [S.overBase, ← w.left, ← Category.assoc, w.comm, Category.assoc]
  have htNormal := t.pair.1.2.1.1
  have hno (E : Prime w.W) (hE : Order.coheight (w.b.f E.val) = 1) :
      Order.coheight (w.a.f E.val) = 1 := by
    apply Resolution.coheight_one w.f w.cf.2.1
    rw [← Scheme.Hom.comp_apply, w.comm, Scheme.Hom.comp_apply]
    exact w.small ⟨_, hE⟩
  let φ : BirationalContraction S.a.f :=
    ⟨t.X,htNormal,b.f,b.projective,w.W,w.normal,w.a,w.b,hComm,hno⟩
  let ψ : BirationalContraction w.f.f :=
    ⟨t.X,htNormal,w.g.f,w.g.projective,w.W,w.normal,w.a,w.b,w.comm,hno⟩
  obtain ⟨L, hL, haL, hbL⟩ := w.canonical
  have htK : TransformsTo φ S.stage.K t.K := fun E P Q hP hQ =>
    (hbL Q E hQ).symm.trans (haL P E hP)
  have htK₀ : TransformsTo φ S.floor.L t.K := S.canonical ▸ htK
  have htB : TransformsTo φ S.stage.B t.B := w.boundary
  have htC : TransformsTo φ S.stage.C t.C := w.scaling
  obtain ⟨G,hG,_⟩ := transformUnique hx φ S.floor.G
  have hShift : t.B = G+δ • t.C := by
    apply (transformUnique hx φ S.stage.B).unique htB
    intro E P Q hP hQ
    rw [S.boundary]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, hG E P Q hP hQ, htC E P Q hP hQ]
  have hGeff := Directed.transform_nonneg φ hG S.floor.dlt.1.1
  have hCeff := Directed.transform_nonneg φ htC S.Ceff
  have hGlt : G ≤ t.B := hShift.symm ▸ le_add_of_nonneg_right (smul_nonneg hδ hCeff)
  have hGDlt := Directed.dlt_lower t.pair (realCartierOfFactorial t.fac (t.K+G)) hGeff hGlt
  obtain ⟨D,hD,_,_⟩ := pullbackExists h.1 htNormal b (K+B) h.2.2
  have hDOld : PullsTo (composeModification w.f q) (K+B) S.floor.D := by
    rw [hOld]
    exact S.floor.pull
  have htD : TransformsTo φ S.floor.D D :=
    transformsBasePullback w.f ψ w.g rfl w.small q h.1 hx w.cf.2.1 h.2.2 hDOld hD
  obtain ⟨R,hRK,hRG,_,hError⟩ := fullFloorTransform S.a S.floor φ b rfl t.K G D hGDlt t.fac htK₀ hG htD hD
  obtain ⟨J,hJ,_⟩ := transformUnique hx φ S.J
  have htJneg : TransformsTo φ (-S.J) (-J) := fun E P Q hP hQ => by
    rw [Finsupp.neg_apply, Finsupp.neg_apply, hJ E P Q hP hQ]
  have hJLin := (Session5.transportRelation hx φ S.correction htC htJneg).1
  have hJSupport (Q : Prime t.X) (hQ : J Q ≠ 0) : Exceptional b Q := by
    obtain ⟨E,hE⟩ := (w.b.primeOver htNormal Q).exists
    let P : Prime S.stage.X := ⟨w.a.f E.val, hno E (hE.symm ▸ Q.property)⟩
    have hP : Exceptional S.a P := S.supportJ P (by rwa [← hJ E P Q rfl hE])
    change Order.coheight (b.f Q.val) ≠ 1
    change Order.coheight (S.a.f P.val) ≠ 1 at hP
    have hPos : S.a.f P.val = b.f Q.val := by
      change S.a.f (w.a.f E.val) = b.f Q.val
      rw [← Scheme.Hom.comp_apply, hComm, Scheme.Hom.comp_apply, hE]
    rwa [hPos] at hP
  have hJRes (Q : Prime t.X) (hQ : 0 < R.error Q) : δ*J Q < R.error Q := by
    obtain ⟨E,hE⟩ := (w.b.primeOver htNormal Q).exists
    let P : Prime S.stage.X := ⟨w.a.f E.val, hno E (hE.symm ▸ Q.property)⟩
    rw [hError E P Q rfl hE] at hQ ⊢
    rw [hJ E P Q rfl hE]
    exact S.reserve P hQ
  have hSourceLC : LC S.stage.K (S.stage.B+u • S.stage.C) :=
    lcLower S.lc (realCartierOfFactorial S.stage.fac _)
      (add_nonneg S.stage.pair.1.1 (smul_nonneg hu.le S.Ceff))
      (add_le_add_right (smul_le_smul_of_nonneg_right hule S.Ceff) S.stage.B)
  have hNewLC := upperLcAtWall w hu hSourceLC
  obtain ⟨e,he,hReserve⟩ := S.control
  have hCtl : e • t.C ≤ Fraction t.B := by
    intro Q
    obtain ⟨E,hE⟩ := (w.b.primeOver htNormal Q).exists
    let P : Prime S.stage.X := ⟨w.a.f E.val, hno E (hE.symm ▸ Q.property)⟩
    rw [Finsupp.smul_apply,htC E P Q rfl hE,Fraction,Finsupp.filter_apply,w.boundary E P Q rfl hE]
    simpa only [Finsupp.smul_apply,Fraction,Finsupp.filter_apply] using hReserve P
  let T : MarkedFloorStage X K B δ :=
    ⟨t,b,w.right,R,hRK.symm,hShift.trans (by rw [hRG]),hCeff,⟨e,he,hCtl⟩,J,hJSupport,
      hJLin,hJRes,u,hu,hNewLC,hNef⟩
  exact ⟨T,hu,hule,w,hFloor'⟩

set_option Elab.async false in
private theorem infiniteRunOfPositiveWith_through_char {p : ℕ} [CharP k p] (hp : p.Prime) (hr : ThroughChar p X)
    (h : SubPair K B) (hb : IsBoundary B) (hRat : RationalDiv B) (hf : QFactorial X ∨ LC K B)
    (hkeep : ∀ (T : Variety k) (a : Modification T X) (R : FullFloor a K B),
      ∃ Q, 0 < R.error Q) (hflip : FloorFlipInput_through_char (p := p) X) (hNext : ReservedWallInput_through_char (p := p) X) :
    ∃ (r : Run X) (u : ℝ), ThroughChar p (r.s 0).X ∧ r.Controlled ∧
      Tendsto r.u atTop (nhds u) ∧ Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) ∧
      AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) ∧ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨W,a,R,J,hJ,hJe,hJa,hJSupp,_,_⟩ := initialFullFloor hp h hb hRat
  obtain ⟨C,m,δ,v,hm,hδ,hδv,hC,hLin,hAmple,_,hFrac,hReserve,hDlt⟩ :=
    preparePositiveFloorScaling hp h R J hJ hJe hJa hJSupp (hkeep W a R)
  have hδR : (0:ℝ) < δ := Rat.cast_pos.mpr hδ
  have hδvR : (δ:ℝ) < v := Rat.cast_lt.mpr hδv
  let s : Stage X := ⟨W,a.f,a.projective,R.fac,R.L,R.G+(δ:ℝ) • C,C,
    (hDlt (δ:ℝ) ⟨le_rfl,hδvR.le⟩).1⟩
  let y : ℝ := (v:ℝ)-(δ:ℝ)
  have hy : 0 < y := sub_pos.mpr hδvR
  have hyEq : s.B+y • s.C = R.G+(v:ℝ) • C := by
    change R.G+(δ:ℝ) • C+y • C = R.G+(v:ℝ) • C
    rw [add_assoc, ← add_smul, show (δ:ℝ)+y = (v:ℝ) by unfold y; ring]
  have hLC : LC s.K (s.B+y • s.C) := by
    rw [hyEq]
    exact (hDlt (v:ℝ) ⟨hδvR.le,le_rfl⟩).1.1
  have hn : Nef s.π (s.D+y • s.C) := by
    change Nef a.f (s.K+s.B+y • s.C)
    rw [add_assoc,hyEq]
    exact Session5.nefOfAmple (by simpa only [s,add_assoc] using hAmple)
  have hJ' (Q : Prime W) (hQ : (m • J) Q ≠ 0) : Exceptional a Q := by
    refine (hJSupp Q).mp (fun hz => hQ ?_)
    simp [hz]
  have hLin' : RelLinEq a.f s.C (-(m • J)) := by
    simpa only [s, smul_neg] using hLin
  let initial : MarkedFloorStage X K B (δ:ℝ) :=
    ⟨s,a,rfl,R,rfl,rfl,hC,⟨δ,hδR,hFrac⟩,m • J,hJ',hLin',hReserve,y,hy,hLC,hn⟩
  obtain ⟨r,u,he,hule,huy,ht,hneg⟩ := floorRunOfSuccessors
    (fun P : MarkedFloorStage X K B (δ:ℝ) => P.stage) (fun P => P.upper)
    (nextMarkedFloorStage_through_char hp hr h hf hkeep hflip hNext hδR.le) initial
  have hU : (δ:ℝ)+u ∈ Set.Icc (δ:ℝ) (v:ℝ) := by
    change (δ:ℝ) ≤ (δ:ℝ)+u ∧ (δ:ℝ)+u ≤ (v:ℝ)
    have hh : u ≤ y := huy
    constructor <;> dsimp [y] at hh <;> linarith
  obtain ⟨hLimit,hA⟩ := hDlt ((δ:ℝ)+u) hU
  have hEq : s.B+u • s.C = R.G+((δ:ℝ)+u) • C := by
    change R.G+(δ:ℝ) • C+u • C = R.G+((δ:ℝ)+u) • C
    rw [add_assoc, add_smul]
  change r.s 0 = s at he
  refine ⟨r,u,?_,?_,ht,?_,?_,hneg⟩
  · rw [he]
    exact ⟨hr.1,by change topologicalKrullDim W.S < (↑(p+1 : ℕ) : WithBot ℕ∞); rw [dimensionOfModification a]; exact hr.2⟩
  · change 0 ≤ (r.s 0).C ∧ ∃ η : ℝ, 0 < η ∧ η • (r.s 0).C ≤ Fraction (r.s 0).B
    rw [he]
    exact ⟨hC,δ,hδR,hFrac⟩
  · rw [he,hEq]
    exact hLimit
  · rw [he,hEq]
    exact hA

theorem infiniteRunOfPositiveByFloorLength_through_char {p : ℕ} [CharP k p] (hp : p.Prime) (hr : ThroughChar p X)
    (h : SubPair K B) (hb : IsBoundary B) (hRat : RationalDiv B) (hf : QFactorial X ∨ LC K B)
    (hkeep : ∀ (T : Variety k) (a : Modification T X) (R : FullFloor a K B),
      ∃ Q, 0 < R.error Q) (hflip : FloorFlipInput_through_char (p := p) X) :
    ∃ (r : Run X) (u : ℝ), ThroughChar p (r.s 0).X ∧ r.Controlled ∧
      Tendsto r.u atTop (nhds u) ∧ Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) ∧
      AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) ∧ ∀ i, (r.w i).FloorNegative :=
  infiniteRunOfPositiveWith_through_char hp hr h hb hRat hf hkeep hflip
    (fun s hr v hv _ hC hCtl hn hNeg hFloor hFlip =>
      nextReservedFloorWall_through_char (U := X) hp s hr v hv hC hCtl hn hNeg hFloor hFlip)

end BCHM.Session4
end
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
universe u
namespace BCHM.Bounded.OrdinaryMarks
open Session4 Graphs

/-- For a rational lc pair of dimension p the floor construction can
only fail at a small contraction. The entire run has a dlt limit and
an ample fractional part, so termination needs only lower dimensions. -/
theorem noFloorFailure {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hflip : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k),
      FloorFlipInput_through_char (p := p) X) : ¬ FloorFailure.{u} p := by
  intro h
  obtain ⟨k,hk,ha,hchar,X,K,B,_,hd,hb,hr,_,_,_,_,_,_,hn⟩ := h.noCrepantModel hp
  have hr' : ThroughChar p X := ⟨h5,hd.trans_lt (by exact_mod_cast Nat.lt_succ_self p)⟩
  have pos (Y : Variety k) (a : Modification Y X) (R : ExceptionalSteps.FullFloor a K B) :
      ∃ E, 0 < R.error E := by
    obtain ⟨E,_,he⟩ := (hn Y a R).2
    exact ⟨E,he⟩
  obtain ⟨r,u,ht,hc,hu,hdlt,hA,hneg⟩ :=
    infiniteRunOfPositiveByFloorLength_through_char hp hr' hb.2.1 ⟨hb.1,hb.2.bound⟩ hr
      (.inr hb) pos (hflip k X)
  obtain ⟨n,hn⟩ := dimensionNatural (r.s 0).X
  have hn' := ht.bound hn
  have ih : Through.{u} p (n-1) := byDimension p (n-1) hp (by omega)
  exact stopAtCharacteristic hp ih r ht hn hc u hu hdlt hA hneg

end BCHM.Bounded.OrdinaryMarks
end
