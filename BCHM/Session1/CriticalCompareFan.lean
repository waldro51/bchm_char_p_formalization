module

public import BCHM.Session1.CriticalCompareFloor
public import BCHM.Session1.CriticalGeneration
public import BCHM.Session2.WallZero
public import BCHM.Session2.AxisGlobal
public import BCHM.Session2.WallCurrent
public import BCHM.Session2.ResolutionWallExists
public import BCHM.Session2.ComparisonWall
public import BCHM.Session2.ResolutionCrossing
import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session2.ResolutionPencilExtension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import BCHM.Session2.WallCoordinates
import BCHM.Session2.AxisNear
import BCHM.Session2.AxisShift
import BCHM.Session2.WallOverlap
import BCHM.Session2.WallInterior
import BCHM.Session2.FinalFan
import BCHM.Session2.ResolutionPencilGlobal
import BCHM.GraphsSteps
import BCHM.Session2.WallContraction
import BCHM.Session2.ResolutionFanStarts
import BCHM.Session5.MovContractions
import BCHM.Session2.ResolutionNormalGenerated

/-! The fan construction in ambient dimension p. At the walls,
generation reduces to the smaller dimensional normalized prime. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {p : ℕ} [CharP k p] {m : ℕ} {F : Fan m} {i : Fin m}
  {R : FanModel F W}

theorem markingCritical (hp : p.Prime) (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hc : Retained C) : ∃ (S : Side C D.S) (G : Cut C), Nonempty (Marked S G) := by
  obtain ⟨S,U,E,F,h,hs,hu⟩ := pltTargetsCritical hp hd hn C hc
  obtain ⟨G,⟨E',ν,_,ho,_,_,_,_,hh⟩,_,_⟩ := identifyCuts hc S U E F h hs hu
  have he : E = E' := by
    obtain ⟨s,hs',h1⟩ := h.2.2.1
    obtain ⟨s',hs'',h2⟩ := ho
    rw [restrictUnique hs' hs''] at h1
    have hz := (h1.2 E).trans (h2.2 E).symm
    by_contra hne
    simp [Prime.divisor,Ne.symm hne] at hz
  exact ⟨S,G,⟨⟨h.1,E',ν,ho,by rw [← he];exact hs.2.1,hh⟩⟩⟩

theorem oppositeCritical (hp : p.Prime) (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (C : Crossing D) (pos : 0 < D.ρ) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ R : FanModel F W, Starts C R → ∀ A : WallMap R i,
        FinitelyGeneratedOver A.g.f (R.E i.castSucc).divisor := by
  have hc := retainedCrossingCritical hp hd hn C pos.le
  obtain ⟨S,G,⟨M⟩⟩ := markingCritical hp hd hn hc
  obtain ⟨n,hn,hc',hg⟩ := initialWeight C M.valid
  have hl := PencilReturn.liftInTwoCritical hp hd S.ν D.dlt
    (by simp [Prime.divisor,D.distinct.symm,D.floor.2.1])
  refine ⟨n*C.h,fun m F i hi hv R h A => firstChart hr pos.le hc hi h A ?_⟩
  obtain ⟨q,a⟩ := initialMap h
  exact fun _ B => positiveChart hp pos M hl hn hc' hg hi hv a B

end BCHM.Comparison.WallChart
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session1 Session3 Session4 PencilReturn
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {U : Puncture D} {C : Crossing D} {S : Side C D.S} {n r : ℕ}
namespace SmallModel
variable (R : SmallModel U)
attribute [local instance] hj affine

theorem inRangeCritical {p : ℕ} (hd : ThroughChar p X) : ThroughChar p R.Z := by
  have := finiteTypeStructure W
  have heq : topologicalKrullDim W.S = topologicalKrullDim R.V.S :=
    (topologicalKrullDim_eq_of_isOpen k W.S W.toSpec _ R.j.isOpenEmbedding.isOpen_range
      (Set.range_nonempty R.j)).trans
      R.j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm
  refine ⟨hd.1,?_⟩
  rw [dimensionOfModification R.a,← heq,← dimensionOfModification D.f]
  exact hd.2

include R in
theorem liftedCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (hs : S.Valid) (hn : 0 < n) (s : Fin r → S.U.F) (hs' : ∀ i, s i ≠ 0)
    (hsec : ∀ i, S.field (s i) ∈ Sections (n • S.H)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ f, Away C (n*d) f ∧ RestrictsFunction S.ν.ι f (s i ^ d) := by
  obtain ⟨M,hM⟩ := R.matched C.P
  have ha := R.ampleWeight hM
  have hF := R.cartier (primeIntegral _) R.ample
  have hzero : M R.F = 0 := by rw [← hM _ _ R.floor];exact avoidsAt C.avoids.1 (axes C).1
  obtain ⟨L,G,hg,he⟩ := R.boundary
  obtain ⟨N,_⟩ := reducedPrime R.F
  let ν := N.comparison
  have hl := liftInTwoCritical hp (R.inRangeCritical hd) ν hg he
  obtain ⟨H,hH,_⟩ := restrictionExists R.normal ν (R.cartier (R.integral hM) ha) hzero
  let A := R.source hM
  choose t ht using fun i => A.paired ν S (s i)
  have ht' (i) := A.nonzero ν (ht i) (hs' i)
  obtain ⟨d,hd',h⟩ := globalSections hp R.a R.normal R.affine ha ν hl hF hzero hH t ht' hn
    (fun i => sectionOn.mpr (fun y _ => A.transfers ν (ht i) hs hn (hsec i) hH y))
  refine ⟨d,hd',fun i => ?_⟩
  obtain ⟨u,hu,hu'⟩ := h i
  obtain ⟨f,rfl⟩ := A.field.surjective u
  have hf := A.backward ν (A.powers ν (ht i) d) hu'
  have hf0 : f ≠ 0 := by
    intro hz
    rw [hz] at hf
    exact pow_ne_zero _ (hs' i) (restrictUnique hf
      (show RestrictsFunction S.ν.ι 0 0 from ⟨0,map_zero _,map_zero (S.ν.ι.stalkMap _).hom⟩))
  exact ⟨f,R.away hM f hf0 hu,hf⟩

end SmallModel
end BCHM.Comparison.WallChart
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {S : Side C D.S} {n r : ℕ}

theorem familyCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (h : D.ρ = 0) (off : OffSecond D) (hs : S.Valid) : Nonempty (Family S) := by
  obtain ⟨U⟩ := puncture h
  obtain ⟨R⟩ := model U off
  obtain ⟨n,hn,hc,hg⟩ := initialWeight C hs
  obtain ⟨r,s,hz,hsec,hgen⟩ := chooseNonzero S hg
  obtain ⟨d,hd',h⟩ := R.liftedCritical hp hd hs hn s hz hsec
  exact familyOfLift hs hn hc hg.1 s hsec hgen
    (PencilReturn.liftInTwoCritical hp hd S.ν D.dlt
      (by simp [Prime.divisor,D.distinct.symm,D.floor.2.1])) d hd' h

end BCHM.Comparison.WallChart
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {S : Side C D.S} {G : Cut C} {m : ℕ} {F : Fan m} {i : Fin m}
  {R : FanModel F W} {B : View R i Y} {q : Modification R.Y X}

theorem zeroSlopeCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (hn : 3 ≤ topologicalKrullDim X.S) (hr : RankOne D.f.f) (C : Crossing D)
    (h : D.ρ = 0) (off : OffSecond D) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ R : FanModel F W, Starts C R → ∀ A : WallMap R i,
        FinitelyGeneratedOver A.g.f (R.E i.castSucc).divisor := by
  have hc := retainedCrossingCritical hp hd hn C h.ge
  obtain ⟨S,G,⟨M⟩⟩ := markingCritical hp hd hn hc
  obtain ⟨H⟩ := familyCritical hp hd h off M.valid
  refine ⟨H.bound,fun m F i hi hv R h' A => firstChart hr h.ge hc hi h' A ?_⟩
  obtain ⟨q,a⟩ := initialMap h'
  exact fun _ B => zeroChart h.ge M H hi hv a B

end BCHM.Comparison.WallChart
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {i : Fin m}

theorem liftAxisCritical {p : ℕ} [CharP k p] (hp : p.Prime) (hd : ThroughChar p X)
    (s : WallStart.Frame D U)
    (μ : Normalization (U.E i.castSucc) Z)
    (hz : L (U.E i.castSucc) = 0) (A : Source S G n)
    (hc : Compared L A μ) (x : U.Y.S) (he : (U.E i.castSucc).val ⤳ x) :
    PencilReturn.At (U.E i.castSucc) L (fun j => image U D (A.f j)) n x := by
  have hr : ThroughChar p U.Y := by
    refine ⟨hd.1,?_⟩
    rw [Session4.dimensionOfModification U.f,← Session4.dimensionOfModification D.f]
    exact hd.2
  have hE : ((∑ j, (U.E j).divisor) + s.B) (U.E i.castSucc) = 1 := by
    rw [Finsupp.add_apply,s.small.2.1,add_zero,Finsupp.finsetSum_apply,
      Finset.sum_eq_single i.castSucc]
    · simp [Prime.divisor]
    · intro j _ hj
      simp [Prime.divisor,U.distinct.ne hj]
    · simp
  obtain ⟨M,v,hM,hv,h⟩ := hc
  have hy := s.dlt.1.2.1.1
  have hl := PencilReturn.liftInTwoCritical hp hr μ s.dlt hE
  refine restore hy μ v hv h ?_
  intro m b t ht hres hg
  exact PencilReturn.At.ofChart hp hy μ hl (U.fac _ (primeIntegral _))
    (PencilReturn.image μ) hz hM t ht hres hg.1 hg.2 x he.mem_closure

end BCHM.Comparison.Axis
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Y Z : Variety k} {D : TwoFloors X W}
  {m n : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {q : Modification R.Y X}
  {L : Divisor U.Y} {G : Cut C} {S : Side C D.S} {i : Fin m}
variable {p : ℕ} [CharP k p]

theorem completeCritical (hp : p.Prime) (hd : ThroughChar p X)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C) (hg : G.Valid)
    (M : WallChart.Marked S G) (hn : 0 < n) (A : Source S G n)
    (U : FanModel F W) (ht : Reached C (Fin.last m) U) :
    GeneratedOn U.total (support U.total) := by
  obtain ⟨s⟩ := stateOfReached hr pos hc ht
  have hy := s.dlt.1.2.1.1
  obtain ⟨R,h₀,tr,hv⟩ := originChart hr pos hc ht
  obtain ⟨q,a⟩ := initialMap h₀
  obtain ⟨L,hl⟩ := oldFrame C U
  let E (i : Fin m) := U.E i.castSucc
  let b (j : Fin A.r) := image U D (A.f j)
  have hq := WallPair.index hl
  have hz (i : Fin m) : L (E i) = 0 := hl.zero a tr i.castSucc
  have ha (i : Fin m) (x : U.Y.S) (he : (E i).val ⤳ x) : PencilReturn.At (E i) L b n x := by
    obtain ⟨N,_⟩ := reducedPrime (U.E i.castSucc)
    exact liftAxisCritical hp hd s.toFrame N.comparison (hz i) A
      (onAxis s ht pos hc hg M A a tr hl hv N.comparison) x he
  have hs (i j : Fin m) (hij : i.val + 1 = j.val) (t : Fin A.r) :
      Agrees (E i) (E j) L (b t) := by
    have he : j.castSucc = i.succ := Fin.ext hij.symm
    unfold E
    rw [he]
    intro y hi hj hm
    have hc' := overlapCodim U hy s.dlt.1.2.1.2.1 i hi hj hm
    have he' := centerOfOverlap hp hr pos hc U ht i hc' hi hj
    exact regularity hc hy a tr hl he' (A.reg t)
  apply shift (D := L) (t := image U D C.t) hl
  refine unionGeneration (b := b) hy hq hn hz (Graphs.support_closed _) (cover U) ?_
  exact fun x hx => gather hp hy hq (fun i j h => U.apart i.castSucc j.castSucc h) hz hs
    (fun i => ha i x) (cover U x hx)

theorem generatedCritical (hp : p.Prime) (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (U : FanModel F W) (ht : Reached C (Fin.last m) U) :
    GeneratedOn U.total (support U.total) := by
  obtain ⟨S,T,E,B,h,hs,ht'⟩ := pltTargetsCritical hp hd hn C hc
  obtain ⟨G,hG,_,hg⟩ := identifyCuts hc S T E B h hs ht'
  obtain ⟨n,hn',hS,_⟩ := sourceWeight G S T hg h.1 h.2.1
  obtain ⟨A,hm,_⟩ := markedSide hc hg h.1 hG
  obtain ⟨J⟩ := source A hS
  let M : WallChart.Marked S G := ⟨A.valid,A.E,A.ν,hm,A.avoids,A.compatible⟩
  exact completeCritical hp hd hr pos hc hg M hn' J U ht

end BCHM.Comparison.Axis
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ}
variable {D : TwoFloors X W} {C : Crossing D} {F : Fan m}
section FanSteps
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ)
include alg ch hp hd hn hr pos

theorem oppositeInitialCritical (C : Crossing D) (h : 0 < D.ρ) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
  exact WallChart.oppositeCritical hp hd hn hr C h

theorem zeroInitialCritical (C : Crossing D) (h : D.ρ = 0) (off : OffSecond D) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 → N ≤ (F.v i.succ).1 →
      ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
  exact WallChart.zeroSlopeCritical hp hd hn hr C h off

theorem interiorJetsCritical (hc : Retained C) (G : Cut C) (hg : G.Valid)
    (R : Side C D.S) (U : Side C D.A) (hs : G.OnSide R 0 1 C.u) (ha : G.OnSide U 1 0 C.t)
    (hr' : R.Valid) (hu : U.Valid) (b : ℕ) (hb : 0 < b)
    (hS : SourceWeight G R b) (hA : SourceWeight G U b)
    (i : Fin m) (hi : 0 < i.val) (T : FanModel F W)
    (ht : Reached C i.castSucc T) (A : WallMap T i) :
    IsIso A.g.f ∨ ∃ (Y : Variety k) (j : Y.S ⟶ A.V.S) (B : WallBase Y),
      IsOpenImmersion j ∧ j ≫ A.V.toSpec = Y.toSpec ∧
      (∀ y : A.V.S, ¬IsoAt A.g.f y → y ∈ Set.range (⇑j)) ∧
      j B.E.val = A.g.f (T.E i.castSucc).val ∧
      (B.d : ℚ) / B.e = slope D.ρ (F.v i.succ) ∧
      B.Jets b (max (F.v i.castSucc).1 (F.v i.castSucc).2) := by
  exact WallChart.interior hr pos hc G hg R U hs ha hr' hu b hb hS hA i hi T ht A

theorem finalAxesCritical (hc : Retained C) (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) : GeneratedOn T.total (support T.total) := by
  exact Axis.generatedCritical hp hd hn hr pos hc T ht

theorem finalNefCritical (hc : Retained C) (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) :
    Nef T.f.f T.total ∧ ∃ E : Divisor T.Y, QCartier E ∧ 0 ≤ E ∧
      support E = support T.total ∧ Ample T.f.f (T.total-E) := by
  have hgen := finalAxesCritical hp hd hn hr pos hc T ht
  obtain ⟨R,_,rfl,hN,hstep⟩ := ht
  have hm := F.size
  let i : Fin m := ⟨m-1,by omega⟩
  have hi : i.succ = Fin.last m := by ext; simp [i]; omega
  have ha := hstep i (Fin.castSucc_lt_last _)
  rw [hi] at ha
  exact FinalFan.last _ _ i hi (hN _ (Fin.le_last _)) (hN _ le_rfl) ha hgen

end FanSteps
end BCHM.Comparison
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {m : ℕ} {F : Fan m} {p : ℕ} [CharP k p]

theorem WallPair.currentCritical (hp : p.Prime) (range : ThroughChar p X)
    (hd : 3 ≤ topologicalKrullDim X.S) (_rank : RankOne D.f.f) (pos : 0 ≤ D.ρ)
    (hc : Retained C) (i : Fin m) (T : FanModel F W) (ht : Reached C i.castSucc T)
    (A : WallMap T i) (U : FanModel F W) (R : WallPair A U) :
    ∀ Q : Curve U.Y, Q.Vertical U.f.f → Set.range (⇑Q.f) ⊆ (U.E i.castSucc).locus →
      0 ≤ degree Q U.total := by
  have ht' : IsNormal T.Y.S := by
    obtain ⟨B,_,rfl,h,_⟩ := ht
    exact h _ le_rfl
  obtain ⟨O,ho,tr⟩ := origin ht
  obtain ⟨q,a⟩ := initialMap ho
  have tr' := tr.trans R.tracks
  obtain ⟨L,hl⟩ := oldFrame C U
  obtain ⟨M,_⟩ := reducedPrime (U.E i.castSucc)
  intro Q hv hq
  apply R.total hl Q hv
  by_cases hi : i.val = 0
  · have := D.affine
    obtain ⟨S,G,⟨J⟩⟩ := markingCritical hp range hd hc
    obtain ⟨Y,_,H,_⟩ := view A ht' tr
    obtain ⟨P⟩ := polar H C
    exact R.first ht' a tr' hl hi J P M.comparison Q hq
  obtain ⟨S,V,E,B,h,hs,hv'⟩ := pltTargetsCritical hp range hd C hc
  obtain ⟨G,_,_,hg⟩ := identifyCuts hc S V E B h hs hv'
  obtain ⟨y,hy,hl',hr'⟩ := WallChart.adjacent a i
  let J : WallChart.Joint C O q i := ⟨a,Nat.pos_of_ne_zero hi,y,hy,hl',hr'⟩
  obtain ⟨N,_⟩ := reducedPrime (O.E i.castSucc)
  obtain ⟨K⟩ := WallChart.Joint.coordinates hg J N.comparison
  let j : Fin m := ⟨i.val-1,by omega⟩
  have hj : j.succ = i.castSucc := Fin.ext (by simp [j];omega)
  exact R.interior ht' (slopeNonneg _ pos) hc hg K hj tr' hl M.comparison Q hq

end BCHM.Comparison
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallPair
open Session1 FanDescent
variable {k : Type u} [Field k] {X Y V W : Variety k}
    {m : ℕ} {F : Fan m} {T : FanModel F W} {i : Fin m}
variable [IsAlgClosed k] {p : ℕ} [CharP k p]

private theorem sourceCritical (hp : p.Prime) (hd : ThroughChar p T.Y) (A : WallChart.Datum T i)
    (L : WallNumbers.Test F i T.Y W) (he : L.E = T.E) (hl : L.L = -T.total) :
    Source A.g (T.E i.castSucc) := by
  have hy := L.dlt.1.2.1.1
  refine ⟨hy,A.proper.2.1.2.1,T.fac,A.proper.1,A.proper.2.2,A.negative.2,fun H hq hz => ?_⟩
  have hn := (nefCurveCriterion A.g.f A.g.projective hy H
    (realCartierOfFactorial T.fac _)).mpr fun C h => (hz C h).ge
  have ha : Ample A.g.f L.L := hl.symm ▸ A.negative.1
  let B := (∑ j, (L.E j).divisor) + L.B
  have hadj : Ample A.g.f (-(L.K + B)) := by
    have hp' : QPrincipal (-(L.K + B + (L.κ : ℝ) • L.L)) := by
      have hQ : QPrincipal (L.K + B + (L.κ : ℝ) • L.L) := by
        unfold B
        rw [← add_assoc L.K]
        exact L.adjoint
      obtain ⟨n,t,hn,ht⟩ := hQ
      refine ⟨n,t⁻¹,hn,inv_ne_zero ht.1,fun P => ?_⟩
      rw [smul_neg,Finsupp.neg_apply,show (n • (L.K + B + (L.κ : ℝ) • L.L)) P = _ from ht.2 P]
      simp only [ord,Scheme.ord_inv,Int.cast_neg]
    convert ampleTranslate A.g hy _ _ (scaled A.g ha (L.κ : ℝ) (by exact_mod_cast L.positive)) hp' using 1
    abel
  have hE : Ample A.g.f (-(L.E i.castSucc).divisor) := by rw [he];exact A.negative.2
  refine Graphs.criticalGenerateFloor hp hd T.fac A.g.f A.g.projective L.K B H L.dlt
    (L.E i.castSucc) (WallNumbers.floor L) hq hn ?_ 1 one_pos ?_
  · simpa only [sub_eq_add_neg,add_comm] using ampleAddNef _ A.g.projective hy _ _ hadj hn
  · simpa [sub_eq_add_neg,add_comm] using ampleAddNef _ A.g.projective hy _ _ hE hn

variable {D : TwoFloors X W} {C : Crossing D}

theorem oppositeCritical (hp : p.Prime) (range : ThroughChar p X) (D : TwoFloors X W)
    (A : WallChart.Datum T i) (L : WallNumbers.Test F i T.Y W)
    (he : L.E = T.E) (hl : L.L = -T.total) (hadj : AdjacentFibres A)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor) :
    ∃ U : FanModel F W, Nonempty (A.Opposite U) := by
  have hdim : ThroughChar p T.Y := by
    refine ⟨range.1,?_⟩
    rw [Session4.dimensionOfModification T.f,← Session4.dimensionOfModification D.f]
    exact range.2
  have hs := sourceCritical hp hdim A L he hl
  obtain ⟨R,hR,_⟩ := pushforwardUnique A.g hs.base hs.normal (T.E i.castSucc).divisor
  have hi : IntegralDiv R := by
    intro P
    obtain ⟨Q,hQ,_⟩ := A.g.primeOver hs.base P
    rw [← hR P Q hQ]
    exact primeIntegral _ Q
  obtain ⟨Y,b,G,hy,hb,hg,ha⟩ := PencilReturn.globalModel A.g hs.base hs.small hi hR h
  refine transport A hadj hs b hy hb G ?_ ha
  intro P Q he
  let L : Prime A.V := ⟨_,hb Q⟩
  exact (hR L P he).trans (hg L Q rfl).symm

theorem existsCritical (hp : p.Prime) (range : ThroughChar p X) (_hd : 3 ≤ topologicalKrullDim X.S)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    (i : Fin m) (T : FanModel F W) (ht : Reached C i.castSucc T) (A : WallMap T i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor) :
    ∃ U : FanModel F W, Nonempty (WallPair A U) := by
  obtain ⟨s⟩ := stateOfReached rank pos hc ht
  have ha := adjacentFibresOfCover (WallChart.datum A) s.dlt.1.2.1.1 (WallChart.covers A s pos)
  obtain ⟨U,⟨R⟩⟩ := oppositeCritical hp range D (WallChart.datum A) (WallNumbers.standard (s.stage pos))
    rfl rfl ha h
  exact ⟨U,⟨⟨R.target,R.h,R.comm,R.small,R.contr,R.ample,R.same⟩⟩⟩

end BCHM.Comparison.WallPair
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ}

theorem WallNumbers.contractCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (F : Fan m) (i : Fin m) (A : WallNumbers.Test F i X W) (hr : RationalDiv A.H) :
    SemiampleQ A.π.f A.H ∧
    ∃ (U : Variety k) (g : Modification X U) (h : Modification U W) (M : Divisor U),
      g.f ≫ h.f = A.π.f ∧ Small g ∧ Contraction g.f ∧
      Ample h.f M ∧ PullsTo g M A.H ∧
      (IsIso g.f ∨ RankOne g.f) ∧ Ample g.f A.L ∧ Ample g.f (-(A.E i.castSucc).divisor) := by
  have hx := A.dlt.1.2.1.1
  have hs : SemiampleQ A.π.f A.H := by
    obtain ⟨n,hn,ha,hf⟩ := WallNumbers.margins A
    have hq : QCartier (n • A.H) := by
      obtain ⟨d,hd,hc⟩ := Session4.rationalCartierOfReal
        (realCartierOfFactorial A.factorial _) hr
      exact ⟨d,hd,by rw [smul_comm d n]; exact cartierNat hc _⟩
    obtain ⟨d,hd,hg⟩ := Graphs.criticalGenerateFloor hp range A.factorial A.π.f A.π.projective _ _ _
      A.dlt (A.E i.castSucc) (WallNumbers.floor A) hq (WallNumbers.scaleNef A n)
      ha 1 one_pos (by simpa using hf)
    exact ⟨d*n,Nat.mul_pos hd hn,by rwa [mul_smul]⟩
  obtain ⟨Y,g,v,hy,he,hh⟩ := FanBase.joint A.π hx (fun _ : Fin 1 => A.H)
    (fun _ => hs)
  obtain ⟨M,hm,hw⟩ := hh (fun _ => 1) (fun _ => one_pos)
  rw [Fin.sum_univ_one,one_smul] at hw
  have hg := NV.contractionOfModification g hy
  refine ⟨hs,Y,g,v,M,he,WallNumbers.small A g v hy he hm hw,hg,hm,hw,?_,
    WallNumbers.positive A g v hy he hm hw⟩
  by_cases hc : ∃ C : Curve X, C.Vertical g.f
  · obtain ⟨C,hC⟩ := hc
    exact Or.inr (WallNumbers.rank A g v hy he hm hw C hC)
  left
  obtain ⟨e,he',_⟩ := Graphs.commonStein g (.identity X) hg
    (NV.contractionOfModification _ hx) v.f A.π.f v.projective A.π.projective
    (by change g.f ≫ v.f = 𝟙 X.S ≫ A.π.f; rw [Category.id_comp,he])
    (fun C => ⟨fun h => (hc ⟨C,h⟩).elim,fun h x y => congrArg g.f (h x y)⟩)
  change g.f ≫ e.hom = 𝟙 X.S at he'
  have : g.f = e.inv := by rw [← cancel_mono e.hom,he',Iso.inv_hom_id]
  rw [this]
  infer_instance

theorem wallContractionCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (F : Fan m) (i : Fin m) (A : Stage F i X W) :
    SemiampleQ A.π.f (wall F A.E i) ∧
    ∃ (U : Variety k) (g : Modification X U) (h : Modification U W) (M : Divisor U),
      g.f ≫ h.f = A.π.f ∧ Small g ∧ Contraction g.f ∧
      Ample h.f M ∧ PullsTo g M (wall F A.E i) ∧
      (IsIso g.f ∨ RankOne g.f) ∧ Ample g.f A.L ∧ Ample g.f (-(A.E i.castSucc).divisor) := by
  let T : FanModel F W := ⟨X,A.π,A.factorial,A.E,A.distinct,A.disjoint⟩
  exact WallNumbers.contractCritical hp range F i (WallNumbers.standard A) (FinalFan.wallRational T i)

variable {D : TwoFloors X W} {C : Crossing D} {F : Fan m}
section FanSteps
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
    (hd : ThroughChar p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ)
include alg ch hp hd hn hr pos

theorem currentWallCritical (hc : Retained C) (i : Fin m) (T : FanModel F W)
    (ht : Reached C i.castSucc T) : Nonempty (WallMap T i) := by
  obtain ⟨s⟩ := stateOfReached hr pos hc ht
  have hdim : ThroughChar p T.Y := by
    refine ⟨hd.1,?_⟩
    rw [Session4.dimensionOfModification T.f,← Session4.dimensionOfModification D.f]
    exact hd.2
  obtain ⟨_,V,g,v,M,hg,hs,hc',ha,hp',hr',hl,he⟩ := wallContractionCritical hp hdim F i (s.stage pos)
  exact ⟨⟨V,g,v,M,hg,⟨hs,hc',hr'⟩,⟨ha,hp'⟩,hl,he⟩⟩

theorem passWallCritical (hc : Retained C) (i : Fin m) (T : FanModel F W)
    (ht : Reached C i.castSucc T) (A : WallMap T i)
    (h : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor) :
    ∃ U : FanModel F W, IsNormal U.Y.S ∧ Advances T U i := by
  obtain ⟨U,⟨R⟩⟩ := WallPair.existsCritical hp hd hn hr pos hc i T ht A h
  exact ⟨U,R.target,R.advance (WallPair.currentCritical hp hd hn hr pos hc i T ht A U R)⟩

end FanSteps

theorem firstWallCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D) (C : Crossing D) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 →
      N ≤ (F.v i.succ).1 →
      ∃ T U : FanModel F W, Starts C T ∧ Advances T U i := by
  have hc := retainedCrossingCritical hp range hd C pos
  obtain ⟨L,hL⟩ : ∃ L : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 →
      L ≤ (F.v i.succ).1 → ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
    rcases pos.eq_or_lt with hz | hp'
    · exact zeroInitialCritical hp range hd rank pos C hz.symm (off hz.symm)
    · exact oppositeInitialCritical hp range hd rank pos C hp'
  refine ⟨L,fun m F i hi hbound => ?_⟩
  obtain ⟨Y,a,E,K,B,hfac,hinj,hsep,h0,hLast,hCent,hs,ha,hK,hB,hZ,hdlt,hpull⟩ :=
    realizeFan C F
  obtain ⟨T,ht⟩ := FanBase.starts hp C F a E K B hfac hinj hsep h0 hLast hCent
    hs ha hK hB hZ hdlt hpull
  have hreach : Reached C i.castSucc T := by
    have hn : IsNormal T.Y.S := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hD,_⟩ := ht
      exact hD.1.2.1.1
    rw [show i.castSucc = 0 from Fin.ext hi]
    exact ⟨fun _ => T,ht,rfl,fun _ _ => hn,fun j hj => ((Fin.zero_le _).not_gt hj).elim⟩
  obtain ⟨A⟩ := currentWallCritical hp range hd rank pos hc i T hreach
  obtain ⟨U,_,had⟩ := passWallCritical hp range hd rank pos hc i T hreach A
    (hL m F i hi hbound T ht A)
  exact ⟨T,U,ht,had⟩

theorem orderedReachedCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D) (C : Crossing D) :
    ∃ N b : ℕ, ∀ (m : ℕ) (F : Fan m), Suitable D.ρ F N b →
      ∃ T : FanModel F W, Reached C (Fin.last m) T := by
  have hc := retainedCrossingCritical hp range hd C pos
  obtain ⟨G,hG⟩ := (twoFloorComparisonCritical hp range hd C).2.1 hc
  obtain ⟨R,U,hR,hU,hS,hA⟩ := hG.2.2.2.2.2.2
  obtain ⟨b,hb,hbS,hbA⟩ := sourceWeight G R U hG hR hU
  obtain ⟨N,hN⟩ := firstWallCritical hp range hd rank pos off C
  obtain ⟨L,hL⟩ : ∃ L : ℕ, ∀ (m : ℕ) (F : Fan m) (i : Fin m), i.val = 0 →
      L ≤ (F.v i.succ).1 → ∀ T : FanModel F W, Starts C T → ∀ A : WallMap T i,
        FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
    rcases pos.eq_or_lt with hz | hp'
    · exact zeroInitialCritical hp range hd rank pos C hz.symm (off hz.symm)
    · exact oppositeInitialCritical hp range hd rank pos C hp'
  refine ⟨max N L,b,fun m F hF => ?_⟩
  obtain ⟨⟨j,hj,hsize,_⟩,hbound⟩ := hF
  have hi (i : Fin m) (h : i.val = 0) : max N L ≤ (F.v i.succ).1 := by
    rw [show i.succ = j from Fin.ext (by simp [h,hj])]
    exact hsize
  have hm := F.size
  let z : Fin m := ⟨0,by omega⟩
  obtain ⟨T₀,_,h0,_⟩ := hN m F z rfl ((le_max_left _ _).trans (hi z rfl))
  have hreach (l : Fin (m+1)) : ∃ T : FanModel F W, Reached C l T := by
    induction l using Fin.induction with
    | zero =>
      have hn0 : IsNormal T₀.Y.S := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hdlt,_⟩ := h0
        exact hdlt.1.2.1.1
      exact ⟨T₀,fun _ => T₀,h0,rfl,fun _ _ => hn0,fun j hj => ((Fin.zero_le _).not_gt hj).elim⟩
    | succ i ih =>
      obtain ⟨T,hT⟩ := ih
      obtain ⟨A⟩ := currentWallCritical hp range hd rank pos hc i T hT
      have hx : IsNormal T.Y.S := by
        obtain ⟨_,_,rfl,hn,_⟩ := hT
        exact hn _ le_rfl
      have hfg : FinitelyGeneratedOver A.g.f (T.E i.castSucc).divisor := by
        by_cases hz : i.val = 0
        · have hstart : Starts C T := by
            obtain ⟨S,hS',rfl,_⟩ := hT
            rwa [show i.castSucc = 0 from Fin.ext hz]
          exact hL m F i hz ((le_max_right _ _).trans (hi i hz)) T hstart A
        have hi' := Nat.pos_of_ne_zero hz
        have hq := T.fac _ (primeIntegral (T.E i.castSucc))
        rcases interiorJetsCritical hp range hd rank pos hc G hG R U hS hA hR hU b hb hbS hbA
            i hi' T hT A with e|⟨Y,f,B,hf,_,hy,he,hc',hjets⟩
        · exact WallGeneration.ofIso A.g hx e _ hq
        have hmul : b * B.e ≤ max (F.v i.castSucc).1 (F.v i.castSucc).2 * B.d := by
          have h := hbound i hi'
          rw [← hc'] at h
          have hpos : (0 : ℚ) < B.d := by exact_mod_cast B.pos.1
          have hpos' : (0 : ℚ) < B.e := by exact_mod_cast B.pos.2
          have hlen := jetLength _ _ b (div_pos hpos hpos') h
          rw [div_div_eq_mul_div] at hlen
          exact_mod_cast ((div_lt_iff₀ hpos).mp hlen).le
        obtain ⟨n,hn⟩ := actualFromJets hp B b _ hjets hmul
        exact WallGeneration.overExceptional A.g hx A.proper.2.1.2.1 A.proper.1 _ hq f
          B.normal hy B.E he (generatedWall B _ (hn n le_rfl))
      obtain ⟨T',ht',had⟩ := passWallCritical hp range hd rank pos hc i T hT A hfg
      obtain ⟨S,hs,rfl,hn,ha⟩ := hT
      let S' := Function.update S i.succ T'
      have heq (j : Fin (m+1)) (hj : j ≤ i.castSucc) : S' j = S j :=
        Function.update_of_ne (ne_of_lt (hj.trans_lt (show i.castSucc < i.succ from Nat.lt_succ_self _))) _ _
      have hn' : S' i.succ = T' := Function.update_self ..
      refine ⟨T',S',by rwa [heq _ (Fin.zero_le _)],hn',fun j hj => ?_,fun j hj => ?_⟩
      · by_cases hj' : j = i.succ
        · rwa [hj',hn']
        have hjle : j ≤ i.castSucc := Nat.le_of_lt_succ
          (show j.val < i.val+1 from lt_of_le_of_ne hj (fun e => hj' (Fin.ext e)))
        rw [heq _ hjle]
        exact hn _ hjle
      · have hjle : j.castSucc ≤ i.castSucc :=
          Nat.le_of_lt_succ (show j.val < i.val+1 from hj)
        rw [heq _ hjle]
        by_cases hj' : j = i
        · subst j
          rwa [hn']
        have hlt : j.val < i.val := lt_of_le_of_ne (show j.val ≤ i.val from hjle)
          (fun e => hj' (Fin.ext e))
        rw [heq _ (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt hlt)]
        exact ha _ hlt
  exact hreach (Fin.last m)

end BCHM.Comparison
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W}

theorem finalGenerationReachedCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (pos : 0 ≤ D.ρ) {C : Crossing D} {m : ℕ} {F : Fan m} (T : FanModel F W)
    (ht : Reached C (Fin.last m) T) :
    Nef T.f.f T.total ∧ GeneratedOn T.total (support T.total) ∧ SemiampleQ T.f.f T.total := by
  have hn : IsNormal T.Y.S := by
    obtain ⟨_,_,rfl,hn,_⟩ := ht
    exact hn _ le_rfl
  have hc := retainedCrossingCritical hp range hd C pos
  obtain ⟨hnef,E,hq,he,hsupp,ha⟩ := finalNefCritical hp range hd rank pos hc T ht
  have hg := finalAxesCritical hp range hd rank pos hc T ht
  have hi : IntegralDiv T.total := by
    intro P
    choose n hn using fun i => primeIntegral (T.E i) P
    exact ⟨∑ i, ((F.v i).1 : ℤ) * n i,by
      simp [FanModel.total,Finset.sum_apply',nsmul_eq_mul,hn]⟩
  refine ⟨hnef,hg,?_⟩
  rw [← hsupp] at hg
  exact frobeniusExtension hp hn T.f.f T.f.projective D.affine T.total E
      (T.fac _ hi) hnef hq he ha hg

/-- Finite generation at a retained crossing with opposite or zero slopes, in ambient dimension at most p. -/
theorem singleFGCritical [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : ThroughChar p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X W)
    (rank : RankOne D.f.f) (pos : 0 ≤ D.ρ) (off : D.ρ = 0 → OffSecond D)
    (C : Crossing D) : FinitelyGeneratedOver D.f.f D.S.divisor := by
  obtain ⟨N,b,h⟩ := orderedReachedCritical hp range hd rank pos off C
  obtain ⟨m,F,j,hj,hj',hs⟩ := interiorRays D.ρ pos (2*b) (N+2*b+1) (by omega) (by omega)
  have hsuit : Suitable D.ρ F N b := by
    refine ⟨⟨j,hj,?_,by rw [hj']⟩,fun i hi => ?_⟩
    · rw [hj']
      dsimp
      omega
    · simpa using hs i hi
  obtain ⟨T,ht⟩ := h m F hsuit
  have hn : IsNormal T.Y.S := by
    obtain ⟨_,_,rfl,hn,_⟩ := ht
    exact hn _ le_rfl
  have hg := (finalGenerationReachedCritical hp range hd rank pos T ht).2.2
  have hfg := semiampleAlgebra T.f.projective hn _ hg
  obtain ⟨R,h0,rfl,_,hA⟩ := ht
  exact FanDescent.fromLastAlgebra R h0 (fun i => hA i (Fin.castSucc_lt_last i)) hfg

end BCHM.Comparison
end
end
