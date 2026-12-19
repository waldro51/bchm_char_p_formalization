module

public import BCHM.Session4.ExMarkedFloorRun
public import BCHM.Session4.InductionBound
import BCHM.Session4.ExFloorThresholdCore
import BCHM.Session4.ExFloorFlipGiven
import BCHM.Session4.ExRayWallGiven
import BCHM.Session4.DirSpreadCore
import BCHM.Session3.GStepsLengthBelow
import BCHM.Session3.GStepsContract

/-!
The full-floor modification during dimension induction. Only the
normalization of a negative floor prime needs the lower program.
Prime-floor flips on the current ambient dimension enter separately.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
    {p n : ℕ} [CharP k p] {K B : Divisor X}

theorem markedWallOfThrough (hp : p.Prime) (hd : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n) : MarkedWallInput (p := p) X := by
  intro s hs he v hv _ hC hctl hn hneg hfloor
  have hdim := he.trans hd
  obtain ⟨u,α,hu,huv,ht,hα,hαn,hwall⟩ :=
    floorScalingThresholdOfLengths (n := n) hp s.proj s.fac s.K s.B s.C hv s.pair
      hC hctl hn hneg hfloor (fun E => Graphs.floorLengthOfThrough hp hs hdim ih
        s.fac s.π s.proj s.K E)
  have hP := hfloor α hα hαn
  obtain ⟨C,hv',_,hon,hcn,_⟩ := Graphs.floorLengthOfThrough hp hs hdim ih
    s.fac s.π s.proj s.K s.B s.pair α hα hP hαn
  obtain ⟨t,w,hf,hN⟩ := floorWallFromContraction s u ht.1.2 α hα hαn hwall hP
    (Graphs.contractFloorOfThrough hp hs s.fac hdim ih s.π s.proj s.K s.B s.pair α hα hP hαn)
    ⟨C,hv',hon,hcn⟩ (fun Z f hc hsmall hr ha P hP hPn =>
      flipAlongFloorOfPrime hp f hc hsmall hr s.fac s.K s.B s.pair
        ⟨s.pair.1.1,s.pair.1.2.bound⟩ P hP hPn ha (flip hs hdim f P s.K))
  exact ⟨u,t,w,hu,huv,hf,hN⟩

theorem floorStopOfThrough (hp : p.Prime) (hd : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) : FloorStopInput p X := by
  intro r hr he hc u hu hD hA
  exact Directed.no_floor_run_of_through hp r hr ih (he.trans hd) hc hu hD hA

/-- A surviving positive error coefficient supplies the scaling reserve.
This version retains the starting dimension, as needed for the stopping
argument in the induction. -/
theorem infiniteRunOfThrough (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B) (hf : QFactorial X ∨ LC K B)
    (hn : ∀ (T : Variety k) (b : Modification T X) (R : ExceptionalSteps.FullFloor b K B),
      ¬ R.error ≤ 0) :
    ∃ (r : Run X) (u : ℝ), InRange p (r.s 0).X ∧
      topologicalKrullDim (r.s 0).X.S = topologicalKrullDim X.S ∧ r.Controlled ∧
      Tendsto r.u atTop (nhds u) ∧ Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) ∧
      AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) ∧ ∀ i, (r.w i).FloorNegative := by
  refine infiniteRunOfPositiveWith hp hr h hb hrat hf ?_ (markedWallOfThrough hp hd ih flip)
  intro T b R
  by_contra! hzero
  exact hn T b R hzero

/-- Nonpositive error suffices for the modification. An assumption of
positive error on every model supplies the uniform scaling reserve. -/
theorem dltModificationOfThrough (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1)) (flip : PrimeFloorAt k p n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B) (hf : QFactorial X ∨ LC K B) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G F : Divisor Y),
      QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      (∀ E, Exceptional a E → G E = 1) ∧ PullsTo a (K+B) (L+G+F) ∧
      0 ≤ F ∧ a.f '' support F ⊆ NonLocus K B ∧ (LC K B → F = 0) := by
  have hex : ∃ (T : Variety k) (b : Modification T X)
      (R : ExceptionalSteps.FullFloor b K B), R.error ≤ 0 := by
    by_contra hnone
    obtain ⟨r,u,hr',hdim,hc,hu,hd',ha,hneg⟩ :=
      infiniteRunOfThrough hp hr hd ih flip h hb hrat hf
        (fun T b R he => hnone ⟨T,b,R,he⟩)
    exact floorStopOfThrough hp hd ih r hr' hdim hc u hu hd' ha hneg
  obtain ⟨Y,a,R,hn⟩ := hex
  obtain ⟨he,hs,hz⟩ := ExceptionalSteps.finishFloor h R hn
  refine ⟨Y,a,R.L,R.G,-R.error,R.fac,R.dlt,R.canonical,R.boundary,R.floor,
    ?_,he,hs,fun hlc => by rw [hz hlc,neg_zero]⟩
  rw [ExceptionalSteps.FullFloor.error, ← sub_eq_add_neg, sub_sub_cancel]
  exact R.pull

end BCHM.Session4
end
