module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExMarkedFloorRun
public import BCHM.Session4.ExRayWallCore
import BCHM.Session4.ExReservedFloorWall

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Session4
open ExceptionalSteps

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K B : Divisor X}

/-- The positive-run construction with the threshold justified by
adjunction to floor primes. -/
theorem infiniteRunOfPositiveByFloorLength {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (h : SubPair K B) (hb : IsBoundary B) (hRat : RationalDiv B) (hf : QFactorial X ∨ LC K B)
    (hkeep : ∀ (T : Variety k) (a : Modification T X) (R : FullFloor a K B),
      ∃ Q, 0 < R.error Q) (hflip : FloorFlipInput (p := p) X) :
    ∃ (r : Run X) (u : ℝ), InScope p (r.s 0).X ∧ r.Controlled ∧
      Tendsto r.u atTop (nhds u) ∧ Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) ∧
      AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) ∧ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨r,u,_,he,hc,hl,hd,ha,hn⟩ := infiniteRunOfPositiveWith hp hr.inRange h hb hRat hf hkeep
    (fun s _ he v hv _ hC hCtl hn hNeg hFloor =>
      nextReservedFloorWall hp s (hr.of_le he.le) v hv hC hCtl hn hNeg hFloor
        (fun Z f hc hs hR hn P hP hneg => hflip s Z f (hr.of_le he.le) hc hs hR hn P hP hneg))
  exact ⟨r,u,hr.of_le he.le,hc,hl,hd,ha,hn⟩

/-- For lc input the non-nef hypothesis already forces a positive
comparison coefficient. This is the lc case of the full-floor run. -/
theorem infiniteRunOfLCNonNef {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (h : SubPair K B) (hb : IsBoundary B) (hRat : RationalDiv B) (hlc : LC K B)
    (hn : ∀ (T : Variety k) (a : Modification T X) (R : FullFloor a K B), ¬ Nef a.f (R.L+R.G))
    (hFlip : FloorFlipInput (p := p) X) :
    ∃ (r : Run X) (u : ℝ), InScope p (r.s 0).X ∧ r.Controlled ∧
      Tendsto r.u atTop (nhds u) ∧ Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) ∧
      AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) ∧ ∀ i, (r.w i).FloorNegative :=
  infiniteRunOfPositiveByFloorLength hp hr h hb hRat (.inr hlc)
    (fun T a R => positiveFullErrorOfLCNonNef h hlc R (hn T a R)) hFlip

end BCHM.Session4
end
end
