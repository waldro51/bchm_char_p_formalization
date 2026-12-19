module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExRayWallGiven
import BCHM.Session3.GStepsLengthBelow
import BCHM.Session3.GStepsContract

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}

/-- A chosen negative floor ray at a nef threshold determines a marked
wall once the prime-floor flip is available. -/
theorem floorWallAtThreshold {p : ℕ} [ind : InductionBound.{u} p] [CharP k p] (hp : p.Prime) (s : Stage U)
    (hr : InScope p s.X) (u : ℝ) (hNef : Nef s.π (s.D+u • s.C))
    (α : CurveClass s.X) (hα : Extremal s.π α) (hαneg : α s.D < 0)
    (hwall : α (s.D+u • s.C) = 0) (hP : Graphs.SeesFloor s.B α)
    (hFlip : ∀ (Z : Variety k) (f : Modification s.X Z), Contraction f.f → Small f → RankOne f.f →
      Ample f.f (-s.D) → ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) →
      FlipExists f s.K s.B) :
    ∃ (t : Stage U) (w : Wall s t u), w.FloorNegative ∧ Nef t.π (t.D+u • t.C) := by
  obtain ⟨n,hdim,_⟩ := s.pair.1.2.1.2.1
  have hn : 0 < n := by
    obtain ⟨P,_⟩ := hP
    exact posDimOfPrime hdim P
  have ih := ind.lower n hn (hr.dim_le hdim)
  obtain ⟨C,hC,_,hOn,hneg,_⟩ :=
    Graphs.floorLengthOfThrough hp hr.inRange hdim ih s.fac s.π s.proj s.K s.B s.pair α hα hP hαneg
  exact floorWallFromContraction s u hNef α hα hαneg hwall hP
    (Graphs.contractFloorOfThrough hp hr.inRange s.fac hdim ih s.π s.proj s.K s.B s.pair α hα hP hαneg)
    ⟨C,hC,hOn,hneg⟩ hFlip

end BCHM.Session4
end
end
