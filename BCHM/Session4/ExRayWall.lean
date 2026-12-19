module

public import BCHM.Session4.InductionBound
public import BCHM.Types.Directed
public import BCHM.Types.Graphs
import BCHM.Graphs
import BCHM.Session4.ExFloorWall
import BCHM.Session4.ExThreshold
import BCHM.Session4.ExRationalLC
public import BCHM.Session4.ExRayWallCore
import BCHM.Session1.ProjectiveAmple
import BCHM.Session5.DescendTwists
import BCHM.Session5.Rational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
/-- A negative floor ray at the positive nef threshold gives one dlt wall.
The flip for a small prime-floor contraction is its geometric input. -/
theorem nextFloorWall {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (s : Stage U)
    (hr : InScope p s.X) (v : ℝ) (hv : 0 < v) (hLC : LC s.K (s.B+v • s.C))
    (hnef : Nef s.π (s.D+v • s.C)) (hn : ¬ Nef s.π s.D)
    (hFloor : ∀ α, Extremal s.π α → α s.D < 0 → ∃ P, s.B P = 1 ∧ α P.divisor < 0)
    (hFlip : ∀ (Z : Variety k) (f : Modification s.X Z), Contraction f.f → Small f → RankOne f.f →
      Ample f.f (-s.D) → ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) →
      FlipExists f s.K s.B) :
    ∃ (u : ℝ) (t : Stage U) (w : Wall s t u), 0 < u ∧ u ≤ v ∧ w.FloorNegative ∧
      Nef t.π (t.D+u • t.C) := by
  obtain ⟨u, α, hu, huv, hleast, hα, hαneg, hwall⟩ :=
    lcScalingThreshold hp hr s.proj s.K s.B s.C v hv s.pair.1 hLC hnef hn
  obtain ⟨t,w,hw,ht⟩ := floorWallAtThreshold hp s hr u hleast.1.2 α hα hαneg hwall
    (hFloor α hα hαneg) hFlip
  exact ⟨u,t,w,hu,huv,hw,ht⟩


end BCHM.Session4
end
end
