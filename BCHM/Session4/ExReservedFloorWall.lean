module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExRayWallCore
import BCHM.Session4.ExFloorThreshold

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}

/-- When the scaling divisor has a fractional reserve, the next wall
uses only the length bound for rays negative on a floor prime. -/
theorem nextReservedFloorWall {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (s : Stage U)
    (hr : InScope p s.X) (v : ℝ) (hv : 0 < v)
    (hC : 0 ≤ s.C) (hControl : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hnef : Nef s.π (s.D+v • s.C)) (hn : ¬ Nef s.π s.D)
    (hFloor : ∀ α, Extremal s.π α → α s.D < 0 → Graphs.SeesFloor s.B α)
    (hFlip : ∀ (Z : Variety k) (f : Modification s.X Z), Contraction f.f → Small f → RankOne f.f →
      Ample f.f (-s.D) → ∀ P : Prime s.X, s.B P = 1 → Ample f.f (-P.divisor) →
      FlipExists f s.K s.B) :
    ∃ (u : ℝ) (t : Stage U) (w : Wall s t u), 0 < u ∧ u ≤ v ∧ w.FloorNegative ∧
      Nef t.π (t.D+u • t.C) := by
  obtain ⟨u,α,hu,huv,hleast,hα,hαneg,hwall⟩ :=
    floorScalingThreshold hp hr s.proj s.fac s.K s.B s.C hv s.pair hC hControl hnef hn hFloor
  obtain ⟨t,w,hw,ht⟩ := floorWallAtThreshold hp s hr u hleast.1.2 α hα hαneg hwall
    (hFloor α hα hαneg) hFlip
  exact ⟨u,t,w,hu,huv,hw,ht⟩

end BCHM.Session4
end
end
