module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExFloorExtractionCore
public import BCHM.Session4.ExRayWall
import BCHM.Session4.ExFloorProgram

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K B : Divisor X}

/-- Exact extraction using only the prime-floor program. The shifted
program contracts unlisted positive errors and keeps the listed places. -/
theorem extractModelByFloor {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (h : KltPair K B) (F : Finset (Place X)) (hlow : ∀ v ∈ F, LowPlace K B v)
    (hFlip : FloorFlipInput (p := p) X) :
    ∃ (Y : Variety k) (b : Modification Y X) (L' H' : Divisor Y),
      QFactorial Y ∧ KltPair L' H' ∧ PushesTo b L' K ∧ PushesTo b H' B ∧
      PullsTo b (K+B) (L'+H') ∧ Extracts b F := by
  exact extractModelByFloorWith hp hr.inRange h F hlow (fun start he =>
    floorProgramInputOfFlip hp start (hr.of_le he.le) hFlip)

end BCHM.Session4
end
end
