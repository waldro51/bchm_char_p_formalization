module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.ExFloorThresholdCore
import BCHM.Session3.GStepsLengthBelow

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical Pointwise
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}

theorem floorScalingThreshold {p : ℕ} [ind : InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hr : InScope p X) (hπ : ProjectiveOver π) (hf : QFactorial X)
    (K B C : Divisor X) {v : ℝ} (hv : 0 < v) (h : Dlt K B)
    (hC : 0 ≤ C) (hControl : ∃ δ : ℝ, 0 < δ ∧ δ • C ≤ Fraction B)
    (hn : Nef π (K+B+v • C)) (hNeg : ¬ Nef π (K+B))
    (hFloor : ∀ α, Extremal π α → α (K+B) < 0 → Graphs.SeesFloor B α) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ Nef π (K+B+t • C)} u ∧
      Extremal π α ∧ α (K+B) < 0 ∧ α (K+B+u • C) = 0 := by
  obtain ⟨n,hDim,_⟩ := h.1.2.1.2.1
  exact floorScalingThresholdOfLengths (n := n) hp hπ hf K B C hv h hC hControl hn hNeg hFloor
    (fun E hE α hα hF hα' => by
      have hn : 0 < n := by
        obtain ⟨P,_⟩ := hF
        exact posDimOfPrime hDim P
      exact Graphs.floorLengthOfThrough hp hr.inRange hDim (ind.lower n hn (hr.dim_le hDim))
        hf π hπ K E hE α hα hF hα')

end BCHM.Session4
end
end
