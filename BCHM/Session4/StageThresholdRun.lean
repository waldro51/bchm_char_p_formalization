module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageThresholdProgram
public import BCHM.Session4.StageThresholdFloor
import BCHM.Session4.ExReservedFloorWall
import BCHM.Session4.ExFloorFlip
import BCHM.Session4.DirTermination

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
    {p : ℕ} [InductionBound.{u} p] [CharP k p]

/-- On every model over a factorial base the exceptional locus supports
an anti-ample divisor. Its support stays in the floor, so all walls can
be taken using only the negative-floor contraction and flip theorems. -/
theorem dltNefOverBirational (hp : p.Prime) (w : Modification W X)
    (hin : InScope p W) (hx : IsNormal X.S) (hf : QFactorial X)
    (hfac : QFactorial W) {K B H : Divisor W}
    (hB : Dlt K B) (he : ∀ P, Exceptional w P → B P = 1)
    (v : ℝ) (hv : 0 < v) (hH : 0 ≤ H)
    (hu : Nef w.f (K+B+v • H)) (ha : Ample w.f H)
    (hlimit : ∀ t ∈ Set.Icc 0 v, Dlt K (B+t • H) ∧ H ≤ Fraction (B+t • H)) :
    ∃ (φ : BirationalContraction w.f) (K' B' : Divisor φ.Y),
      QFactorial φ.Y ∧ Dlt K' B' ∧ Nef φ.ρ (K'+B') ∧
      TransformsTo φ K K' ∧ TransformsTo φ B B' ∧ Negative φ (K+B) (K'+B') := by
  refine dltNefOverBirationalWith (p := p) ?_ ?_ w hin.inRange hx hf hfac hB he v hv hH hu ha hlimit
  · intro s _ heq v hv _ hC hctl hn hneg hfloor
    exact nextReservedFloorWall hp s (hin.of_le (heq.trans (dimensionOfModification w).symm).le) v hv hC hctl hn hneg hfloor
      (fun Z f hc hs hrank ha P hP hneg =>
        primeFloorFlipInput hp X s Z f (hin.of_le (heq.trans (dimensionOfModification w).symm).le) hc hs hrank ha P hP hneg)
  · intro r _ heq hc u hu hd ha
    exact (directedTermination hp r (hin.of_le (heq.trans (dimensionOfModification w).symm).le) hc u hu hd ha).2

end BCHM.BPF
end
