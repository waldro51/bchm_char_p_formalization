module

public import BCHM.Session4.FiniteLow

public import BCHM.Session4.Centre

public import BCHM.Session4.LiftLength

public import BCHM.Session4.Support

public import BCHM.Session4.Decompose

public import BCHM.Session4.Rays

public import BCHM.Session4.Places

public import BCHM.Bridge
public import BCHM.Adjunction
public import BCHM.ExceptionalSteps
public import BCHM.Types.Steps

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

variable [alg : IsAlgClosed k] {p n : ℕ} [ch : CharP k p] (hp : p.Prime) (hr : InRange p X)
include alg ch hp hr

-- @proof step:count | 8680 | research
/-- Up to equality of normalized valuations only finitely many exceptional
places over a fixed klt pair have log discrepancy at most one. -/
theorem finiteLowPlaces (K B : Divisor X) (h : KltPair K B) :
    (Place.value '' {v | LowPlace K B v}).Finite := by
  exact Session4.finiteLow hp h

variable {π : X.S ⟶ U.S} (hπ : ProjectiveOver π)
include hπ

-- @proof step:centre | 8716 | research
/-- For a ray negative on a prime, the threshold restricted to centres carrying
the ray is attained at a place of discrepancy zero for the enlarged boundary.
No irreducible closed subset of its non-lc locus carries this ray. -/
theorem thresholdCentre (K B : Divisor X) (h : LC K B) (hq : QFactorial X)
    (hb : RationalDiv B) (α : CurveClass X) (he : Extremal π α) (P : Prime X)
    (hs : α P.divisor < 0) :
    ∃ (c : ℚ) (v : Place X), 0 ≤ c ∧ (c : ℝ) ≤ 1 - B P ∧
      LogDiscrepancy v.a K (B + (c : ℝ) • P.divisor) v.E 0 ∧
      α ∈ ConeOn π (closure {v.center}) ∧
      ∀ Z, IsClosed Z → IsIrreducible Z → Z ⊆ NonLocus K (B + (c : ℝ) • P.divisor) →
        α ∉ ConeOn π Z := by
  exact Session4.findCentre hp hπ h hq hb he P hs

end BCHM
end
end
