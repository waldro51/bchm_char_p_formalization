module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StepBasics
public import BCHM.Session4.DirTermination
import BCHM.Session4.DirMovable
import BCHM.Session4.DirMarked
public import BCHM.GeographySteps
public import BCHM.Types.Directed
import BCHM.Session4.DirReplaced
import Mathlib.Order.Filter.Finite

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter
open scoped Topology

variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime)
include alg ch hp

section
variable {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) (hr : InScope p X) (hf : QFactorial X)
include hπ hr hf

-- @proof dir:movable | 756 | hard
/-- A strict model of a movable klt adjoint on a Q-factorial source is small. -/
theorem movableSmall (K B : Divisor X) (h : KltPair K B) (hm : Movable π (K+B))
    (φ : BirationalContraction π) (hs : LogTerminalModel φ K B) : SmallMap φ := by
  exact Directed.small_of_movable hπ hf K B h hm φ hs

-- @proof dir:marked | 828 | hard
/-- Two marked small factorial models on which a common class is nef on one
and ample on the other are isomorphic with their markings. -/
theorem markedUnique (hx : IsNormal X.S) (φ ψ : BirationalContraction π)
    (ha : SmallFactorial φ) (hb : SmallFactorial ψ)
    (D : Divisor X) (hn : NefOn φ D) (G : Divisor ψ.Y) (ht : TransformsTo ψ D G)
    (ham : Ample ψ.ρ G) : SameMarking φ ψ := by
  exact Directed.marked_iso hx φ ψ ha hb D hn G ht ham

end

variable (r : Run U) (hr : InScope p (r.s 0).X)
include hr

-- @proof dir:restart | 915 | frontier
/-- Directed avoidance persists when the initial scaled pair is obtained
from a dlt model by a nonpositive contraction carrying an ample rational
fractional summand into the starting fractional boundary. -/
theorem restartTermination (hc : r.Controlled) (v : ℝ) (hv : r.u 0 ≤ v)
    (h : Restart (r.s 0) v) : ∀ᶠ i in atTop, (r.w i).Avoids := by
  exact Directed.avoid_restart hp r hr hc v hv h

end BCHM
end
end
