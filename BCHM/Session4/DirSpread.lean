module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirSpreadCore
import BCHM.Session4.ExDimension

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Directed
variable {k : Type u} [Field k] {W : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ind : InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime)
    (r : Run W) (hr : InScope p (r.s 0).X)
include alg ch hp hr

theorem source_floor (hc : r.Controlled) {t : ℝ} (hu : Tendsto r.u atTop (𝓝 t))
    (hd : Dlt (r.s 0).K ((r.s 0).B+t • (r.s 0).C))
    (ha : AmpleFraction (r.s 0).π ((r.s 0).B+t • (r.s 0).C)) :
    ∀ᶠ i in atTop, ∀ x ∈ FloorLocus (r.s i).B, IsoAt (r.w i).f.f ((r.w i).f.f x) := by
  obtain ⟨n,hdim,_⟩ := (r.s 0).pair.1.2.1.2.1
  by_cases hn : 0 < n
  · exact source_floor_of_through hp r hr.inRange (ind.lower n hn (hr.dim_le hdim))
      hdim hc hu hd ha
  have hall (i : ℕ) : topologicalKrullDim (r.s i).X.S = n := by
    induction i with
    | zero => exact hdim
    | succ i ih =>
      exact (Session4.dimensionOfModification (r.w i).b).symm.trans
        ((Session4.dimensionOfModification (r.w i).a).trans ih)
  refine Filter.Eventually.of_forall fun i x hx => ?_
  obtain ⟨P,_,_⟩ := Set.mem_iUnion₂.mp hx
  exact (hn (Session4.posDimOfPrime (hall i) P)).elim

end BCHM.Directed
end
