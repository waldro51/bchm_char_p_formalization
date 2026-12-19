module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageFlattenReduction
public import BCHM.Session4.FlatMain

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF

variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {K Δ L : Divisor X}

-- @supports bpf:quotient
-- @proof bpf:flatten | 9921 | research
/-- Flattening, resolving the base and normalizing the dominating component
of a nontrivial nef reduction preserve a proper flat open and give the
global upper bound on the dimensions of fibres. -/
theorem flattenReduction [IsAlgClosed k] [Uncountable k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (hu : PointBase U)
    (hn : ¬ NumEq π L 0) (G : NR.Graph X) (hg : G.Reduction L) :
    Nonempty (FlatReduction π L) := by
  exact flattenReductionProof hp h hu hn G hg
    (fun V hV hflat => Applications.flatMainTransform G.q G.proj G.normal G.surj V hV hflat)

end BCHM.BPF
end
