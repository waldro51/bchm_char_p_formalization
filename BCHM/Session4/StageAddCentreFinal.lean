module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageSteinUnion
public import BCHM.Session4.StageTraceOverlap
public import BCHM.Session4.StageAddCentre

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K Δ L J : Divisor X} {p d : ℕ} [InductionBound.{u} p] [CharP k p]

theorem addCentreFromInputs (hp : p.Prime) (I : Face.Inputs p k d)
    (hd : InScope p X) (hle : topologicalKrullDim X.S ≤ d)
    (m : ℚ) (h : RestrictionData π K Δ L J m)
    (T : Thresholds K Δ L J π) (E : Prime T.W) (he : E ∈ T.E) (hv : 0 < T.v E)
    (hs : SemiOn π L (T.before (T.level E))) :
    SemiOn π L (T.before (T.level E) ∪ T.w.f '' E.locus) := by
  refine addCentreOfFloor hp ?_ hd hle m h T E he hv hs
  intro Y q K B C M hi hd' hq hfac hB hBr hBa hm hn he hr b hb hrel V hV hu hC hs
  obtain ⟨N,m',D,Z,g,hν,him,hinj,hm',hres,hst,hconn⟩ :=
    traceOverlap hp I hi hd' hq hfac hB hBr hBa hm hn he hr b hb hrel V hV hu hC hs
  rw [(remainderFloor hV hu hC).2]
  exact semiOnSteinUnion hp hB.1.2.1.1 hs N hν him hinj hm' hres hst hconn

end BCHM.BPF
end
