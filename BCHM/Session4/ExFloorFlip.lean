module

public import BCHM.Session4.InductionBound
public import BCHM.Graphs
public import BCHM.Session4.ExRayWallCore
public import BCHM.Session4.ExFloorFlipGiven

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X Y : Variety k}

/-- The prime-floor flip applies to a rational lowering which keeps the
chosen floor component. Rank-one numerical comparison transfers the
relative ampleness to the original adjoint on the same model. -/
theorem flipAlongFloor [IsAlgClosed k] {p : ℕ} [ind : InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hr : InScope p X) (a : Modification X Y) (ha : Contraction a.f)
    (hs : Small a) (hrank : RankOne a.f) (hf : QFactorial X)
    (K B : Divisor X) (h : Dlt K B) (hb : IsBoundary B)
    (S : Prime X) (hS : B S = 1) (hSneg : Ample a.f (-S.divisor))
    (hNeg : Ample a.f (-(K+B))) : FlipExists a K B := by
  obtain ⟨n,hd,_⟩ := h.1.2.1.2.1
  exact flipAlongFloorOfPrime hp a ha hs hrank hf K B h hb S hS hSneg hNeg
    (ind.prime k n (hr.dim_le hd) hr.inRange hd a S K)

/-- The prime-floor flip input follows from the rational plt case by
lowering all unit coefficients except the chosen prime. -/
theorem primeFloorFlipInput [IsAlgClosed k] {p : ℕ} [ind : InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (U : Variety k) : FloorFlipInput (p := p) U := by
  intro s Z f hr hc hs hrank ha P hP hPneg
  exact flipAlongFloor hp hr f hc hs hrank s.fac s.K s.B s.pair
    ⟨s.pair.1.1,s.pair.1.2.bound⟩ P hP hPneg ha

end BCHM.Session4
end
