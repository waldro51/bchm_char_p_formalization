module

public import BCHM.Session3.GMainLiftReturn
import BCHM.Session2.FiniteCover
import BCHM.Session2.ResolutionPencilSwap

/-! Return from a normalized pencil in a fixed total dimension.
The only endpoint input is extension of local finite generation across
the zero chart. Interchanging the components handles infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Session3.PencilStep
open Comparison
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {J : PencilWeights C} {p n : ℕ}

/-- The assertion of Session2.ComparisonReturn.finiteChart, restricted
to the current dimension. -/
def FiniteChart (k : Type u) [Field k] (p n : ℕ) : Prop :=
  ∀ {X W : Variety k}, topologicalKrullDim X.S = n → InRange p X →
    3 ≤ topologicalKrullDim X.S → ∀ {D : TwoFloors X W} {C : Crossing D}
    {J : PencilWeights C}, RankOne D.f.f → Retained C → ∀ B : Pencil J,
    B.Properties → LocalFG B.f.f B.P B.torus → LocalFG B.f.f B.P B.regular

theorem extend_pencil [IsAlgClosed k] (chart : FiniteChart k p n)
    (e : topologicalKrullDim X.S = n) (range : InRange p X)
    (hd : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : FinitelyGeneratedOver B.f.f B.P := by
  let z := B.s.pull (D.f.pull.symm J.μ)
  apply FiniteCover.glue B.gx.1
  intro x
  rcases B.gw.2.1 x with hx | hx
  · exact ⟨⟨B.regular, FiniteCover.regOpen z⟩, hx, chart e range hd rank hc B hb h⟩
  · exact ⟨⟨{y | Reg y z⁻¹}, FiniteCover.regOpen z⁻¹⟩, hx,
      PencilSwap.infinite B hb h (fun h' hr' U hU hT => chart e range hd hr' h' U hU hT) hc rank⟩

variable [IsAlgClosed k] [CharP k p]

theorem failure_retains (hp : p.Prime) (ih : BCHM.Through.{u} p (n-1))
    (e : topologicalKrullDim X.S = n) (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S)
    (rank : RankOne D.f.f) (hs : D.ρ < 0) (C : Crossing D) (hf : ¬ HasFlip D) :
    Retained C :=
  PencilStepCore.failureRetains hp ih e hd hn rank C hs hf

theorem return_of_torus (hp : p.Prime) (ih : BCHM.Through.{u} p (n-1))
    (chart : FiniteChart k p n) (e : topologicalKrullDim X.S = n)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hc : Retained C) (B : Pencil J) (hb : B.Properties)
    (h : LocalFG B.f.f B.P B.torus) : HasFlip D :=
  PencilReturn.returnPencilStep hp ih e hd hn rank hc B hb (extend_pencil chart e hd hn rank hc B hb h)

theorem pencil_failure (hp : p.Prime) (ih : BCHM.Through.{u} p (n-1))
    (chart : FiniteChart k p n) (e : topologicalKrullDim X.S = n)
    (hd : InRange p X) (hn : 3 ≤ topologicalKrullDim X.S) (rank : RankOne D.f.f)
    (hs : D.ρ < 0) (C : Crossing D) (hf : ¬ HasFlip D) (J : PencilWeights C) :
    ∃ B : Pencil J, B.Properties ∧ ¬ LocalFG B.f.f B.P B.torus := by
  have hc := failure_retains hp ih e hd hn rank hs C hf
  obtain ⟨B,hb⟩ := pencilGraph hp hd hn rank hs hc J
  exact ⟨B,hb,fun h => hf (return_of_torus hp ih chart e hd hn rank hc B hb h)⟩

end BCHM.Session3.PencilStep
end
