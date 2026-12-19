module

public import BCHM.Session3.DimensionStep
import BCHM.Session1.LowerSystems
import BCHM.Session2.ResolutionCrossing
import BCHM.Session2.SectorConclusion

/-! Assemble the comparisons before advancing the dimension induction.
Both wall constructions use generation on normalized floors and pass the
same lower-dimensional program to the two sides of the crossing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs

theorem floorComparisonsOfThrough {k : Type u} [Field k] [IsAlgClosed k]
    {p n : ℕ} [CharP k p] (hp : p.Prime) (_hr : max 5 n < p)
    (ih : 3 ≤ n → Through.{u} p (n-1)) : FloorComparisons k p n := by
  intro h3
  have prior := ih h3
  refine ⟨?_, ?_, systemsOfThrough hp prior⟩
  · intro ρ _ X V hd hn dim D hr _ pos off C
    exact Comparison.singleFG hp dim prior hd hn D hr pos off C
  · intro X W dim hd hn D C J hr hc B hb h
    exact Comparison.Sector.finite hp dim prior hd hn hr hc B hb h

end BCHM.Graphs
end
