module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirTermination
public import BCHM.Session4.ExRunBuild

@[expose] public noncomputable section
open AlgebraicGeometry Filter TopologicalSpace
open scoped Classical Topology
universe u v
namespace BCHM.Session4

variable {k : Type u} [Field k] {U : Variety k} {S : Type v}

/-- Directed termination excludes a family of floor-negative successors
once the initial fractional summand is ample at every possible limit. -/
theorem noFloorSuccessors [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (stage : S → Stage U) (upper : S → ℝ) (s₀ : S)
    (hr : InScope p (stage s₀).X)
    (hc : 0 ≤ (stage s₀).C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • (stage s₀).C ≤ Fraction (stage s₀).B)
    (hlimit : ∀ t ∈ Set.Icc 0 (upper s₀),
      Dlt (stage s₀).K ((stage s₀).B+t • (stage s₀).C) ∧
      AmpleFraction (stage s₀).π ((stage s₀).B+t • (stage s₀).C)) :
    ¬ (∀ s, ∃ t, 0 < upper t ∧ upper t ≤ upper s ∧
      ∃ w : Wall (stage s) (stage t) (upper t), w.FloorNegative) := by
  intro hnext
  obtain ⟨r, u, hstart, hu₀, hu₁, hu, hneg⟩ := floorRunOfSuccessors stage upper hnext s₀
  have hctl : r.Controlled :=
    (congrArg (fun s : Stage U => 0 ≤ s.C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
      hstart).mpr hc
  obtain ⟨hDlt, hFraction⟩ := hlimit u ⟨hu₀, hu₁⟩
  rw [← hstart] at hr hDlt hFraction
  exact (directedTermination hp r hr hctl u hu hDlt hFraction).2 hneg

end BCHM.Session4
end
