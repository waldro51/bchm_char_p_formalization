module

public import BCHM.Session3.GStepsHorizontalStop
public import BCHM.Session3.GStepsCoverBelow

/-! Specialization to the lower-dimensional package. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
universe u
namespace BCHM.Graphs.OpenSteps
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}

theorem stratum_of_through (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (hd : InRange p (D.S 0).stage.X) (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (t : ℝ) (hc : D.controlled t) (s : ℕ) :
    ∀ᶠ i in atTop, ¬ D.touches i s := by
  exact D.stratum_of_lower hp hd n dim (fun d h => (ih k d (by omega)).factorialize)
    (fun _ => Cuts.cover_of_range hp ih) t hc s

end BCHM.Graphs.OpenSteps
end
