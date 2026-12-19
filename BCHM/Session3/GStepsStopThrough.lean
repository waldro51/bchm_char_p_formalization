module

public import BCHM.Session3.GStepsMarkedStop
public import BCHM.Types.Induction
public import BCHM.Session3.GStepsCoverBelow

/-! The retained cuts use small geography and small factorializations
strictly below the ambient dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs.Cuts
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S} {z : U.S}

theorem terminates_of_through (hp : p.Prime) (ih : Through.{u} p (n-1))
    (D : OpenSteps f) (hm : D.Marked z) (hw : ∀ i, (D.w i).FloorNegative)
    (hd : InRange p (D.S 0).stage.X) (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (ha : AmpleCartier (D.S 0).stage.π (D.S 0).stage.C)
    (hf : AmpleFraction (D.S 0).stage.π (D.S 0).stage.B) : False := by
  exact terminates hp (fun d h => (ih k d (by omega)).factorialize)
    (cover_of_range hp ih) D hm hw hd dim hc hδ ha hf

end BCHM.Graphs.Cuts
end
