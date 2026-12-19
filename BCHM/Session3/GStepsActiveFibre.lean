module

public import BCHM.Session3.GStepsMarkedFibre

/-! Termination input to the first graph program, over an arbitrary point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs.Discard
variable {k : Type u} [Field k] {W U : Variety k} {f : W.S ⟶ U.S}

def ActiveFibre (D : OpenSteps f) (z : U.S) : Prop :=
  (∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j) ∧
  ∀ i, ∃ x : (D.S i).stage.X.S, D.projection i x = z ∧
    ¬IsoAt (D.w i).f.f ((D.w i).f.f x) ∧
    ∃ P : Prime (D.S i).stage.X, (D.S i).stage.B P = 1 ∧ x ∈ P.locus

def FibreTermination (f : W.S ⟶ U.S) (z : U.S) (p n : ℕ) : Prop :=
  ∀ D : OpenSteps f, ActiveFibre D z → (∀ i, (D.w i).FloorNegative) →
    InRange p (D.S 0).stage.X → topologicalKrullDim (D.S 0).stage.X.S = n →
    0 ≤ (D.S 0).stage.C →
    (∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B) →
    AmpleCartier (D.S 0).stage.π (D.S 0).stage.C →
    AmpleFraction (D.S 0).stage.π (D.S 0).stage.B → False

end BCHM.Graphs.Discard
end
