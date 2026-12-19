module

public import BCHM.Types.Graphs
public import BCHM.Session3.SpreadGeometry
import BCHM.Session4.ExDimension

/-! Common data for the directed program on shrinking open sets. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {W U : Variety k}

/-- Successive open models in a directed program, prior to assuming
any control on the limiting adjoint. -/
structure OpenSteps (f : W.S ⟶ U.S) where
  S : ℕ → Spread W
  r : ℕ → ℝ
  pos : ∀ i, 0 < r i
  mono : Antitone r
  openBase : ∀ i, ∃ V : U.S.Opens, Set.range (S i).j = f ⁻¹' (V : Set U.S)
  R : ∀ i, Stage (S i).B
  w : ∀ i, Wall (S i).stage (R i) (r i)
  shrink : ∀ i, Shrink (S := S i) (R i) (S (i+1))

namespace OpenSteps
variable {f : W.S ⟶ U.S} (D : OpenSteps f)

def horizontal (i : ℕ) (x : (D.S i).stage.X.S) : Prop :=
  f ((D.S i).j ((D.S i).stage.π x)) = genericPoint U.S

def touches (i : ℕ) (s : ℕ) : Prop :=
  ∃ (x : (D.S i).stage.X.S) (Z : Set (D.S i).stage.X.S),
    D.horizontal i x ∧ x ∈ Z ∧ Stratum (D.S i).stage.B Z ∧ topologicalKrullDim Z = s ∧
    ¬IsoAt (D.w i).f.f ((D.w i).f.f x)

def controlled (t : ℝ) : Prop :=
  0 ≤ (D.S 0).stage.C ∧
    (∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B) ∧
    Tendsto D.r atTop (𝓝 t) ∧
    Dlt (D.S 0).stage.K ((D.S 0).stage.B + t • (D.S 0).stage.C) ∧
    AmpleFraction (D.S 0).stage.π ((D.S 0).stage.B + t • (D.S 0).stage.C)

theorem dimension_le (i : ℕ) :
    topologicalKrullDim (D.S i).stage.X.S ≤ topologicalKrullDim (D.S 0).stage.X.S := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    obtain ⟨_,j,_,_,hj,_⟩ := D.shrink i
    exact j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans
      (((Session4.dimensionOfModification (D.w i).g).trans
        (Session4.dimensionOfModification (D.w i).f).symm).le.trans ih)

end OpenSteps
end BCHM.Graphs
end
