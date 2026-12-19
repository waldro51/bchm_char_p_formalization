module

public import BCHM.Session4.FibreProblem
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Finite descent for the affine step of the fibre criterion. -/

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.BPF

def AffineFiniteDescent (k : Type u) [Field k] : Prop :=
  ∀ {X Y N : Scheme.{u}} (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsAffine Y]
    (π : X ⟶ Y) [IsProper π] (L : Line X), (∀ y, Fibrewise π L y) →
    ∀ (g : N ⟶ X) [AlgebraicGeometry.IsFinite g], Function.Surjective g →
      SemiPull π L g → SemiPull π L (𝟙 X)

end BCHM.BPF
end
