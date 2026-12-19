module

public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

/-! The induction hypothesis used to detect ampleness by an affine
chart. It concerns all closed immersions with proper image, including
nonreduced sources. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.Ample
universe u
namespace BCHM.Session1.Kleiman

def OnSmaller {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L] : Prop :=
  ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsClosedImmersion i], Set.range i.base ≠ Set.univ →
    @Stacks.Ample.IsAmple Z ((Scheme.Modules.pullback i).obj L)
      (Stacks.InvertiblePullback.isInvertibleModule_pullback i L)

end BCHM.Session1.Kleiman
end
