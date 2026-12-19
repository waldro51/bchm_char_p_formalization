module

public import BCHM.Basic
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Connectedness of fibres needed in WallJoint and in the passage
from single crossings to the whole two-floor contraction. No result
from base point freeness or from the dimension induction is required. -/
@[expose] public section
open AlgebraicGeometry CategoryTheory
universe u

namespace BCHM.Session3
variable {k : Type u} [Field k] {X V : Variety k}

/-- Direct application of Stein factorization to a contraction. -/
theorem connected_singleton {f : X.S ⟶ V.S} (h : Contraction f) (y : V.S) :
    _root_.IsConnected (f ⁻¹' {y}) := by
  have := isProper_of_isProjectiveMorphism _ h.1.1
  exact f.isConnected_preimage_singleton_of_isIso_app h.2.2.2 y

end BCHM.Session3
end
