module

public import BCHM.Basic
public import Mathlib.Algebra.Algebra.Operations

@[expose] public noncomputable section

open AlgebraicGeometry BCHM

universe u

namespace CanonicalProof

attribute [local instance] Variety.scalars

/-- The image of the stalk of the canonical sheaf under a generic trivialization. -/
def lattice {k : Type u} [Field k] {X : Variety k} {n : ℕ}
    (e : (⋀[X.F]^n Ω[X.F⁄k]) ≃ₗ[X.F] X.F) (x : X.S) :
    Submodule (X.S.presheaf.stalk x) X.F :=
  let ι := algebraMap (X.S.presheaf.stalk x) X.F
  Submodule.span (X.S.presheaf.stalk x) (Set.range fun t : Fin n → X.S.presheaf.stalk x =>
    e (exteriorPower.ιMulti X.F n fun i => KaehlerDifferential.D k X.F (ι (t i))))

end CanonicalProof
end
