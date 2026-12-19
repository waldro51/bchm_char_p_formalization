module

public import BCHM.Types.Graphs

/-! A projective graph over the original affine target, with
distinguished section 1 and a prescribed list of coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}

structure CoordinateGraph (a : Modification X W) (D : Prime W) (F : Finset X.F) where
  Z : Variety k
  b : Modification Z W
  normal : IsNormal Z.S
  H : Divisor Z
  ample : AmpleCartier b.f H
  G : Finset X.F
  contains : F ⊆ G
  one : 1 ∈ G
  good : (G : Set X.F) ⊆ Complement a D
  covers : ∀ z : Z.S, ∃ f ∈ G, GeneratesAt H 1 (b.pull (a.pull.symm f)) z
  sections : ∀ f ∈ G, IsSection H ⊤ 1 (b.pull (a.pull.symm f))
  pole : ∀ P : Prime Z, b.f P.val = D.val → 0 < H P

end BCHM.Graphs
end
