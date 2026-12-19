module

public import BCHM.Types.BasePointFree

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF

variable {k : Type u} [Field k] {X Y U W Z : Variety k} {S T B : Scheme.{u}}

/-! ## The fibre criterion

The three induction claims have the same concrete conclusion. In the
relatively numerically trivial case, a semiample weight on the fibre has
a trivial power, which we express by a single nowhere vanishing section.
-/

def TrivialPower (L : Line S) (g : T ⟶ S) : Prop :=
  ∃ (n : ℕ) (s : ∀ i, Γ(T, g ⁻¹ᵁ L.V i)), 0 < n ∧
    (∀ i y, ∀ hi : g y ∈ L.V i, IsUnit (T.presheaf.germ (g ⁻¹ᵁ L.V i) y hi (s i))) ∧
    ∀ i j y, ∀ hi : g y ∈ L.V i, ∀ hj : g y ∈ L.V j,
      T.presheaf.germ (g ⁻¹ᵁ L.V i) y hi (s i) =
        g.stalkMap y (S.presheaf.germ (L.V i ⊓ L.V j) (g y) ⟨hi,hj⟩ (L.u i j).val)^n *
        T.presheaf.germ (g ⁻¹ᵁ L.V j) y hj (s j)

structure FibreProblem (k : Type u) [Field k] (d : ℕ) where
  X : Scheme.{u}
  Y : Scheme.{u}
  base : Y ⟶ Spec (CommRingCat.of k)
  finite : LocallyOfFiniteType base
  compact : CompactSpace Y
  π : X ⟶ Y
  projective : IsHProjective π
  dim : topologicalKrullDim X ≤ d
  surjective : Function.Surjective π
  connected : ConnectedOver π Set.univ
  L : Line X
  fibres : ∀ y : Y, Fibrewise π L y

def FibreProblem.Generated {d : ℕ} (P : FibreProblem k d) : Prop := SemiPull P.π P.L (𝟙 P.X)

def ConnectedCase (k : Type u) [Field k] (d : ℕ) : Prop :=
  ∀ P : FibreProblem k d, P.Generated

def NormalCase (k : Type u) [Field k] (d : ℕ) : Prop :=
  ∀ P : FibreProblem k d, IsNormal P.X → IsIntegral P.X → P.Generated

def ReducedTrivialCase (k : Type u) [Field k] (d : ℕ) : Prop :=
  ∀ P : FibreProblem k d, IsReduced P.X →
    (∀ y : P.Y, TrivialPower P.L (P.π.fiberι y)) → P.Generated

end BCHM.BPF
end
end
