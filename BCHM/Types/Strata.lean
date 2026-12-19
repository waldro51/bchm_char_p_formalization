module

public import BCHM.Types.Directed

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Strata

/-- A normalized stratum with the reduced closed subscheme as intermediate model. -/
structure Normalization (Z : Set X.S) where
  V : Variety k
  T : Variety k
  normal : IsNormal T.S
  i : V.S ⟶ X.S
  closed : IsClosedImmersion i
  image : Set.range i = Z
  base : i ≫ X.toSpec = V.toSpec
  a : Modification T V
  finite : AlgebraicGeometry.IsFinite a.f

abbrev Normalization.map {Z : Set X.S} (N : Normalization Z) := N.a.f ≫ N.i

def DCC (I : Set ℝ) : Prop :=
  I ⊆ Set.Icc 0 1 ∧ ∀ f : ℕ → ℝ, (∀ i, f i ∈ I) → ¬StrictAnti f

def differences (I : Set ℝ) : Set ℝ :=
  insert 1 {t | ∃ (m n : ℕ) (b : Fin n → ℝ), 0 < m ∧ (∀ i, b i ∈ I) ∧
    ∑ i, b i ≤ 1 ∧ t = 1 - (1 - ∑ i, b i) / m}

end Strata

end BCHM
end
end
