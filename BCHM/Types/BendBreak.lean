module

public import BCHM.Types.Quotient
public import BCHM.Types.Bounded

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace BB

/-- Degree of the canonical bundle along a curve in the regular locus.
Only local Cartier equations at points of the image are used. -/
def CanonicalDegree (C : Curve X) (K : Divisor X) (d : ℝ) : Prop :=
  IsCanonical K ∧ (∀ x, IsRegularLocalRing (X.S.presheaf.stalk (C.f x))) ∧
  ∃ (t : X.F) (D : Divisor C.T), LocalEquation K (C.f (genericPoint C.T.S)) t ∧
    d = D.sum (fun _ r => r) ∧ ∀ P : Prime C.T, ∃ a b,
      LocalEquation K (C.f P.val) a ∧ RestrictsFunction C.f (a/t) b ∧ b ≠ 0 ∧
      D P = (ord P b : ℝ)

def sumDegree (D : Divisor Y) := D.sum (fun _ r => r)

/-- A family with fixed source bundle, compactified over a parameter curve.
The product polarization splits, the base locus is finite, and each marked
section of the product maps to a point wherever the map is defined. -/
structure Pencil (H : Divisor X) (m : ℕ) (d : ℝ) where
  T : Variety k
  P : Variety k
  dimT : topologicalKrullDim T.S = 1
  dimP : topologicalKrullDim P.S = 1
  normT : IsNormal T.S
  normP : IsNormal P.S
  projT : IsHProjective T.toSpec
  projP : IsHProjective P.toSpec
  S : Variety k
  a : S.S ⟶ T.S
  b : S.S ⟶ P.S
  prod : IsPullback a b T.toSpec P.toSpec
  overK : a ≫ T.toSpec = S.toSpec
  V : Variety k
  j : V.S ⟶ S.S
  openImm : IsOpenImmersion j
  finite : (Set.range j)ᶜ.Finite
  base : j ≫ S.toSpec = V.toSpec
  g : V.S ⟶ X.S
  mapK : g ≫ X.toSpec = V.toSpec
  A : Divisor T
  B : Divisor P
  deg : sumDegree A = d
  varies : 0 < sumDegree B
  splits : ∃ M N, RestrictsCartier (j ≫ a) A M ∧ RestrictsCartier (j ≫ b) B N ∧
    RestrictsCartier g H (M+N)
  marks : Fin m ↪ Prime T
  fixed : ∀ i, ∃ x : X.S, ∀ y : V.S, a (j y) = (marks i).val → g y = x

/-- Multiplicities at the proper and infinitely near base points. A base
point with positive order has a nonconstant exceptional descendant. -/
def BaseOrders (H : Divisor X) (m : ℕ) (d e : ℝ) : Prop :=
  ∃ (r : ℕ) (b : Fin r → ℕ) (onMark : Fin m → Finset (Fin r)),
    (∀ i, 0 < b i) ∧ (∑ i, (b i : ℝ)^2) ≤ 2*d*e ∧
    (∀ i, e ≤ ∑ j ∈ onMark i, (b j : ℝ)) ∧
    (∀ i j, i ≠ j → Disjoint (onMark i) (onMark j)) ∧
    ∀ i, ∃ R : Curve X, R.Rational ∧ 0 < degree R H ∧ degree R H ≤ b i

end BB

end BCHM
end
end
