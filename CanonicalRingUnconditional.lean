module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Finite generation of the canonical ring

Let X be a smooth projective integral n-fold over an algebraically closed
field of characteristic p > max(5, n). If X is of general type, its canonical
ring is finitely generated as a k-algebra.

This is `CanonicalRingChallenge` with its resolution hypothesis removed, and
nothing else changed: the imports, the section header and the rest of the
statement are copied from `CanonicalRingChallenge.lean`. The statement uses
only mathlib and no longer mentions resolution of singularities at all.

The challenge is to prove `CanonicalRingUnconditional`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/-- The full canonical ring in all nonnegative degrees, with general type
expressed by maximal transcendence degree. -/
theorem CanonicalRingUnconditional :
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p n : ℕ) [CharP k p],
  p.Prime → max 5 n < p →
  ∀ (X : Scheme.{u}) [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of k)),
  SmoothOfRelativeDimension n π →
  -- A closed immersion into projective space over k.
  (∃ N : ℕ,
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
    letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
    ∃ i : X ⟶ Proj A, IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0))) = π) →
  let F := ↥X.functionField
  letI : Algebra k F := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  -- Trivialize the generic fibre of the canonical bundle.
  ∀ e : (⋀[F]^n Ω[F⁄k]) ≃ₗ[F] F,
  -- L x is the image of the regular top forms at x in the function field.
  let L (x : X) : Submodule (X.presheaf.stalk x) F :=
    let ι := algebraMap (X.presheaf.stalk x) F
    Submodule.span (X.presheaf.stalk x) (Set.range fun t : Fin n → X.presheaf.stalk x =>
      e (exteriorPower.ιMulti F n fun i => KaehlerDifferential.D k F (ι (t i))))
  -- The coefficient of T^m must be regular as an m-canonical form at every point.
  -- These polynomials already form a k-subalgebra since (L x)^a (L x)^b = (L x)^(a+b).
  let R := Algebra.adjoin k {q : Polynomial F | ∀ (m : ℕ) (x : X), q.coeff m ∈ L x ^ m}
  Algebra.trdeg k R = n + 1 → R.FG := by
  sorry

end
