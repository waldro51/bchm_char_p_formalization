/-
Probe for the unconditional comparator test. Not part of any proof.

The unconditional solution file imports the part of the resolution library
that the theorem needs, and through it all of Mathlib. The challenge file
has thirteen imports. Does the challenge's statement come out as the same
kernel term in the solution? This file stands in for the solution: it
imports all of Mathlib and states the theorem in two ways. `run.sh` exports both and compares each with
`CanonicalRingUnconditional` from the challenge file.

Result (REPORT.md): typed again, it is a different term. Read off the
conditional theorem applied to resolution, with `type_of%`, it is the same
term.
-/
import Mathlib
import CanonicalRingChallenge

open AlgebraicGeometry CategoryTheory

universe u

/-- Stands in for the resolution theorem. -/
theorem wiringResolution : CanonicalResolution.LogResolutionFFiniteField.{u} := sorry

/-- The statement of `CanonicalRingUnconditional`, typed again in this file. -/
theorem WiringRestated :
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
  Algebra.trdeg k R = n + 1 → R.FG :=
  CanonicalRingChallenge.{u} wiringResolution.{u}

/-- The same statement, read off the conditional theorem. This is how
`CanonicalRingUnconditionalSolved.lean` states it. -/
theorem WiringTypeOf : type_of% (CanonicalRingChallenge.{u} wiringResolution.{u}) :=
  CanonicalRingChallenge.{u} wiringResolution.{u}
