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
import CanonicalProof.Conditional
import CanonicalProof.Setup
import CanonicalProof.Smooth
import CanonicalProof.Sections
import CanonicalProof.Big
import CanonicalProof.Finite

/-!
# Finite generation of the canonical ring under strict log resolution

Assume strict log resolution over fields of positive characteristic with
finite Frobenius. Let X be a smooth projective integral
n-fold over an algebraically closed field of characteristic p > max(5, n).
If X is of general type, its canonical ring is finitely generated as a k-algebra.

The challenge is to prove `CanonicalRingChallenge`. Its first hypothesis
reproduces `LogResolutionFFiniteField` from `Desingularization/Statements.lean`
in the [Lean code distributed by Bhatt and Kollár](https://www.math.ias.edu/~bhatt/resolutions/).
All definitions below use only mathlib.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace CanonicalResolution

open CategoryTheory.Limits TopologicalSpace
open scoped Classical

def IsEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def IsBlowup {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  IsEffectiveCartier (I.comap π) ∧
    ∀ (T : Scheme.{u}) (g : T ⟶ X), IsEffectiveCartier (I.comap g) → ∃! h : T ⟶ X', h ≫ π = g

def IsRegular (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

def singularLocus (X : Scheme.{u}) : Set X :=
  {x | ¬ IsRegularLocalRing (X.presheaf.stalk x)}

def IsRegularSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def IsStrictNormalCrossingsAt {Y : Scheme.{u}} (D : Y.IdealSheafData) (y : Y) : Prop :=
  IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsRegularSystemOfParameters (Y.presheaf.stalk y) n (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def IsStrictNormalCrossings {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsStrictNormalCrossingsAt D y

noncomputable def idealAt {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U)

def IsStrictLogResolution {X W : Scheme.{u}} (B : TopologicalSpace.Closeds X) (J : X.IdealSheafData)
    (π : W ⟶ X) : Prop :=
  (J.support : Set X) ⊆ B ∧ IsBlowup π J ∧ IsProper π ∧ IsRegular W ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
      ⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩) ∧
    (∀ x : X, IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x →
      ∃ f ∈ nonZeroDivisors (X.presheaf.stalk x), idealAt J x = Ideal.span {f}) ∧
    ∃ U : X.Opens, (U : Set X) = {x : X | IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) x} ∧
      IsIso (π ∣_ U)

def LogResolutionOver (R : Type u) [CommRing R] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∀ B : TopologicalSpace.Closeds X, singularLocus X ⊆ B → interior (B : Set X) = ∅ →
      ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), IsStrictLogResolution B J π

def LogResolutionFFiniteField : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p], (frobenius k p).Finite → LogResolutionOver k

end CanonicalResolution

/-- The full canonical ring in all nonnegative degrees, with general type
expressed by maximal transcendence degree. -/
theorem CanonicalRingChallenge :
  CanonicalResolution.LogResolutionFFiniteField.{u} →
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
  intro resolution k _ _ p n _ hp hr X _ π hs hproj
  obtain ⟨hπ,hx,hnoeth,hn⟩ := CanonicalProof.setup π hs hproj
  let Y : BCHM.Variety k := { S := X, toSpec := π, quasiProjective := hπ.isHQuasiProjective }
  have : Smooth Y.toSpec := SmoothOfRelativeDimension.smooth n π
  let : Algebra k Y.F := Y.scalars
  intro F e L R ht

  -- Identify the stalk conditions with the sections of the canonical divisor.
  obtain ⟨K,hK,hc,hklt,hl⟩ := CanonicalProof.canonicalBridge (X := Y) hn e
  have hR : R = Algebra.adjoin k
      {q : Polynomial Y.F | ∀ m, BCHM.IsSection K ⊤ m (q.coeff m)} := by
    apply congrArg (Algebra.adjoin k)
    ext q
    exact forall_congr' fun m => CanonicalProof.section_iff hx e K hl m (q.coeff m)
  rw [hR] at ht ⊢

  -- Maximal transcendence degree gives bigness over Spec k.
  let U := CanonicalProof.base k
  have hmap : BCHM.ProjectiveOver (X := Y) (U := U) π := ⟨hπ, Category.comp_id _⟩
  have hb := CanonicalProof.big_of_trdeg (X := Y) (U := U) π hmap hn hx K ht
  have hd : max 5 (topologicalKrullDim X) < p := by
    rw [hn, max_lt_iff]
    exact ⟨by exact_mod_cast (max_lt_iff.mp hr).1, by exact_mod_cast (max_lt_iff.mp hr).2⟩

  -- Apply the conditional BCHM theorem with zero boundary.
  have hc' : BCHM.RCartier (K + 0) := ⟨1, fun _ => 1, fun _ => K, fun _ => hc, by simp⟩
  have hq : BCHM.QCartier (K + 0) := ⟨1, one_pos, by simpa using hc⟩
  have hfg := (CanonicalProof.conditionalBCHM resolution (X := Y) (U := U) hp π hmap hd hx
    K 0 hK le_rfl hc' hklt (Or.inr (by simpa using hb))).2.2 hq
  rw [add_zero] at hfg
  exact CanonicalProof.fg_over_field K hfg

end
