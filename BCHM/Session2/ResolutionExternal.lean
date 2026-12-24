module

public import BCHM.Basic

/-!
The finite-Frobenius strict log resolution input distributed at
https://www.math.ias.edu/~bhatt/resolutions/ .

The definitions below are the ones used in Desingularization/Statements.lean.
The single admitted theorem is the external result from Desingularization/Main.lean.
Its specialization and the comparison with the project definitions are in BCHM.Resolution.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace ResolutionInput -- not `Desingularization`, which is the library's own namespace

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

theorem logResolutionFFiniteField : LogResolutionFFiniteField.{u} := by
  sorry

end ResolutionInput
end
