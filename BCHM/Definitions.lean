module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! Shared definitions for the statement of BCHM Theorem 1.2. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective

universe u

namespace BCHM

/-- A quasi-projective variety. The base U may be singular and need not be normal. -/
structure Variety (k : Type u) [Field k] where
  S : Scheme.{u}
  toSpec : S ⟶ Spec (CommRingCat.of k)
  [integral : IsIntegral S]
  [noetherian : IsLocallyNoetherian S]
  quasiProjective : IsHQuasiProjective toSpec

attribute [instance] Variety.integral Variety.noetherian

variable {k : Type u} [Field k] {X Y U W : Variety k}

/-- Projectivity over the indicated base together with compatibility over k. -/
def ProjectiveOver (π : X.S ⟶ U.S) : Prop :=
  IsHProjective π ∧ π ≫ U.toSpec = X.toSpec

abbrev Prime (X : Variety k) := {x : X.S // Order.coheight x = 1}

/-- A real Weil divisor has finite support on the codimension-one points. -/
abbrev Divisor (X : Variety k) := Prime X →₀ ℝ

abbrev Variety.F (X : Variety k) := ↥X.S.functionField

abbrev Variety.scalars (X : Variety k) : Algebra k X.F :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
    X.S.germToFunctionField ⊤).hom.toAlgebra

def ord (P : Prime X) (f : X.F) : ℤ := Scheme.ord f P.val

/-- K is the divisor of a nonzero rational top differential. At each prime of a
normal variety over a perfect field, regular coordinate wedges generate the canonical
lattice. The least order of a nonzero such wedge divided by ω is therefore −ord_P(ω). -/
def IsCanonical (K : Divisor X) : Prop :=
  letI := X.scalars
  ∃ n : ℕ, topologicalKrullDim X.S = n ∧
    ∃ ω : ⋀[X.F]^n (KaehlerDifferential k X.F), ω ≠ 0 ∧
      ∀ P : Prime X, ∃ m : ℤ, K P = (m : ℝ) ∧
        IsLeast {z : ℤ | ∃ (t : Fin n → X.F) (f : X.F),
          (∀ i, t i ∈ Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField)) ∧
          f ≠ 0 ∧ exteriorPower.ιMulti X.F n (fun i => KaehlerDifferential.D k X.F (t i)) =
            f • ω ∧ z = ord P f} (-m)

def Cartier (D : Divisor X) : Prop :=
  ∀ x : X.S, ∃ (V : X.S.Opens) (f : X.F), x ∈ V ∧ f ≠ 0 ∧
    ∀ P : Prime X, P.val ∈ V → D P = (ord P f : ℝ)

def QCartier (D : Divisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Cartier (m • D)

def RCartier (D : Divisor X) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X),
    (∀ i, Cartier (A i)) ∧ D = ∑ i, c i • A i

def QFactorial (X : Variety k) : Prop :=
  ∀ D : Divisor X, (∀ P, ∃ m : ℤ, D P = (m : ℝ)) → QCartier D

/-! ## Discrepancies -/

/-- A projective birational morphism. Its field isomorphism must induce the given
map on generic points, including the maps on residue fields. -/
structure Modification (W X : Variety k) where
  f : W.S ⟶ X.S
  projective : ProjectiveOver f
  pull : X.F ≃+* W.F
  generic : W.S.fromSpecStalk (genericPoint W.S) ≫ f =
    Spec.map (CommRingCat.ofHom pull.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)

/-- Coefficients of pushforward under a birational morphism to a normal variety. -/
def PushesTo (a : Modification W X) (B : Divisor W) (D : Divisor X) : Prop :=
  ∀ (P : Prime X) (E : Prime W), a.f E.val = P.val → B E = D P

/-- Evaluate local real Cartier equations at a divisorial valuation upstairs. -/
def PullbackCoeff (a : Modification W X) (D : Divisor X) (E : Prime W) (d : ℝ) : Prop :=
  ∃ (V : X.S.Opens) (r : ℕ) (c : Fin r → ℝ) (f : Fin r → X.F),
    a.f E.val ∈ V ∧ (∀ i, f i ≠ 0) ∧
    (∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (f i) : ℝ)) ∧
    d = ∑ i, c i * (ord E (a.pull (f i)) : ℝ)

/-- For a log pair with chosen canonical divisor K, every divisorial log discrepancy
is positive. Requiring a_* K_W = K makes the canonical divisors compatible. -/
def Klt (K Δ : Divisor X) : Prop :=
  ∀ (T : Variety k), IsNormal T.S → ∀ a : Modification T X,
    ∃ K_T : Divisor T, IsCanonical K_T ∧ PushesTo a K_T K ∧
      ∀ E : Prime T, ∃ d : ℝ, PullbackCoeff a (K + Δ) E d ∧ d < 1 + K_T E

/-! ## Relative positivity and the algebra in part (3) -/

/-- Rational functions representing sections of O_X(⌊mD⌋) on V. -/
def IsSection (D : Divisor X) (V : X.S.Opens) (m : ℕ) (f : X.F) : Prop :=
  f = 0 ∨ ∀ P : Prime X, P.val ∈ V → 0 ≤ ord P f + ⌊(m : ℝ) * D P⌋

/-- A section of a Cartier multiple generates at x if its zero divisor misses x. -/
def GeneratesAt (D : Divisor X) (m : ℕ) (f : X.F) (x : X.S) : Prop :=
  f ≠ 0 ∧ ∃ V : X.S.Opens, x ∈ V ∧
    ∀ P : Prime X, P.val ∈ V → (ord P f : ℝ) + (m : ℝ) * D P = 0

/-- Over every affine base open the nonvanishing opens of sections of positive
powers that are affine cover the inverse image. -/
def AmpleCartier (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  Cartier D ∧ ∀ V : U.S.affineOpens, ∀ x : X.S, π x ∈ V.1 →
    ∃ (m : ℕ) (f : X.F) (A : X.S.Opens), 0 < m ∧
      IsSection D (π ⁻¹ᵁ V.1) m f ∧ x ∈ A ∧ IsAffineOpen A ∧
      ∀ y : X.S, y ∈ A ↔ π y ∈ V.1 ∧ GeneratesAt D m f y

/-- Positive real combinations of relatively ample Cartier divisors.
Principal divisors and base twists can be absorbed into the ample summands. -/
def Ample (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ (r : ℕ) (c : Fin (r + 1) → ℝ) (A : Fin (r + 1) → Divisor X),
    (∀ i, 0 < c i ∧ AmpleCartier π (A i)) ∧ D = ∑ i, c i • A i

/-- The ample plus effective criterion of BCHM 3.1.1(7) applies even to a Weil
boundary which is not itself real Cartier. -/
def Big (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ A : Divisor X, Ample π A ∧ A ≤ D

/-- Use the ample perturbation criterion for the closure of the ample cone. -/
def Nef (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  RCartier D ∧ ∀ A : Divisor X, Ample π A → ∀ ε : ℝ, 0 < ε → Ample π (D + ε • A)

/-- Likewise, a real Cartier divisor is pseudo-effective if all positive
ample perturbations are big. -/
def PseudoEffective (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  RCartier D ∧ ∀ A : Divisor X, Ample π A → ∀ ε : ℝ, 0 < ε → Big π (D + ε • A)

/-- The sections of the full direct sum on a base open, inside k(X)[T].
The coefficient of T^m is a section of O_X(⌊mD⌋). -/
def SectionAlgebra (π : X.S ⟶ U.S) (D : Divisor X) (V : U.S.Opens) :
    Set (Polynomial X.F) :=
  {g | ∀ m : ℕ, IsSection D (π ⁻¹ᵁ V) m (g.coeff m)}

/-- Finite generation over O_U is tested on affine opens. The scalar ring acts
via pullback, even when π is not dominant. Empty preimages give the zero ring. -/
def FinitelyGeneratedOver (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∀ (V : U.S.affineOpens) [Nonempty (π ⁻¹ᵁ V.1)],
    let scalars : Set (Polynomial X.F) := Set.range fun s : Γ(U.S, V.1) =>
      Polynomial.C (X.S.germToFunctionField (π ⁻¹ᵁ V.1) (π.app V.1 s))
    ∃ G : Set (Polynomial X.F), G.Finite ∧ G ⊆ SectionAlgebra π D V.1 ∧
      SectionAlgebra π D V.1 = (Subring.closure (scalars ∪ G) : Set (Polynomial X.F))

/-! ## The two models in BCHM §3.6 -/

/-- A birational contraction X ⇢ Y over U represented by W → X and W → Y.
Every prime on W lying over a prime of Y lies over a prime of X. -/
structure BirationalContraction (π : X.S ⟶ U.S) where
  Y : Variety k
  normal : IsNormal Y.S
  ρ : Y.S ⟶ U.S
  projective : ProjectiveOver ρ
  W : Variety k
  normalW : IsNormal W.S
  a : Modification W X
  b : Modification W Y
  overBase : a.f ≫ π = b.f ≫ ρ
  noExtraction : ∀ E : Prime W, Order.coheight (b.f E.val) = 1 →
    Order.coheight (a.f E.val) = 1

variable {π : X.S ⟶ U.S}

/-- On a common normal model, a*D − b*D' is effective and b-exceptional.
Its coefficient vanishes on the transform of each target prime, so D' is
the birational pushforward of D. -/
def NonPositive (φ : BirationalContraction π) (D : Divisor X) (D' : Divisor φ.Y) : Prop :=
  RCartier D' ∧ ∀ E : Prime φ.W, ∃ d e : ℝ,
    PullbackCoeff φ.a D E d ∧ PullbackCoeff φ.b D' E e ∧
    e ≤ d ∧ (Order.coheight (φ.b.f E.val) = 1 → e = d)

/-- Negativity in BCHM 3.6.1 requires strict improvement at each lost source prime. -/
def Negative (φ : BirationalContraction π) (D : Divisor X) (D' : Divisor φ.Y) : Prop :=
  NonPositive φ D D' ∧ ∀ E : Prime φ.W,
    Order.coheight (φ.a.f E.val) = 1 → Order.coheight (φ.b.f E.val) ≠ 1 →
      ∃ d e : ℝ, PullbackCoeff φ.a D E d ∧ PullbackCoeff φ.b D' E e ∧ e < d

/-- Strict transform followed by pushforward. -/
def TransformsTo (φ : BirationalContraction π) (B : Divisor X) (Γ : Divisor φ.Y) : Prop :=
  ∀ (E : Prime φ.W) (P : Prime X) (Q : Prime φ.Y),
    φ.a.f E.val = P.val → φ.b.f E.val = Q.val → Γ Q = B P

/-- BCHM 3.6.6 specialized to a klt source. The transformed boundary has
coefficients strictly below one, so the dlt target condition here is klt. -/
def LogTerminalModel (φ : BirationalContraction π) (K Δ : Divisor X) : Prop :=
  QFactorial φ.Y ∧ ∃ K_Y Γ : Divisor φ.Y,
    IsCanonical K_Y ∧ TransformsTo φ K K_Y ∧ TransformsTo φ Δ Γ ∧
    0 ≤ Γ ∧ Klt K_Y Γ ∧ Negative φ (K + Δ) (K_Y + Γ) ∧ Nef φ.ρ (K_Y + Γ)

/-- The birational ample-model criterion of BCHM 3.6.5(4) and 3.6.6.
Here neither Q-factoriality nor strict negativity is required. -/
def LogCanonicalModel (φ : BirationalContraction π) (D : Divisor X) : Prop :=
  ∃ D' : Divisor φ.Y, NonPositive φ D D' ∧ Ample φ.ρ D'

end BCHM

end

end
