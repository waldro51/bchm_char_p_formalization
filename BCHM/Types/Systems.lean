module

public import BCHM.Adjunction
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Horizontal coefficients, simultaneous shifts and leading systems

Statements for §§6–7. Bounds precede the quantifiers over fields. All thresholds
are finite by definition when they occur as a real number. Lists of length m + 1
are indexed by Fin (m + 1), including the distinguished column zero.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z W : Variety k}
attribute [local instance] Variety.scalars

def DCC (I : Set ℚ) : Prop :=
  I ⊆ Set.Icc 0 1 ∧ ∀ a : ℕ → ℚ, (∀ i, a i ∈ I) → ¬StrictAnti a

def Coefficients (B : Divisor X) (I : Set ℚ) : Prop :=
  ∀ P : Prime X, B P ≠ 0 → ∃ q ∈ I, B P = (q : ℝ)

def Horizontal (π : X.S ⟶ Z.S) (P : Prime X) : Prop :=
  π P.val = genericPoint Z.S

def QRel (π : X.S ⟶ Z.S) (A B : Divisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ BaseTwist π (m • (A - B))

def Completion (π : X.S ⟶ Z.S) (K B : Divisor X) : Prop :=
  RationalDiv B ∧ LC K B ∧ QRel π (K + B) 0

def FanoType (π : X.S ⟶ Z.S) : Prop :=
  ∃ K B : Divisor X, KltPair K B ∧ RationalDiv B ∧ Ample π (-(K + B))

def differentCoefficients (I : Set ℚ) : Set ℚ :=
  insert 1 {t | ∃ (m n : ℕ) (b : Fin n → ℚ), 0 < m ∧ (∀ i, b i ∈ I) ∧
    ∑ i, b i ≤ 1 ∧ t = 1 - (1 - ∑ i, b i) / m}

/-- A projective birational comparison over the chosen open, with no change
over the complement of a vertical divisor. -/
def SingleVertical (π : X.S ⟶ Z.S) (C : Divisor X) : Prop :=
  ∃ (V U Y T : Variety k) (v : V.S ⟶ Z.S) (u : U.S ⟶ X.S)
    (q : U.S ⟶ V.S) (g : Y.S ⟶ V.S) (a : Modification T U) (b : Modification T Y)
    (D : Prime V) (S : Prime Y) (K G : Divisor Y),
    IsOpenImmersion v ∧ v ≫ Z.toSpec = V.toSpec ∧ u ≫ X.toSpec = U.toSpec ∧
    IsPullback u q π v ∧ a.f ≫ q = b.f ≫ g ∧ IsNormal T.S ∧
    QFactorial Y ∧ FanoType g ∧ Contraction g ∧
    (∃ (B : Variety k) (i : B.S ⟶ V.S),
       IsClosedImmersion i ∧ i ≫ V.toSpec = B.toSpec ∧
       Set.range i = D.locus ∧ Smooth B.toSpec) ∧
    (∃ O : V.S.Opens, (O : Set V.S) = D.locusᶜ ∧
      IsIso (a.f ∣_ (q ⁻¹ᵁ O)) ∧ IsIso (b.f ∣_ (g ⁻¹ᵁ O))) ∧
    g ⁻¹' D.locus = S.locus ∧ QRel g S.divisor 0 ∧
    (∀ R : Prime Y, ¬Horizontal g R → G R = 0) ∧
    (∀ (E : Prime T) (P : Prime X) (R : Prime Y), Horizontal g R →
      u (a.f E.val) = P.val → b.f E.val = R.val → G R = C P) ∧
    LC K (S.divisor + G)

def PrimitiveDegree (π : X.S ⟶ Z.S) (w : Divisor X →ₗ[ℝ] ℝ) : Prop :=
  (∀ D : Divisor X, IntegralDiv D → ∃ n : ℤ, w D = (n : ℝ)) ∧
  (∃ D, IntegralDiv D ∧ w D = 1) ∧
  (∀ D : Divisor X, w D = 0 ↔ NumEq π D 0) ∧
  (∀ D : Divisor X, Ample π D → 0 < w D)

def RankOneCompletion (π : X.S ⟶ Z.S) (K B : Divisor X) (I : Set ℚ) : Prop :=
  IsIso Z.toSpec ∧ Contraction π ∧ RankOne π ∧ QFactorial X ∧
  Ample π (-K) ∧ KltPair K B ∧ Coefficients B I ∧ QRel π (K + B) 0

/-! ## Rational marks and triangular arrays -/

def Fractions {ι : Type} [Fintype ι] (B D : Divisor X) (R : ι → Divisor X) : Prop :=
  ∀ (m : ℤ) (z : ι → ℤ) (P : Prime X),
    Int.fract ((m • D + ∑ i, z i • R i) P) ≤ B P

def RationalPair (K B : Divisor X) : Prop :=
  KltPair K B ∧ RationalDiv B ∧ QCartier (K + B)

def DivisorThreshold (p dim : ℕ) {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X : Variety k) (K B D : Divisor X) (G : Fin n → Divisor X),
    topologicalKrullDim X.S ≤ dim ∧ RationalPair K B ∧ 0 ≤ D ∧ QCartier D ∧
    (∀ i, 0 ≤ G i ∧ QCartier (G i)) ∧ Fractions B (K + B) (Fin.cons D G) ∧
    KltPair K (B + ∑ i, w i • G i) ∧
    IsGreatest {s : ℝ | 0 ≤ s ∧ LC K (B + (∑ i, w i • G i) + s • D)} t

def Triangular (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  (∀ i j, 0 ≤ e i j) ∧ (∀ i, 0 < e i i) ∧
    ∀ i, ∑ j ∈ Finset.range (i+1), e i j * ls j = 1

def row {A : Type*} [AddCommMonoid A] [Module ℝ A]
    {m : ℕ} (e : ℕ → ℕ → ℚ) (i : Fin m) (R : Fin m → A) : A :=
  ∑ j : Fin m, if j ≤ i then (e i.val j.val : ℝ) • R j else 0

def CommonDenominator (ls : ℕ → ℚ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N : ℚ) * ls i = z

def DivisorRows (p d m : ℕ) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X Z : Variety k) (π : X.S ⟶ Z.S) (K B L : Divisor X) (R : Fin m → Divisor X),
    topologicalKrullDim X.S ≤ d ∧ topologicalKrullDim Z.S < topologicalKrullDim X.S ∧
    Contraction π ∧ LC K B ∧ RationalDiv B ∧ L = -(K+B) ∧
    (∃ D : Divisor X, RationalDiv D ∧ 0 ≤ D ∧ QRel π L D ∧
        ∃ P : Prime X, Horizontal π P ∧ 0 < D P) ∧
    (∀ i, 0 ≤ R i ∧ QCartier (R i) ∧ QRel π (R i) ((ls i.val : ℝ) • L) ∧
      LC K (B + row e i R)) ∧ Fractions B L R

/-! ## Finite systems -/

structure Mark (X : Variety k) where
  G : Divisor X
  V : Submodule k X.F
  finite : Module.Finite k V
  ne : V ≠ ⊥
  rational : QCartier G
  effective : ∀ f ∈ V, f ≠ 0 → ∀ P : Prime X, 0 ≤ G P + (ord P f : ℝ)

def MarkOrder (a : Modification W X) (E : Prime W) (M : Mark X) (d : ℝ) : Prop :=
  ∃ b : ℝ, PullbackCoeff a M.G E b ∧
    IsLeast {r : ℝ | ∃ f ∈ M.V, f ≠ 0 ∧ r = b + (ord E (a.pull f) : ℝ)} d

def TestSystems {m : ℕ} (K B : Divisor X) (M : Fin m → Mark X) (w : Fin m → ℝ)
    (strict : Bool) : Prop :=
  ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
    ∃ (d : ℝ) (v : Fin m → ℝ), LogDiscrepancy a K B E d ∧
      (∀ i, MarkOrder a E (M i) (v i)) ∧
      if strict then ∑ i, w i * v i < d else ∑ i, w i * v i ≤ d

def CommonPlace {m : ℕ} (K B : Divisor X) (M : Fin m → Mark X) (ls : ℕ → ℚ) : Prop :=
  ∃ (T : Variety k) (a : Modification T X) (E : Prime T) (d : ℝ),
    IsNormal T.S ∧ LogDiscrepancy a K B E d ∧
      ∀ i, MarkOrder a E (M i) ((ls i.val : ℝ) * d)

def SystemThreshold (p l : ℕ) {n : ℕ} (w : Fin n → ℝ) (t : ℝ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X : Variety k) (K B : Divisor X) (M : Fin (n+1) → Mark X),
    topologicalKrullDim X.S = l ∧ RationalPair K B ∧
    Fractions B (K+B) (fun i => (M i).G) ∧
    TestSystems K B M (Fin.cons 0 w) true ∧
    IsGreatest {s : ℝ | 0 ≤ s ∧ TestSystems K B M (Fin.cons s w) false} t

def rowWeights {m : ℕ} (e : ℕ → ℕ → ℚ) (i j : Fin m) : ℝ :=
  if j ≤ i then e i.val j.val else 0

def SystemRows (p l m : ℕ) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X : Variety k) (K B : Divisor X) (M : Fin m → Mark X),
    topologicalKrullDim X.S = l ∧ RationalPair K B ∧
    Fractions B (K+B) (fun i => (M i).G) ∧
    (∀ i, TestSystems K B M (rowWeights e i) false) ∧ CommonPlace K B M ls

/-! ## Leading sections on a chart -/

/-- Sections in the ideal times a Cartier twist, checked in a local frame. -/
def inIdeal (I : X.S.IdealSheafData) (D : Divisor X) (s : X.F) : Prop :=
  ∀ x : X.S, ∃ (V : X.S.affineOpens) (_ : x ∈ V.val) (t : X.F),
    EquationOn D V.val t ∧ ∃ (y : Γ(X.S, V.val)) (_ : Nonempty V.val),
      y ∈ I.ideal V ∧ X.S.germToFunctionField V.val y = t * s

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]

def ValuationOn {G : Type*} [AddCommGroup G] [LinearOrder G] (k : Type u) [Field k]
    (A : Type u) [CommRing A] [Algebra k A] (v : A → G) : Prop :=
  (∀ f g, f ≠ 0 → g ≠ 0 → v (f*g) = v f + v g) ∧
  (∀ c : k, c ≠ 0 → v (algebraMap k A c) = 0) ∧
  ∀ f g, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (v f) (v g) ≤ v (f+g)

structure LeadingChart (K B : Divisor X) (A : Type u)
    [CommRing A] [IsDomain A] [Algebra k A] where
  base : Variety k
  π : X.S ⟶ base.S
  affine : IsAffine base.S
  proj : ProjectiveOver π
  H : Divisor X
  ample : Ample π H
  rational : QCartier H
  a : A → ℤ
  u : A → ℝ
  order : ValuationOn k A a
  value : ValuationOn k A u
  nonneg : ∀ f, f ≠ 0 → 0 ≤ u f
  G : A → Divisor X
  shifts : ∀ f, f ≠ 0 → 0 ≤ G f ∧ QCartier (G f)
  add : ∀ f g, f ≠ 0 → g ≠ 0 → G (f*g) = G f + G g
  frac : ∀ (n : ℕ) (f : Fin n → A), (∀ i, f i ≠ 0) → Fractions B (K+B) (G ∘ f)
  period : ℕ
  pos : 0 < period
  lead : ℕ → A →ₗ[k] X.F
  sections : ∀ m : ℕ, 0 < m → period ∣ m → Cartier (m • H) ∧
    ∀ f, f ≠ 0 → -(m : ℤ) ≤ a f →
      (lead m f = 0 ↔ -(m : ℤ) < a f) ∧
      (a f = -(m : ℤ) → Principal (G f - m • H) (lead m f))
  ideal : X.S.IdealSheafData
  nonzero : ideal.support ≠ ⊤
  realize : ∃ n : ℕ, ∀ m ≥ n, period ∣ m → ∀ s : X.F,
    s ≠ 0 → inIdeal ideal (m • H) s →
      ∃ f, f ≠ 0 ∧ a f = -(m : ℤ) ∧ lead m f = s
  q : ℝ
  qpos : 0 < q
  bound : ∀ (n : ℕ) (f : Fin n → A) (w : Fin n → ℚ), (∀ i, f i ≠ 0 ∧ 0 ≤ w i) →
    q < ∑ i, (w i : ℝ) * (a (f i) : ℝ) →
    LC K (B + ∑ i, (w i : ℝ) • G (f i)) → ∑ i, (w i : ℝ) * u (f i) ≤ 1

def LeadingColumn {K B : Divisor X} (C : LeadingChart K B A) (M : Mark X)
    (d : ℤ) (t : ℚ) : Prop :=
  ∃ (V : Submodule k A) (L : A →ₗ[k] X.F), Module.Finite k V ∧ V.map L = M.V ∧
    IsLeast {z | ∃ f ∈ V, f ≠ 0 ∧ C.a f = z} d ∧
    IsLeast {z | ∃ f ∈ V, f ≠ 0 ∧ C.u f = z} (t : ℝ) ∧
    ∀ f ∈ V, f ≠ 0 → (L f = 0 ↔ d < C.a f) ∧
      (C.a f = d → Principal (C.G f - M.G) (L f))

def LeadingRows {K B : Divisor X} (C : LeadingChart K B A) {m : ℕ}
    (M : Fin (m+1) → Mark X) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ d : Fin (m+1) → ℤ, (∀ i, LeadingColumn C (M i) (d i) (ls i.val)) ∧
    (∀ i, TestSystems K B M (rowWeights e i) false) ∧
    C.q < ∑ i, rowWeights e (Fin.last m) i * (d i : ℝ)

def ChartPrefix (p l m : ℕ) (ls : ℕ → ℚ) (e : ℕ → ℕ → ℚ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X : Variety k) (K B : Divisor X) (A : Type u) (_ : CommRing A)
    (_ : IsDomain A) (_ : Algebra k A) (C : LeadingChart K B A)
    (M : Fin (m+1) → Mark X),
    topologicalKrullDim X.S = l ∧ RationalPair K B ∧ LeadingRows C M ls e

end BCHM.Bounded
end
end
