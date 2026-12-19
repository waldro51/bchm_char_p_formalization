module

public import BCHM.Basic
public import BCHM.Intersection
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# First birational degree at a fixed prime

Statements for §5. Hilbert degrees use the leading coefficient of the series of
products. All local orders are taken in the actual local rings, including those
of varieties over imperfect function fields.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

def complete (D : Divisor X) (m : ℕ) : Set X.F :=
  {s | IsSection D ⊤ m s}

def ratios {F : Type u} [Field F] (V : Set F) : Set F :=
  {z | ∃ f ∈ V, ∃ g ∈ V, g ≠ 0 ∧ z = f / g}

def BirationalSeries (X : Variety k) (V : Set X.F) : Prop :=
  IntermediateField.adjoin k (ratios V) = ⊤

/-- An ε discrepancy margin for the bare variety. -/
def BareMargin (K : Divisor X) (ε : ℝ) : Prop :=
  ∀ (W : Variety k), IsNormal W.S → ∀ a : Modification W X,
    ∃ L : Divisor W, IsCanonical L ∧ PushesTo a L K ∧
      ∀ E : Prime W, ∃ d : ℝ, PullbackCoeff a K E d ∧ ε ≤ 1 + L E - d

def AbsoluteAmple (D : Divisor X) : Prop :=
  ∃ (V : Variety k) (π : X.S ⟶ V.S), IsIso V.toSpec ∧ ProjectiveOver π ∧ Ample π D

def Fano (K : Divisor X) (d : ℕ) (ε : ℝ) : Prop :=
  IsNormal X.S ∧ IsHProjective X.toSpec ∧ topologicalKrullDim X.S = d ∧
    IsCanonical K ∧ QCartier K ∧ AbsoluteAmple (-K) ∧ BareMargin K ε

/-- The least degree is computed for the complete Weil systems, with no index multiplier. -/
def FirstDegree (K : Divisor X) (r : ℕ) : Prop :=
  IsLeast {j : ℕ | 0 < j ∧ BirationalSeries X (complete (-K) j)} r

/-! ## Products, jets and moving degrees -/

def products {F : Type u} [Field F] (V : Set F) (m : ℕ) : Set F :=
  {z | ∃ s : Fin m → F, (∀ i, s i ∈ V) ∧ z = ∏ i, s i}

def Growth (h : ℕ → ℕ) (d : ℕ) (v : ℝ) : Prop :=
  Tendsto (fun m : ℕ => (d.factorial : ℝ) * h m / (m : ℝ) ^ d) atTop (𝓝 v)

def MovingDegree (X : Variety k) (V : Set X.F) (d : ℕ) (v : ℝ) : Prop :=
  Growth (fun m => Module.finrank k (Submodule.span k (products V m))) d v

def Volume (L : Divisor X) (d : ℕ) (v : ℝ) : Prop :=
  Growth (fun m => Module.finrank k (Submodule.span k (complete L m))) d v

/-- A rational local equation of an integral Cartier divisor. -/
def Equation (D : Divisor X) (x : X.S) (t : X.F) : Prop :=
  t ≠ 0 ∧ ∃ V : X.S.Opens, x ∈ V ∧
    ∀ P : Prime X, P.val ∈ V → D P = (ord P t : ℝ)

def Vanishes (D : Divisor X) (m : ℕ) (s : X.F) (x : X.S) (a : ℕ) : Prop :=
  ∃ t : X.F, Equation (m • D) x t ∧
    ∃ z : X.S.presheaf.stalk x, z ∈ IsLocalRing.maximalIdeal _ ^ a ∧
      algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t * s

def jets (L : Divisor X) (x : X.S) (slope m : ℕ) : Set X.F :=
  {s | s ∈ complete L m ∧ Vanishes L m s x (m * slope)}

def stableBase (L : Divisor X) (x : X.S) (slope : ℕ) : Set X.S :=
  {y | ∀ m : ℕ, 0 < m → Cartier (m • L) → ∀ s ∈ jets L x slope m,
    ¬ GeneratesAt L m s y}

def componentAt (Z : Set X.S) (x y : X.S) : Prop :=
  x ∈ closure ({y} : Set X.S) ∧ closure ({y} : Set X.S) ⊆ Z ∧
    ∀ z : X.S, closure ({y} : Set X.S) ⊆ closure ({z} : Set X.S) →
      closure ({z} : Set X.S) ⊆ Z → y = z

/-- The space of restrictions to the closure of y, in a generic local frame. -/
def restrictions (L : Divisor X) (m : ℕ) (y : X.S) (t : X.F) :
    Set (X.S.residueField y) :=
  {z | ∃ s ∈ complete L m, ∃ a : X.S.presheaf.stalk y,
    algebraMap (X.S.presheaf.stalk y) X.S.functionField a = s * t ∧
    X.S.residue y a = z}

def DegreeAt (L : Divisor X) (y : X.S) (f : ℕ) (v : ℝ) : Prop :=
  letI : Algebra k (X.S.residueField y) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
      X.S.presheaf.germ ⊤ y (Set.mem_univ y) ≫ X.S.residue y).hom.toAlgebra
  ∃ (h : ℕ) (t : X.F), 0 < h ∧ Cartier (h • L) ∧ Equation (h • L) y t ∧
    Growth (fun m => Module.finrank k (Submodule.span k (restrictions L (m*h) y (t^m))))
      f ((h : ℝ)^f * v)

/-- The rational diagonal point on X after extending constants to k(X). -/
structure Diagonal (K : Divisor X) (r : ℕ) where
  Y : Variety X.F
  π : Y.S ⟶ X.S
  base : IsPullback π Y.toSpec X.toSpec
    (Spec.map (CommRingCat.ofHom (algebraMap k X.F)))
  σ : Spec (CommRingCat.of X.F) ⟶ Y.S
  sectionMap : σ ≫ Y.toSpec = 𝟙 _
  generic : σ ≫ π = X.S.fromSpecStalk (genericPoint X.S)
  x : Y.S
  image : x ∈ Set.range σ
  L : Divisor Y
  pull : ∃ n : ℕ, 0 < n ∧ Cartier (n • L) ∧ Cartier (n • r • (-K)) ∧
    ∀ Q : Prime Y, ∃ (t : X.F) (s : Y.F), LocalEquation (n • r • (-K)) (π Q.val) t ∧
      (∃ z : X.S.presheaf.stalk (π (genericPoint Y.S)),
        algebraMap (X.S.presheaf.stalk (π (genericPoint Y.S))) X.S.functionField z = t ∧ π.stalkMap (genericPoint Y.S) z = s) ∧
      s ≠ 0 ∧ (n • L) Q = (ord Q s : ℝ)
  normal : IsNormal Y.S

def maximalThrough (Z : Set X.S) (x y : X.S) (f : ℕ) : Prop :=
  componentAt Z x y ∧ topologicalKrullDim (closure ({y} : Set X.S)) = f ∧
    ∀ z, componentAt Z x z → topologicalKrullDim (closure ({z} : Set X.S)) ≤ f

def jetSlope (d B t : ℕ) : ℝ :=
  ((t : ℝ) - B) / (1 + 2*(2*(d : ℝ)+1)*B)

/-! ## Local calculation at the parameter graph -/

variable {A : Type u} [CommRing A] {b : ℕ}

def frobeniusIdeal (w : Fin b → A) (q : ℕ) : Ideal A :=
  Ideal.span (Set.range fun i => w i ^ q)

def topMonomial (w : Fin b → A) (q : ℕ) : A :=
  ∏ i, w i ^ (q-1)

def monomial (w : Fin b → A) (e : Fin b → ℕ) : A :=
  ∏ i, w i ^ e i

def Multiplicative {F : Type u} [CommRing F] (R : ℕ → Set F) : Prop :=
  1 ∈ R 0 ∧ ∀ i j, ∀ x ∈ R i, ∀ y ∈ R j, x*y ∈ R (i+j)

structure GraphData (w : Fin b → A) (ρ : A →+* k) (R : ℕ → Set A)
    (r : ℕ) (c : ℝ) where
  localRing : IsLocalRing A
  reg : IsRegularLocalRing A
  surj : Function.Surjective ρ
  parameters : Ideal.span (Set.range w) = RingHom.ker ρ
  dim : ringKrullDim A = b
  graded : Multiplicative R
  m : ℕ
  pos : 0 < m
  a : ℕ
  slope : (m : ℝ) * c ≤ a
  J : Set A
  jets : J ⊆ R (m*r) ∩ ((RingHom.ker ρ ^ a : Ideal A) : Set A)
  D : ℕ
  primary : RingHom.ker ρ ^ D ≤ Ideal.span J
  l : ℕ
  clears : ∃ z : A, ρ z ≠ 0 ∧ ∀ e : Fin b → ℕ,
    ∑ i, e i < D → z * monomial w e ∈ R (l*r)

/-- The Hasse top coefficient and the product trace in graph parameters.
These identities use only restrictions of actual sections at the generic point. -/
def TraceCoordinates (w : Fin b → A) (ρ : A →+* k) (R : ℕ → Set A)
    (q : ℕ) (T : k →+ k) : Prop :=
  ∃ (H : A →+ k) (S : A →+ A),
    (∀ j, H '' R j ⊆ ρ '' R j) ∧
    (∀ j, S '' R (q*(j+1)-1) ⊆ R j) ∧
    (∀ z ∈ frobeniusIdeal w q, H z = 0 ∧ ρ (S z) = 0) ∧
    ∀ z : A, H (z * topMonomial w q) = ρ z ∧
      ρ (S (z * topMonomial w q)) = T (ρ z)

/-! ## Bounds on polynomial presentations -/

abbrev Poly (n : ℕ) (k : Type u) [Field k] := MvPolynomial (Fin n) k

def Equations {n : ℕ} (I : Ideal (Poly n k)) (B : ℕ) : Prop :=
  ∃ f : Fin B → Poly n k, (∀ i, (f i).totalDegree ≤ B) ∧ I = Ideal.span (Set.range f)

def Embedding {n : ℕ} (H : Divisor X) (s : Fin n → X.F) : Prop :=
  Cartier H ∧ (∀ i, s i ≠ 0 ∧ s i ∈ complete H 1) ∧
  (∀ x : X.S, ∃ i, GeneratesAt H 1 (s i) x) ∧
    ∀ i, ∃ (V : X.S.Opens) (_ : Nonempty V), IsAffineOpen V ∧
      (∀ x : X.S, x ∈ V ↔ GeneratesAt H 1 (s i) x) ∧
      Set.range (fun y : Γ(X.S, V) => X.S.germToFunctionField V y) =
        ↑(Algebra.adjoin k (Set.range fun j => s j / s i))

def EmbeddedDegree {n : ℕ} (H : Divisor X) (s : Fin n → X.F) (d : ℕ) : Prop :=
  Embedding H s ∧ ∃ (m : ℕ) (v : ℝ), topologicalKrullDim X.S = m ∧
    MovingDegree X (Set.range s) m v ∧ v ≤ d

def MarkedDegree {n : ℕ} (H : Divisor X) (s : Fin n → X.F) (Z : Set X.S) (d : ℕ) : Prop :=
  ∃ (T : Variety k) (i : T.S ⟶ X.S) (a : Fin n) (t : Fin n → T.F) (m : ℕ) (v : ℝ),
    IsClosedImmersion i ∧ i ≫ X.toSpec = T.toSpec ∧ Set.range i = Z ∧
    GeneratesAt H 1 (s a) (i (genericPoint T.S)) ∧
    (∀ j, RestrictsFunction i (s j / s a) (t j)) ∧ topologicalKrullDim T.S = m ∧
    MovingDegree T (Set.range t) m v ∧ v ≤ d

def pRankBound (k : Type u) [Field k] (p b : ℕ) : Prop :=
  ∃ z : Fin (p^b) → k, ∀ t : k, ∃ a : Fin (p^b) → k, t = ∑ i, a i ^ p * z i

def BoundedGraph {m n : ℕ} (a : Modification Y X) (s : Fin n → X.F) (t : Fin m → Y.F)
    (B : ℕ) : Prop :=
  ∀ (i : Fin n) (j : Fin m), ∃ r : Fin (n+m) → Y.F,
    (∀ l : Fin n, r (Fin.castAdd m l) = a.pull (s l / s i)) ∧
    (∀ l : Fin m, r (Fin.natAdd n l) = t l / t j) ∧
    Equations (RingHom.ker (MvPolynomial.aeval r : Poly (n+m) k →ₐ[k] Y.F).toRingHom) B

/-! ## Trace and degree descent -/

def CanEmbed (V : Set X.F) (J : Divisor X) : Prop :=
  ∃ (n : ℕ) (s : Fin n → X.F), Embedding J s ∧ Set.range s ⊆ V

/-- A local perfect Frobenius pairing in the given canonical frame. -/
def PerfectTrace (K : Divisor X) (q : ℕ) (T : X.F →+ X.F) : Prop :=
  (∀ z t, T (z^q*t) = z * T t) ∧
    ∀ x : X.S, ∀ f, LocalEquation K x f →
      let R := X.S.presheaf.stalk x
      let a := algebraMap R X.S.functionField
      (∀ t : R, T (f^(q-1)*a t) ∈ Set.range a) ∧
      (∀ t : R, t ∉ Ideal.span {z : R | ∃ y ∈ IsLocalRing.maximalIdeal R, z = y^q} →
        ∃ u : R, T (f^(q-1)*a (u*t)) = 1)

def cutTrace (K J S Z : Divisor X) (q n : ℕ) : Divisor X :=
  ((1 : ℤ) - q) • K + q • J - n • S - Z

def embeddingDiv (K D : Divisor X) (h : ℕ) := -(h • K) - D

/-- The Frobenius data used at a single degree step. The cut majorizes the
division cost, and traces of its sections contain an embedding. -/
def StepData (K D D' : Divisor X) (V : ℕ → Set X.F) (p h h' r u : ℕ) : Prop :=
  ∃ (e m t n : ℕ) (α z : X.F) (T : X.F →+ X.F) (S Z F : Divisor X),
    let q := p^e
    q*(h'+1) = m*r + t + u*h + 1 ∧
    α ≠ 0 ∧ α ∈ V (m*r) ∧ z ≠ 0 ∧ z ∈ V t ∧
    (∀ v ∈ V (t+u*h), T (α*v) ∈ V h') ∧
    Principal F (α*z) ∧ u • D + F - (m*r+t) • K - q • D' ≤ n • S + Z ∧
    CanEmbed (T '' complete (cutTrace K (embeddingDiv K D' h') S Z q n) 1)
      (embeddingDiv K D' h')

/-! ## Numerical and discrepancy calculations used in the descent -/

def NefByPerturbation (D : Divisor X) : Prop :=
  RCartier D ∧ ∀ H : Divisor X, AbsoluteAmple H →
    ∀ ε : ℝ, 0 < ε → AbsoluteAmple (D + ε • H)

/-- The restricted series over the parameter field is the linear span of
the old anticanonical sections in the common function field. -/
def RestrictedSeries {L : Type u} [Field L] {W : Variety L}
    (K : Divisor X) (τ : X.F ≃+* W.F) (j : ℕ) : Set W.F :=
  ↑(Submodule.span L (τ '' complete (-K) j))

end BCHM.Bounded
end
end
