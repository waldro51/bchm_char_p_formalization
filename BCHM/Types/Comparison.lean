module

public import BCHM.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Restricted sections, Cartier operators and comparison (§8)

All divisor inequalities take place in the rational frames of Main. An image under
restriction consists of functions on the normalized prime. A single conductor works
in an entire subgroup of shifts. The auxiliary vanishing problem is expressed with
Čech cocycles in a rational frame, sufficient for the torsion-free kernel and ideal.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators

universe u
namespace BCHM.Comparison

variable {k : Type u} [Field k] {X W S Y Z : Variety k}

/-- Regular functions at x inside the rational function field. -/
def Reg (x : X.S) (f : X.F) : Prop :=
  f ∈ Set.range (algebraMap (X.S.presheaf.stalk x) X.S.functionField)

def Local (D : Divisor X) (x : X.S) (f : X.F) : Prop :=
  f = 0 ∨ ∀ P : Prime X, P.val ⤳ x → 0 ≤ (ord P f : ℝ) + D P

def Sections (D : Divisor X) : Set X.F := {f | ∀ x : X.S, Local D x f}

def Vanishes (D : Divisor X) (x : X.S) (f : X.F) : Prop :=
  f = 0 ∨ ∃ P : Prime X, P.val ⤳ x ∧ 0 < (ord P f : ℝ) + D P

def InIdeal (I : X.S.IdealSheafData) (x : X.S) (f : X.F) : Prop :=
  ∃ (V : X.S.affineOpens) (hx : x ∈ V.1) (b : Γ(X.S, V.1)),
    b ∈ I.ideal V ∧
    algebraMap (X.S.presheaf.stalk x) X.S.functionField (X.S.presheaf.germ V.1 x hx b) = f

/-- The product of an ideal and a divisorial sheaf, taken inside k(X). -/
def ProductAt (I : X.S.IdealSheafData) (D : Divisor X) (x : X.S) (f : X.F) : Prop :=
  ∃ (r : ℕ) (a b : Fin r → X.F),
    (∀ i, InIdeal I x (a i) ∧ Local D x (b i)) ∧ f = ∑ i, a i * b i

def IdealSections (I : X.S.IdealSheafData) (D : Divisor X) : Set X.F :=
  {f | ∀ x : X.S, ProductAt I D x f}

def GeneratedProduct (I : X.S.IdealSheafData) (D : Divisor X) : Prop :=
  ∀ (x : X.S) (f : X.F), ProductAt I D x f →
    ∃ (r : ℕ) (a b : Fin r → X.F),
      (∀ i, Reg x (a i) ∧ b i ∈ IdealSections I D) ∧ f = ∑ i, a i * b i

/-! ### External inputs for the two trace lemmas -/

/-- Coherent torsion-free module in a rational trivialization. Each stalk is
generated over its local ring by the same finite list throughout a neighbourhood. -/
structure Lattice (X : Variety k) (r : ℕ) where
  stalk : X.S → Set (Fin r → X.F)
  finite : ∀ x : X.S, ∃ (V : X.S.Opens) (m : ℕ) (v : Fin m → Fin r → X.F),
    x ∈ V ∧ ∀ y ∈ V, ∀ z : Fin r → X.F, z ∈ stalk y ↔
      ∃ c : Fin m → X.F, (∀ i, Reg y (c i)) ∧ z = ∑ i, c i • v i

variable {r : ℕ}

def Twist (M : Lattice X r) (D : Divisor X) (x : X.S) (z : Fin r → X.F) : Prop :=
  ∃ (m : ℕ) (a : Fin m → X.F) (v : Fin m → Fin r → X.F),
    (∀ i, Local D x (a i) ∧ v i ∈ M.stalk x) ∧ z = ∑ i, a i • v i

def TwistedGeneration (M : Lattice X r) (D : Divisor X) : Prop :=
  ∀ x z, Twist M D x z →
    ∃ (m : ℕ) (a : Fin m → X.F) (v : Fin m → Fin r → X.F),
      (∀ i, Reg x (a i) ∧ ∀ y, Twist M D y (v i)) ∧ z = ∑ i, a i • v i

/-- Vanishing of first cohomology on finite nonempty affine covers via Čech descent. -/
def H1Zero (M : Lattice X r) (D : Divisor X) : Prop :=
  ∀ (m : ℕ) (V : Fin m → X.S.affineOpens),
    (∀ i, Nonempty (V i).1) → (∀ x : X.S, ∃ i, x ∈ (V i).1) →
    ∀ c : Fin m → Fin m → Fin r → X.F,
      (∀ i j x, x ∈ (V i).1 → x ∈ (V j).1 → Twist M D x (c i j)) →
      (∀ i j l, c i j + c j l = c i l) →
      ∃ b : Fin m → Fin r → X.F, (∀ i x, x ∈ (V i).1 → Twist M D x (b i)) ∧
        ∀ i j, c i j = b j - b i

/-! ### A rational top form and its Cartier operator -/

abbrev Forms (X : Variety k) (n : ℕ) :=
  letI := X.scalars
  ↥(⋀[X.F]^n (KaehlerDifferential k X.F))

def wedge (X : Variety k) {n : ℕ} (x : Fin n → X.F) : Forms X n :=
  letI := X.scalars
  exteriorPower.ιMulti X.F n (fun i => KaehlerDifferential.D k X.F (x i))

/-- Make the choice of top form in IsCanonical explicit so traces in all degrees
and all restrictions use the same frame. -/
structure Frame (X : Variety k) (n : ℕ) where
  dim : topologicalKrullDim X.S = n
  ω : Forms X n
  nz : ω ≠ 0
  K : Divisor X
  coeff : ∀ P : Prime X, ∃ m : ℤ, K P = (m : ℝ) ∧
    IsLeast {z : ℤ | ∃ (x : Fin n → X.F) (b : X.F),
      (∀ i, Reg P.val (x i)) ∧ b ≠ 0 ∧ wedge X x = b • ω ∧ z = ord P b} (-m)

variable {n : ℕ}

/-- Extract the coefficient with all exponents q−1 after expanding in a separating
p-basis, then translate back to the chosen frame. -/
def Trace (K : Frame X n) (q : ℕ) (f g : X.F) : Prop :=
  ∃ (x : Fin n → X.F) (a : X.F) (b : (Fin n → Fin q) → X.F) (j : Fin q),
    j.val + 1 = q ∧ K.ω = a • wedge X x ∧
    a*f = ∑ i, (b i)^q * ∏ l, x l ^ (i l).val ∧ a*g = b (fun _ => j)

def Splits (p : ℕ) (K : Frame X n) (B : Divisor X) (x : X.S) : Prop :=
  ∀ b : X.F, b ≠ 0 → Reg x b → ∃ (e : ℕ) (w : X.F),
    0 < e ∧ w ≠ 0 ∧ Trace K (p^e) w 1 ∧
    ∀ P : Prime X, P.val ⤳ x →
      ((p^e : ℕ) - 1 : ℝ) * K.K P + (⌈((p^e : ℕ) - 1 : ℝ) * B P⌉ : ℝ) + ord P b ≤
        (ord P w : ℝ)

/-- Numerical convergence to the ample cone, expressed by one fixed ample
margin. This suffices for all twists occurring in the iteration. -/
def AmpleMargin (π : X.S ⟶ W.S) (C : ℕ → Divisor X) : Prop :=
  ∃ H : Divisor X, AmpleCartier π H ∧
    ∀ a : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, Nef π (C m - a • H)

/-! ### Residue along the normalization of a prime -/

structure Normalization (L : Prime X) (S : Variety k) where
  ι : S.S ⟶ X.S
  finite : IsFinite ι
  normal : IsNormal S.S
  overK : ι ≫ X.toSpec = S.toSpec
  generic : ι (genericPoint S.S) = L.val
  birational : ∀ f : S.F, ∃ a : X.F, RestrictsFunction ι a f

variable {L : Prime X}

/-- Restriction in a fixed rational frame. The divisor avoids the generic
point of the image and a common Cartier multiple gives the local equations. -/
def Restriction (ι : S.S ⟶ X.S) (D : Divisor X) (A : Divisor S) : Prop :=
  ∃ h : ℕ, 0 < h ∧ Cartier (h • D) ∧ Cartier (h • A) ∧
    ∀ P : Prime S, ∃ (f : X.F) (g : S.F),
      LocalEquation (h • D) (ι P.val) f ∧ RestrictsFunction ι f g ∧
      g ≠ 0 ∧ (h : ℝ) * A P = (ord P g : ℝ)

/-- A simple logarithmic pole with compatible residue, written in a uniformizer
and a lifted separating basis for the residue field. -/
def Residue (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n) : Prop :=
  K.K L = -1 ∧ ∃ (t a : X.F) (x : Fin n → X.F) (b : S.F) (y : Fin n → S.F),
    t ≠ 0 ∧ ord L t = 1 ∧ RestrictsFunction ν.ι a b ∧
    (∀ i, RestrictsFunction ν.ι (x i) (y i)) ∧
    K.ω = (a / t) • wedge X (Fin.cons t x) ∧ R.ω = b • wedge S y

def Adjoins (ν : Normalization L S) (K : Frame X (n+1)) (R : Frame S n)
    (B : Divisor X) (Θ : Divisor S) : Prop :=
  Residue ν K R ∧ B L = 0 ∧ 0 ≤ B ∧
    Restriction ν.ι (K.K + L.divisor + B) (R.K + Θ)

def FractionBound (D B : Divisor X) : Prop :=
  ∀ P, D P - (⌊D P⌋ : ℝ) ≤ B P

def LocalImage (ν : Normalization L S) (D : Divisor X) (x : X.S) : Set S.F :=
  {s | ∃ f : X.F, Local D x f ∧ RestrictsFunction ν.ι f s}

def FibreSections (ν : Normalization L S) (D : Divisor S) (x : X.S) : Set S.F :=
  {s | ∀ y : S.S, ν.ι y = x → Local D y s}

def RoundUp (D : Divisor X) : Divisor X :=
  D.mapRange (fun x => (⌈x⌉ : ℝ)) (by simp)

/-- Restricted systems in every weight, including negative weights. -/
def Image (ν : Normalization L S) (D : Divisor X) : Set S.F :=
  {s | ∃ f ∈ Sections D, RestrictsFunction ν.ι f s}

/-! ### Simultaneous restricted systems -/

/-- A nonzero rational function after clearing one positive denominator. -/
def QPrincipal (D : Divisor X) : Prop :=
  ∃ (h : ℕ) (f : X.F), 0 < h ∧ Principal (h • D) f

structure Setup (k : Type u) [Field k] (n : ℕ) where
  X : Variety k
  W : Variety k
  smallMap : Modification X W
  small : Small smallMap
  normalX : IsNormal X.S
  normalW : IsNormal W.S
  affine : IsAffine W.S
  L : Prime X
  S : Variety k
  ν : Normalization L S
  U : Variety k
  normalU : IsNormal U.S
  g : Modification S U
  base : U.S ⟶ W.S
  finite : IsFinite base
  comm : ν.ι ≫ smallMap.f = g.f ≫ base
  K : Frame X (n+1)
  R : Frame S n
  P : Divisor X
  B : Divisor X
  Pavoids : P L = 0
  integral : IntegralDiv P
  index : QCartier P
  ample : Ample smallMap.f (-P)
  Bq : RationalDiv B
  Bsmall : ∀ Q, B Q < 1
  coeff : ℚ
  positive : 0 < coeff
  relation : QPrincipal (K.K + L.divisor + B - (coeff : ℝ) • P)
  Δ : Divisor S
  adj : Adjoins ν K R B Δ
  klt : KltPair R.K Δ

/-- Keep the integral shift, rational multiplier and restricted principal
correction together. A shift is integral even when its restriction is not. -/
structure Shift (A : Setup k n) where
  J : Divisor A.X
  θ : ℚ
  integral : IntegralDiv J
  avoids : J A.L = 0
  rel : QPrincipal (J - (θ : ℝ) • A.P)

structure Target (A : Setup k n) where
  T : Variety k
  normal : IsNormal T.S
  τ : Modification T A.U
  H : Divisor T
  index : QCartier H
  ample : Ample τ.f H
  V : Variety k
  normalV : IsNormal V.S
  r : Modification V A.S
  π : Modification V T
  comm : r.f ≫ A.g.f = π.f ≫ τ.f
  F : Divisor V
  effective : 0 ≤ F
  graph : ∃ (P₀ : Divisor A.S) (P₁ H₁ : Divisor V),
    Restriction A.ν.ι A.P P₀ ∧ PullsTo r P₀ P₁ ∧ PullsTo π H H₁ ∧ F = P₁ - H₁
  K : Frame T n
  sameFrame : ∃ K_V : Divisor V, IsCanonical K_V ∧ PushesTo r K_V A.R.K ∧ PushesTo π K_V K.K

variable {A : Setup k n}

/-- The two rational frames are identified by the common graph. -/
def Target.transport (T : Target A) : A.S.F ≃+* T.T.F := T.r.pull.trans T.π.pull.symm

def Shifted (T : Target A) (D : Divisor A.X) (c : ℚ) (G : Divisor T.T) : Prop :=
  QCartier G ∧ ∃ (D₀ : Divisor A.S) (D₁ G₁ : Divisor T.V),
    Restriction A.ν.ι D D₀ ∧ PullsTo T.r D₀ D₁ ∧ PullsTo T.π G G₁ ∧
    G₁ = D₁ - (c : ℝ) • T.F ∧
    ∃ (h : ℕ) (f : A.X.F) (s : A.S.F), 0 < h ∧
      Principal (h • (D - (c : ℝ) • A.P)) f ∧ RestrictsFunction A.ν.ι f s ∧
      Principal (h • (G - (c : ℝ) • T.H)) (T.transport s)

def TestBoundary (A : Setup k n) (B : Divisor A.X) (c : ℚ) : Prop :=
  0 ≤ B ∧ B ≤ A.B ∧ RationalDiv B ∧
  QPrincipal (A.K.K + A.L.divisor + B - (c : ℝ) • A.P)

def ComparedBoundary (T : Target A) (B : Divisor A.X) (c : ℚ) (Λ : Divisor T.T) : Prop :=
  TestBoundary A B c ∧ Shifted T (A.K.K + A.L.divisor + B) c (T.K.K + Λ)

def Restricted (T : Target A) (J : Divisor A.X) (m : ℤ) : Set T.T.F :=
  T.transport '' Image A.ν (m • A.P + J)

def FullComparison (p : ℕ) (T : Target A) : Prop :=
  (∀ B c, TestBoundary A B c →
    ∃ Λ, ComparedBoundary T B c Λ ∧ KltPair T.K.K Λ) ∧
  (∀ D : Shift A, ∃ G, Shifted T D.J D.θ G ∧ (0 ≤ D.J → 0 ≤ G) ∧
    (∀ B c Λ, ComparedBoundary T B c Λ → ∀ m : ℤ, FractionBound (m • T.H + G) Λ) ∧
    (∀ m : ℤ, Restricted T D.J m ⊆ Sections (m • T.H + G))) ∧
  ∀ (r : ℕ) (D : Fin r → Shift A), ∃ (I : T.T.S.IdealSheafData) (N : ℕ),
    (∀ x ∈ I.support, 2 ≤ Order.coheight x) ∧
    (∀ B c Λ, ComparedBoundary T B c Λ → ∀ x, Splits p T.K Λ x → x ∉ I.support) ∧
    ∀ (a : Fin r → ℤ) (m : ℤ),
      let J := ∑ i, a i • (D i).J
      let θ := ∑ i, (a i : ℚ) * (D i).θ
      ∀ G, Shifted T J θ G →
        ((N : ℚ) ≤ (m : ℚ) + θ → IdealSections I (m • T.H + G) ⊆ Restricted T J m) ∧
        Restricted T J m ⊆ Sections (m • T.H + G)

/-! ### The stages of the comparison argument -/

def Orders (A : Setup k n) (v : A.S.F → ℤ) (m : ℕ) : Set ℤ :=
  {a | ∃ s ∈ Image A.ν (m • A.P), s ≠ 0 ∧ a = v s}

/-- Real ample candidate before the proof that its coefficients are rational.
On a factorial terminalization, the coefficients agree with the upper envelope
of the normalized free parts. -/
structure Envelope (A : Setup k n) where
  T : Variety k
  normal : IsNormal T.S
  τ : Modification T A.U
  H : Divisor T
  ample : Ample τ.f H
  Z : Variety k
  fac : QFactorial Z
  r : Modification Z A.S
  KZ : Divisor Z
  ΔZ : Divisor Z
  crepant : IsCanonical KZ ∧ PushesTo r KZ A.R.K ∧
    PullsTo r (A.R.K + A.Δ) (KZ + ΔZ) ∧ KltPair KZ ΔZ
  terminal : ∀ (Y : Variety k), IsNormal Y.S → ∀ (h : Modification Y Z) (E : Prime Y),
    1 < Order.coheight (h.f E.val) → ∀ d, LogDiscrepancy h KZ ΔZ E d → 1 < d
  V : Variety k
  normalV : IsNormal V.S
  μ : Modification V Z
  π : Modification V T
  comm : μ.f ≫ r.f ≫ A.g.f = π.f ≫ τ.f
  upper : ∀ (Y : Variety k), IsNormal Y.S → ∀ (h : Modification Y V)
    (E : Prime Y) (m : ℕ), 0 < m → Cartier (m • A.P) →
    ∀ (H' : Divisor V) (b : ℝ), PullsTo π H H' → PullbackCoeff h H' E b →
      ∀ a ∈ Orders A (fun s => ord E (h.pull (μ.pull (r.pull s)))) m, 0 ≤ a + (m : ℝ) * b
  sharp : ∀ (H' : Divisor V) (M : Divisor Z), PullsTo π H H' → PushesTo μ H' M →
    ∀ E : Prime Z, IsGLB {x : ℝ | ∃ (m : ℕ) (a : ℤ),
      0 < m ∧ Cartier (m • A.P) ∧ a ∈ Orders A (fun s => ord E (r.pull s)) m ∧
      x = (a : ℝ) / m} (-M E)

/-- Transport a rational principal relation to the still real polarization,
using the function fields identified by the graph of the terminalization. -/
def Envelope.transfer (M : Envelope A) (D : Divisor A.X) (c : ℚ)
    (G : Divisor M.T) : Prop :=
  ∃ (d : ℕ) (b : A.X.F) (s : A.S.F), 0 < d ∧
    Principal (d • (D - (c : ℝ) • A.P)) b ∧ RestrictsFunction A.ν.ι b s ∧
    Principal (d • (G - (c : ℝ) • M.H)) (M.π.pull.symm (M.μ.pull (M.r.pull s)))

def StandardCoefficients (D : Divisor X) : Prop :=
  ∀ E, ∃ e : ℕ, 0 < e ∧ D E = 1 - 1 / (e : ℝ)

def Marked (K D P : Divisor X) (J : Fin r → Divisor X) : Prop :=
  StandardCoefficients D ∧ ∀ (a b : ℤ) (c : Fin r → ℤ),
    FractionBound (a • (K + D) + b • P + ∑ i, c i • J i) D

/-! ### Two floors and a common cut -/

/-- The hypotheses shared by the two-floor comparison and the wall arguments.
The relative Picard rank is imposed separately. -/
structure TwoFloors (X W : Variety k) where
  f : Modification X W
  contr : Contraction f.f
  affine : IsAffine W.S
  small : Small f
  factorial : QFactorial X
  S : Prime X
  A : Prime X
  distinct : S ≠ A
  K : Divisor X
  B : Divisor X
  dlt : Dlt K (S.divisor + A.divisor + B)
  rational : RationalDiv B
  floor : 0 ≤ B ∧ B S = 0 ∧ B A = 0 ∧ ∀ P, B P < 1
  negative : Ample f.f (-S.divisor)
  ρ : ℚ
  κ : ℚ
  pos : 0 < κ
  relation : QPrincipal (A.divisor + (ρ : ℝ) • S.divisor)
  adjoint : QPrincipal (K + S.divisor + A.divisor + B - (κ : ℝ) • S.divisor)

variable {D : TwoFloors X W}

def HasFlip (D : TwoFloors X W) : Prop :=
  FlipExists D.f D.K (D.S.divisor + D.A.divisor + D.B)

structure Crossing (D : TwoFloors X W) where
  x : X.S
  codim : Order.coheight x = 2
  cut : D.S.locus ∩ D.A.locus = closure {x}
  snc : SNCAt (D.S.divisor + D.A.divisor + D.B) x
  P : Divisor X
  Q : Divisor X
  avoids : x ∉ support P ∧ x ∉ support Q
  t : X.F
  u : X.F
  z : X.F
  h : ℕ
  l : ℤ
  positive : 0 < h
  slope : D.ρ = (l : ℚ) / h
  divt : Principal (D.S.divisor - P) t
  divu : Principal (D.A.divisor - Q) u
  divz : Principal (h • Q + l • P) z

variable {C : Crossing D}

def Retained (C : Crossing D) : Prop := Order.coheight (D.f.f C.x) = 2

def Weight (C : Crossing D) (i j : ℤ) : Divisor X := i • C.P + j • C.Q

/-- Data on one of the two floors. The two signed degrees are kept throughout. -/
structure Side (C : Crossing D) (L : Prime X) where
  U : Variety k
  ν : Normalization L U
  T : Variety k
  normal : IsNormal T.S
  π : T.S ⟶ W.S
  projective : ProjectiveOver π
  V : Variety k
  normalV : IsNormal V.S
  r : Modification V U
  s : Modification V T
  comm : r.f ≫ ν.ι ≫ D.f.f = s.f ≫ π
  H : Divisor T
  Q : Divisor T
  I : T.S.IdealSheafData
  Λ : Divisor T
  K : Divisor T

def Side.field (R : Side C L) : R.U.F ≃+* R.T.F := R.r.pull.trans R.s.pull.symm
def Side.weight (R : Side C L) (i j : ℤ) : Divisor R.T := i • R.H + j • R.Q
def Side.image (R : Side C L) (i j : ℤ) : Set R.T.F :=
  R.field '' Image R.ν (Weight C i j)

def Side.Valid (R : Side C L) : Prop :=
  QCartier R.H ∧ Ample R.π R.H ∧ QCartier R.Q ∧
  (∃ z : R.U.F, RestrictsFunction R.ν.ι C.z z ∧
    Principal (C.h • R.Q + C.l • R.H) (R.field z)) ∧
  KltPair R.K R.Λ ∧ (∀ i j, FractionBound (R.weight i j) R.Λ) ∧
  (∀ y ∈ R.I.support, 2 ≤ Order.coheight y) ∧
  ∃ N : ℕ, ∀ i j : ℤ, R.image i j ⊆ Sections (R.weight i j) ∧
    ((N : ℚ) ≤ (i : ℚ) - D.ρ * j → IdealSections R.I (R.weight i j) ⊆ R.image i j)

def OtherDivisor (R : Side C L) (i j : ℤ) (f : X.F) (G : Divisor R.T) : Prop :=
  ∃ b : R.U.F, RestrictsFunction R.ν.ι f b ∧ Principal (G - R.weight i j) (R.field b)

/-- A model of the common normalized cut. Its function field is identified
with the residue field at the generic point of the crossing. -/
structure Cut (C : Crossing D) where
  G : Variety k
  π : G.S ⟶ W.S
  projective : ProjectiveOver π
  normal : IsNormal G.S
  H : Divisor G
  Q : Divisor G
  z : G.F
  res : X.S.presheaf.stalk C.x →+* G.F
  onto : Function.Surjective res
  ker : RingHom.ker res = IsLocalRing.maximalIdeal (X.S.presheaf.stalk C.x)

def Cut.reduces (G : Cut C) (f : X.F) (b : G.G.F) : Prop :=
  ∃ a : X.S.presheaf.stalk C.x,
    algebraMap (X.S.presheaf.stalk C.x) X.S.functionField a = f ∧ G.res a = b

def Cut.OnSide (G : Cut C) (R : Side C L) (i j : ℤ) (f : X.F) : Prop :=
  ∃ (E : Prime R.T) (ν : Normalization E G.G), ν.ι ≫ R.π = G.π ∧
    OtherDivisor R i j f E.divisor ∧ Plt R.K (R.Λ + E.divisor) ∧
    (∀ y : G.G.S, Order.coheight y ≤ 1 → ν.ι y ∉ R.I.support) ∧
    Restriction ν.ι R.H G.H ∧ Restriction ν.ι R.Q G.Q ∧
    ∀ (a : X.F) (b : G.G.F), G.reduces a b →
      ∃ c : R.U.F, RestrictsFunction R.ν.ι a c ∧ RestrictsFunction ν.ι (R.field c) b

def Cut.Valid (G : Cut C) : Prop :=
  G.π (genericPoint G.G.S) = D.f.f C.x ∧ QCartier G.H ∧ Ample G.π G.H ∧ QCartier G.Q ∧
  G.reduces C.z G.z ∧ Principal (C.h • G.Q + C.l • G.H) G.z ∧
  ∃ (R : Side C D.S) (U : Side C D.A),
    R.Valid ∧ U.Valid ∧ G.OnSide R 0 1 C.u ∧ G.OnSide U 1 0 C.t

/-- An expansion in the two parameters with regular coefficients and no terms
below the prescribed weight. Higher-order remainders can be absorbed into such
a finite expansion since the parameters generate the maximal ideal. -/
def Initial (G : Cut C) (a b d : ℕ) (f : X.F) (c : ℕ → ℕ → G.G.F) : Prop :=
  ∃ (M : ℕ) (w : ℕ → ℕ → X.F), d < M ∧
    (∀ i j, G.reduces (w i j) (c i j) ∧ (a*i + b*j < d → w i j = 0)) ∧
    f = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, w i j * C.t^i * C.u^j

def Localized (C : Crossing D) (v : X.F) (e : ℕ) (i j : ℤ) : Set X.F :=
  {f | ∃ m : ℕ, v ^ m * f ∈ Sections (Weight C (i + (m : ℤ) * e) j)}

/-! ### The normalized pencil and the signed charts -/

/-- Universal property of the normalization of a rational function's graph
among normal projective birational models. -/
def GraphOf (f : X.F) (h : Modification Y X) : Prop :=
  IsNormal Y.S ∧ (∀ y : Y.S, Reg y (h.pull f) ∨ Reg y (h.pull f)⁻¹) ∧
    ∀ (Z : Variety k), IsNormal Z.S → ∀ g : Modification Z X,
      (∀ z : Z.S, Reg z (g.pull f) ∨ Reg z (g.pull f)⁻¹) →
      ∃! i : Z.S ⟶ Y.S, i ≫ h.f = g.f

structure PencilWeights (C : Crossing D) where
  m : ℕ
  l : ℕ
  pos : 0 < m ∧ 0 < l
  cartier : Cartier (m • D.S.divisor) ∧ Cartier (l • D.A.divisor)
  z : X.F
  rel : Principal (m • C.P - l • C.Q) z
  slope : D.ρ = -(m : ℚ) / l

variable {J : PencilWeights C}

def PencilWeights.g (J : PencilWeights C) := Nat.gcd J.m J.l
def PencilWeights.a (J : PencilWeights C) := J.l / J.g
def PencilWeights.b (J : PencilWeights C) := J.m / J.g
def PencilWeights.μ (J : PencilWeights C) : X.F := J.z⁻¹ * C.u ^ J.l / C.t ^ J.m

structure Pencil (J : PencilWeights C) where
  Y : Variety k
  V : Variety k
  r : Modification Y X
  s : Modification V W
  f : Modification Y V
  gx : GraphOf J.μ r
  gw : GraphOf (D.f.pull.symm J.μ) s
  comm : f.f ≫ s.f = r.f ≫ D.f.f
  E : Prime Y
  P : Divisor Y
  exceptional : r.f E.val = C.x
  pull : PullsTo r C.P P

def Pencil.regular (B : Pencil J) : Set B.V.S :=
  {x | Reg x (B.s.pull (D.f.pull.symm J.μ))}

def Pencil.torus (B : Pencil J) : Set B.V.S :=
  {x | Reg x (B.s.pull (D.f.pull.symm J.μ)) ∧ Reg x (B.s.pull (D.f.pull.symm J.μ))⁻¹}

def Pencil.Properties (B : Pencil J) : Prop :=
  QFactorial B.Y ∧ Small B.f ∧ RankOne B.f.f ∧ Contraction B.f.f ∧
  IntegralDiv B.P ∧ Ample B.f.f (-B.P) ∧
  (∀ E : Prime B.Y, Order.coheight (B.r.f E.val) ≠ 1 → E = B.E) ∧
  ∃ S A : Prime B.Y, B.r.f S.val = D.S.val ∧ B.r.f A.val = D.A.val ∧
    PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor) ∧
    PullsTo B.r D.A.divisor (A.divisor + J.b • B.E.divisor) ∧
    Principal (J.l • A.divisor - J.m • S.divisor) (B.r.pull J.μ) ∧
    ∃ K Δ : Divisor B.Y, IsCanonical K ∧ PushesTo B.r K D.K ∧ PushesTo B.r Δ D.B ∧
      Δ B.E = 0 ∧ PullsTo B.r (D.K + D.S.divisor + D.A.divisor + D.B)
        (K + S.divisor + A.divisor + B.E.divisor + Δ) ∧
      ∀ δ : ℚ, 0 < δ → δ < 1 →
        let Θ := (1 - (δ : ℝ)) • (S.divisor + A.divisor) + B.E.divisor + Δ
        Plt K Θ ∧ Ample B.f.f (-(K + Θ))

/-- Coefficient description of one affine chart over every nonempty affine of
the base. The signs of the exponents on the two charts are opposite. -/
def SignedChart (N : Divisor S) (π : Y.S ⟶ S.S) (ι : S.F →+* Y.F)
    (ζ : Y.F) (U : Y.S.Opens) (σ : ℤ) : Prop :=
  ∀ V : S.S.affineOpens, Nonempty V.1 →
    IsAffineOpen (U ⊓ (π ⁻¹ᵁ V.1)) ∧ ∀ f : Y.F,
      (∀ y ∈ U, π y ∈ V.1 → Reg y f) ↔
      ∃ (m : ℕ) (c : Fin m → S.F),
        (∀ j x, x ∈ V.1 → Local ((σ * (j.val : ℤ)) • N) x (c j)) ∧
        f = ∑ j, ι (c j) * ζ ^ (σ * (j.val : ℤ))

structure Bundle (N : Divisor S) where
  T : Variety k
  normal : IsNormal T.S
  π : T.S ⟶ S.S
  projective : ProjectiveOver π
  dominant : π (genericPoint T.S) = genericPoint S.S
  ι : S.F →+* T.F
  pull : ∀ f, RestrictsFunction π f (ι f)
  ζ : T.F
  trans : ∀ f : Polynomial S.F, f.eval₂ ι ζ = 0 → f = 0
  rational : ∀ x : T.F, ∃ f g : Polynomial S.F, g.eval₂ ι ζ ≠ 0 ∧
    x = f.eval₂ ι ζ / g.eval₂ ι ζ
  U₀ : T.S.Opens
  Uᵢ : T.S.Opens
  cover : U₀ ⊔ Uᵢ = ⊤
  plus : SignedChart N π ι ζ U₀ 1
  minus : SignedChart N π ι ζ Uᵢ (-1)
  Z₀ : Prime T
  Zᵢ : Prime T
  axes : Z₀.locus = (Uᵢ : Set T.S)ᶜ ∧ Zᵢ.locus = (U₀ : Set T.S)ᶜ
  zero : ∃ i : S.S ⟶ T.S, IsClosedImmersion i ∧ i ≫ π = 𝟙 S.S ∧
    Set.range (⇑i) = Z₀.locus
  infinity : ∃ i : S.S ⟶ T.S, IsClosedImmersion i ∧ i ≫ π = 𝟙 S.S ∧
    Set.range (⇑i) = Zᵢ.locus
  divisor : ∃ N' : Divisor T, Restriction π N N' ∧
    Principal (Z₀.divisor - Zᵢ.divisor + N') ζ

def LocalFG (π : X.S ⟶ W.S) (P : Divisor X) (O : Set W.S) : Prop :=
  ∀ (V : W.S.affineOpens) [Nonempty (π ⁻¹ᵁ V.1)], (V.1 : Set W.S) ⊆ O →
    let scalars : Set (Polynomial X.F) := Set.range fun s : Γ(W.S, V.1) =>
      Polynomial.C (X.S.germToFunctionField (π ⁻¹ᵁ V.1) (π.app V.1 s))
    ∃ G : Set (Polynomial X.F), G.Finite ∧ G ⊆ SectionAlgebra π P V.1 ∧
      SectionAlgebra π P V.1 = (Subring.closure (scalars ∪ G) : Set (Polynomial X.F))

def Pencil.twist (G : Cut C) (J : PencilWeights C) : Divisor G.G :=
  J.b • G.H - J.a • G.Q

/-- Identify the chart coordinate with the residue of the primitive monomial,
and the polarization with the asymptotic orders of the restricted sections.
The test is local on the base and includes arbitrary divisible progressions. -/
structure PencilModel (B : Pencil J) (G : Cut C) where
  R : Bundle (Pencil.twist G J)
  π : R.T.S ⟶ B.V.S
  projective : ProjectiveOver π
  comm : π ≫ B.s.f = R.π ≫ G.π
  H : Divisor R.T
  pol : Restriction R.π G.H H
  ample : Ample π H
  z : G.G.F
  resz : G.reduces J.z z
  relation : Principal (J.g • Pencil.twist G J) z
  coord : RestrictsFunction π (B.s.pull (D.f.pull.symm J.μ)) ((R.ι z)⁻¹ * R.ζ ^ J.g)
  U : Variety k
  ν : Normalization B.E U
  field : U.F ≃+* R.T.F
  primitive : ∃ t : U.F, RestrictsFunction ν.ι (B.r.pull (C.u ^ J.a / C.t ^ J.b)) t ∧
    field t = R.ζ
  coefficients : ∀ a b, G.reduces a b →
    ∃ t : U.F, RestrictsFunction ν.ι (B.r.pull a) t ∧ field t = R.ι b

def PencilModel.Compares {G : Cut C} {B : Pencil J} (T : PencilModel B G) : Prop :=
  ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y T.R.T) (E : Prime Y)
    (V : B.V.S.affineOpens), T.π (a.f E.val) ∈ V.1 →
    ∀ (d : ℝ), PullbackCoeff a T.H E d → ∀ q : ℕ, 0 < q →
      IsGLB {x : ℝ | ∃ (m : ℕ) (f : B.Y.F) (s : T.U.F), 0 < m ∧ q ∣ m ∧
        IsSection B.P (B.f.f ⁻¹ᵁ V.1) m f ∧ RestrictsFunction T.ν.ι f s ∧ s ≠ 0 ∧
        x = (ord E (a.pull (T.field s)) : ℝ) / m} (-d)

/-! ### Regular subdivisions and the walls of the fan -/

abbrev Ray := ℕ × ℕ

def det (v w : Ray) : ℤ := (v.1 : ℤ) * w.2 - (v.2 : ℤ) * w.1
def slope (ρ : ℚ) (v : Ray) : ℚ := v.2 + ρ * v.1

/-- Subdivision by successive sums of neighbouring rays. -/
inductive Subdivision : List Ray → Prop
  | endpoints : Subdivision [(1,0), (0,1)]
  | insert (l r : List Ray) (v w : Ray) : Subdivision (l ++ v :: w :: r) →
      Subdivision (l ++ v :: (v+w) :: w :: r)

structure Fan (m : ℕ) where
  v : Fin (m+1) → Ray
  size : 2 ≤ m
  construction : Subdivision (List.ofFn v)
  first : v 0 = (1,0)
  last : v (Fin.last m) = (0,1)
  regular : ∀ i : Fin m, det (v i.castSucc) (v i.succ) = 1

variable {m : ℕ}

def right (F : Fan m) (E : Fin (m+1) → Prime X) (i : Fin (m+1)) : Divisor X :=
  ∑ j, if i < j then det (F.v i) (F.v j) • (E j).divisor else 0

def left (F : Fan m) (E : Fin (m+1) → Prime X) (i : Fin (m+1)) : Divisor X :=
  ∑ j, if j < i then det (F.v j) (F.v i) • (E j).divisor else 0

def wall (F : Fan m) (E : Fin (m+1) → Prime X) (i : Fin m) : Divisor X :=
  ∑ j : Fin (m+1), if j = 0 ∨ j = Fin.last m then 0
    else if j ≤ i.castSucc then left F E j else right F E j

def separated (E : Fin (m+1) → Prime X) : Prop :=
  ∀ i j, i.val + 1 < j.val → Disjoint (E i).locus (E j).locus

/-- Local lifts representing finitely many generating sections on the reduced
closed set. On overlaps they agree in the fibres at all points of that set. -/
def GeneratedOn (P : Divisor X) (Z : Set X.S) : Prop :=
  ∃ (d : ℕ) (I : Type u) (V : I → X.S.Opens) (n : ℕ) (f : I → Fin n → X.F),
    0 < d ∧ Cartier (d • P) ∧ (∀ x ∈ Z, ∃ i, x ∈ V i) ∧
    (∀ i j, IsSection P (V i) d (f i j)) ∧
    (∀ i x, x ∈ Z → x ∈ V i → ∃ j, GeneratesAt P d (f i j) x) ∧
    ∀ i i' j x, x ∈ Z → x ∈ V i → x ∈ V i' →
      Vanishes (d • P) x (f i j - f i' j)

structure Stage (F : Fan m) (i : Fin m) (X W : Variety k) where
  π : Modification X W
  affine : IsAffine W.S
  normal : IsNormal W.S
  factorial : QFactorial X
  E : Fin (m+1) → Prime X
  distinct : Function.Injective E
  disjoint : separated E
  K : Divisor X
  B : Divisor X
  rational : RationalDiv B
  dlt : Dlt K ((∑ j, (E j).divisor) + B)
  smallB : 0 ≤ B ∧ (∀ j, B (E j) = 0) ∧ ∀ P, B P < 1
  ρ : ℚ
  pos : 0 ≤ ρ
  κ : ℚ
  positive : 0 < κ
  L : Divisor X
  first : L = -∑ j, (F.v j).1 • (E j).divisor
  second : QPrincipal ((∑ j, (F.v j).2 • (E j).divisor) - (ρ : ℝ) • L)
  adjoint : QPrincipal (K + (∑ j, (E j).divisor) + B + (κ : ℝ) • L)
  span : ∀ D : Divisor X, RCartier D → ∃ (a : ℝ) (b : Fin (m+1) → ℝ),
    NumEq π.f D (a • L + ∑ j, b j • (E j).divisor)
  leftNef : ∀ j, j ≠ 0 → j ≤ i.castSucc → Nef π.f (left F E j)
  rightNef : ∀ j, j ≠ 0 → i.castSucc ≤ j → Nef π.f (right F E j)
  initial : i.val = 0 → Nef π.f L
  passed : ∀ j, j < i.castSucc → ∀ C : Curve X, C.Vertical π.f →
    Set.range (⇑C.f) ⊆ (E j).locus → degree C L ≤ 0
  generic : ∃ U : W.S.Opens, π.f (E i.castSucc).val ∈ U ∧
    ∀ C : Curve X, C.Vertical π.f → (∃ x, π.f (C.f x) ∈ U) → degree C L = 0

/-! ### Fixed generators, jets and their lifting -/

structure BigOpen (X : Variety k) (r : ℕ) where
  V : Fin r → X.S.affineOpens
  nonempty : ∀ i, Nonempty (V i).1
  large : ∀ x : X.S, Order.coheight x < 3 → ∃ i, x ∈ (V i).1

def Cocycle (U : BigOpen X r) (P : Divisor X) (z : Fin r → Fin r → X.F) : Prop :=
  (∀ i j x, x ∈ (U.V i).1 → x ∈ (U.V j).1 → Local P x (z i j)) ∧
  ∀ i j k, z i j + z j k = z i k

def Coboundary (U : BigOpen X r) (P : Divisor X) (z : Fin r → Fin r → X.F) : Prop :=
  ∃ b : Fin r → X.F, (∀ i x, x ∈ (U.V i).1 → Local P x (b i)) ∧
    ∀ i j, z i j = b j - b i

def Jet (U : BigOpen X r) (P : Divisor X) (E : Prime X) (m L : ℕ) (f : Fin r → X.F) : Prop :=
  (∀ i, IsSection P (U.V i).1 m (f i)) ∧
  ∀ i j x, x ∈ (U.V i).1 → x ∈ (U.V j).1 → Local (m • P - L • E.divisor) x (f i - f j)

def SourceWeight (G : Cut C) (R : Side C L) (m : ℕ) : Prop :=
  Cartier (m • R.H) ∧ Cartier (m • G.H) ∧
  ∃ (r : ℕ) (f : Fin r → R.T.F), (∀ i, f i ∈ Sections (m • R.H)) ∧
    (∀ y : R.T.S, ∃ i, GeneratesAt R.H m (f i) y) ∧
    ∀ y : R.T.S, y ∉ R.I.support → ∀ d : ℕ, 0 < d → ∀ i,
      ∃ (e h : ℕ) (b g : R.T.F), 0 < e ∧ d ∣ e ∧ b ∈ R.image e 0 ∧
        GeneratesAt R.H e b y ∧ g ∈ R.image ((m + h*e : ℕ) : ℤ) 0 ∧ f i = g / b^h

/-! ### Running the wall sequence and returning from the pencil -/

structure FanModel (F : Fan m) (W : Variety k) where
  Y : Variety k
  f : Modification Y W
  fac : QFactorial Y
  E : Fin (m+1) → Prime Y
  distinct : Function.Injective E
  apart : separated E

def FanModel.total {F : Fan m} (T : FanModel F W) : Divisor T.Y :=
  ∑ j, (F.v j).1 • (T.E j).divisor

def Starts {F : Fan m} (C : Crossing D) (T : FanModel F W) : Prop :=
  ∃ (p : Modification T.Y X) (K B : Divisor T.Y),
    p.f ≫ D.f.f = T.f.f ∧ p.f (T.E 0).val = D.S.val ∧
    p.f (T.E (Fin.last m)).val = D.A.val ∧
    (∀ i, i ≠ 0 → i ≠ Fin.last m → p.f (T.E i).val = C.x) ∧
    (∀ E : Prime T.Y, Order.coheight (p.f E.val) ≠ 1 → ∃ i, T.E i = E) ∧
    PullsTo p D.S.divisor T.total ∧
    PullsTo p D.A.divisor (∑ i, (F.v i).2 • (T.E i).divisor) ∧
    PushesTo p K D.K ∧ PushesTo p B D.B ∧ (∀ i, B (T.E i) = 0) ∧
    Dlt K ((∑ i, (T.E i).divisor) + B) ∧
    PullsTo p (D.K + D.S.divisor + D.A.divisor + D.B)
      (K + (∑ i, (T.E i).divisor) + B)

def Advances {F : Fan m} (T U : FanModel F W) (i : Fin m) : Prop :=
  ∃ (V : Variety k) (g : Modification T.Y V) (h : Modification U.Y V)
    (v : Modification V W) (M : Divisor V),
    g.f ≫ v.f = T.f.f ∧ h.f ≫ v.f = U.f.f ∧
    Small g ∧ Small h ∧ Contraction g.f ∧ Contraction h.f ∧
    (IsIso g.f ∨ RankOne g.f) ∧ Ample v.f M ∧ PullsTo g M (wall F T.E i) ∧
    Ample g.f (-T.total) ∧ Ample h.f U.total ∧
    (∀ j, g.f (T.E j).val = h.f (U.E j).val) ∧
    ∀ C : Curve U.Y, C.Vertical U.f.f → Set.range (⇑C.f) ⊆ (U.E i.castSucc).locus →
      0 ≤ degree C U.total

def OffSecond (D : TwoFloors X W) : Prop :=
  LocalFG D.f.f D.S.divisor (D.f.f '' D.A.locus)ᶜ

def Suitable (ρ : ℚ) (F : Fan m) (N b : ℕ) : Prop :=
  (∃ j : Fin (m+1), j.val = 1 ∧ N ≤ (F.v j).1 ∧ (F.v j).2 = 1) ∧
    ∀ i : Fin m, 0 < i.val →
      2*(b : ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) * slope ρ (F.v i.succ)

end BCHM.Comparison
end
end
