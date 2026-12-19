module

public import BCHM.Basic
public import BCHM.Adjunction
public import BCHM.Cone
public import BCHM.Types.Directed
public import BCHM.Types.Valuations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Finiteness.Defs

/-! ## Contractions, linear systems and the graph argument (§§12–17)

We use normal models for divisor calculations. A closed subset of the target
is represented by its points and its numerical cone is taken in the ambient
space. A common-zero component is specified by its generic point. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical

universe u

namespace BCHM.Graphs

variable {k : Type u} [Field k] {X Y W U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

/-! ### Negative floor contractions and inversion -/

def SeesFloor (B : Divisor X) (α : CurveClass X) : Prop :=
  ∃ S : Prime X, B S = 1 ∧ α S.divisor < 0

def Descends (f : X.S ⟶ W.S) (P : Divisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ BaseTwist f (m • P)

def Enumerates {r : ℕ} (a : Modification X W) (E : Fin r → Prime X) : Prop :=
  Function.Injective E ∧ ∀ P : Prime X, P ∈ Set.range E ↔ Order.coheight (a.f P.val) ≠ 1

def Spanning {r : ℕ} (a : Modification X W) (E : Fin r → Prime X) : Prop :=
  ∀ D : Divisor X, RCartier D → ∃ t : Fin r → ℝ, NumEq a.f D (∑ i, t i • (E i).divisor)

def Independent {r : ℕ} (h : Fin r → ℝ) : Prop :=
  ∀ b : Fin r → ℚ, ∑ i, (b i : ℝ) * h i = 0 → ∀ i, b i = 0

def Along (K B : Divisor X) (Z : Set X.S) (strict : Bool) : Prop :=
  SubPair K B ∧ ∃ V : X.S.Opens, Z ⊆ V ∧
    ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (P : Prime T),
      a.f P.val ∈ V → ∃ d, LogDiscrepancy a K B P d ∧ 0 ≤ d ∧
        (strict = true → Order.coheight (a.f P.val) ≠ 1 → 0 < d)

/-! ### The order estimate (§13) -/

def Spaces (V : Set X.F) : Prop :=
  letI := X.scalars
  (∃ t ∈ V, t ≠ 0) ∧ ∃ (n : ℕ) (f : Fin n → X.F),
    ∀ z, z ∈ V ↔ ∃ a : Fin n → k, z = ∑ i, algebraMap k X.F (a i) * f i

def Member (G : Divisor X) (f : X.F) (D : Divisor X) : Prop :=
  Principal (D-G) f ∧ 0 ≤ D

def LinearSystem (G : Divisor X) (V : Set X.F) : Prop :=
  QCartier G ∧ Spaces V ∧ ∀ f ∈ V, f ≠ 0 → ∃ D, Member G f D

def BaseSet (G : Divisor X) (V : Set X.F) : Set X.S :=
  {x | ∀ f ∈ V, ∀ D, Member G f D → x ∈ support D}

def Component (Z : Set X.S) (x : X.S) : Prop :=
  x ∈ Z ∧ ∀ y ∈ Z, x ∈ closure ({y} : Set X.S) → y = x

def FractionBound (B G : Divisor X) : Prop :=
  ∀ (j : ℤ) (P : Prime X), Int.fract ((j:ℝ) * G P) ≤ B P

/-- A normal birational model carrying the system as a free Cartier system
with relatively ample moving part. Relative ampleness enforces finiteness
over the graph. D is the fixed part, including any fractional coefficients. -/
def GraphModel (G : Divisor X) (V : Set X.F) (g : Modification Y X) (D : Divisor Y) : Prop :=
  IsNormal Y.S ∧ QCartier D ∧ 0 ≤ D ∧ ∃ M : X.F → Divisor Y,
    (∀ f ∈ V, ∀ H, Member G f H → 0 ≤ M f ∧ AmpleCartier g.f (M f) ∧
      PullsTo g H (D + M f)) ∧
    ∀ y : Y.S, ∃ f ∈ V, f ≠ 0 ∧ y ∉ support (M f)

def SystemOrder (G : Divisor X) (V : Set X.F) (g : Modification Y X)
    (E : Prime Y) (w : ℝ) : Prop :=
  IsLeast {r | ∃ f ∈ V, ∃ D, Member G f D ∧ PullbackCoeff g D E r} w

def NearPoint (K B : Divisor X) (x : X.S) (strict : Bool) : Prop :=
  SubPair K B ∧ ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
    x ∈ closure ({a.f E.val} : Set X.S) →
    ∃ d, LogDiscrepancy a K B E d ∧ 0 ≤ d ∧ (strict = true → 0 < d)

abbrev Coordinates (k : Type u) [Field k] (s : ℕ) := MvPolynomial (Fin (s+1)) k

/-- Nonnegative grading of the finite section ring for a projection to
projective s-space, specified by its homogeneous additive subgroups. -/
def SectionGrading (s : ℕ) (R : Type u) [CommRing R] [Algebra (Coordinates k s) R]
    (H : ℕ → AddSubgroup R) : Prop :=
  1 ∈ H 0 ∧ (∀ i j, ∀ a ∈ H i, ∀ b ∈ H j, a*b ∈ H (i+j)) ∧
  (∀ i (a : Coordinates k s), a.IsHomogeneous i → algebraMap _ R a ∈ H i) ∧
  ∀ b : R, ∃! f : ℕ →₀ R, (∀ i, f i ∈ H i) ∧ f.sum (fun _ z => z) = b

/-- On a cover by s+1 affine opens, a top Čech cocycle of the Cartier
sheaf O(D) is a section on their intersection. It represents a nonzero
class exactly when it is not a sum of sections omitting one open. -/
def TopClass (s : ℕ) (V : Fin (s+1) → X.S.Opens) (D : Divisor X) : Prop :=
  ∃ f : X.F, f ≠ 0 ∧ IsSection D (⨅ i, V i) 1 f ∧
    ¬ ∃ g : Fin (s+1) → X.F, (∀ i, IsSection D (⨅ j, ⨅ _ : j ≠ i, V j) 1 (g i)) ∧
      ∑ i, g i = f

/-- Top-degree duality for nonvanishing, with no perfectness or
Cohen–Macaulay assumption. K is a Weil divisor, not necessarily Cartier. -/
def DualityTest (s : ℕ) (K : Divisor X) : Prop :=
  IntegralDiv K ∧ ∀ D : Divisor X, Cartier D →
    ∀ V : Fin (s+1) → X.S.Opens,
      (∀ i, IsAffineOpen (V i) ∧ (V i : Set X.S).Nonempty) → iSup V = ⊤ →
        (TopClass s V D ↔ ∃ f : X.F, f ≠ 0 ∧ IsSection (K-D) ⊤ 1 f)

def GeneratedAmple (M : Divisor X) : Prop :=
  Cartier M ∧ AbsAmple M ∧ ∀ x : X.S, ∃ f, IsSection M ⊤ 1 f ∧ GeneratesAt M 1 f x

def NegativeFloor (a : Modification X W) (K : Divisor X) (S : Prime X)
    (B : Divisor X) : Prop :=
  QFactorial X ∧ Plt K (S.divisor+B) ∧ RationalDiv B ∧ B S = 0 ∧
  (∀ P, B P < 1) ∧ Small a ∧ Contraction a.f ∧ RankOne a.f ∧
  Ample a.f (-S.divisor) ∧ Ample a.f (-(K + S.divisor + B))

def Slope (K : Divisor X) (S : Prime X) (B : Divisor X) (q : ℚ) : Prop :=
  0 < q ∧ ∃ m : ℕ, 0 < m ∧ ∃ t, Principal (m • (K + S.divisor + B - (q:ℝ) • S.divisor)) t

/-! ### Graph programs and charts (§14)

T is a fixed model of the common function field. Every chart carries an
identification with it, so orders, marks and prescriptions can be compared
without changing types. A chart need not be a point of failure. -/

variable {T : Variety k}

def scalar (T : Variety k) (x : k) : T.F := letI := T.scalars; algebraMap k T.F x

structure Chart (T : Variety k) where
  Y : Variety k
  W : Variety k
  a : Modification Y W
  affine : IsAffine W.S
  K : Divisor Y
  S : Prime Y
  data : NegativeFloor a K S 0
  q : ℚ
  slope : Slope K S 0 q
  D : Prime W
  image : a.f S.val = D.val
  ι : T.F ≃+* Y.F
  const : ∀ c : k, ι (scalar T c) = scalar Y c
  w : W.S
  closed : IsClosed ({w} : Set W.S)
  onFloor : w ∈ D.locus

namespace Chart

def A (Z : Chart T) : Set T.F :=
  {f | IsSection (0 : Divisor Z.W) ⊤ 1 (Z.a.pull.symm (Z.ι f))}

def C (Z : Chart T) : Set T.F := Z.ι ⁻¹' Complement Z.a Z.D

def v (Z : Chart T) (f : T.F) : ℝ := ord Z.S (Z.ι f)

def m (Z : Chart T) : Set T.F :=
  {f ∈ Z.A | ∃ t : Z.W.S.presheaf.stalk Z.w, ¬ IsUnit t ∧
    germ Z.W Z.w t = Z.a.pull.symm (Z.ι f)}

def R (Z : Chart T) : Set T.F :=
  {f | ∃ d ∈ Z.A, d ∉ Z.m ∧ d*f ∈ Z.A}

def Failed (Z : Chart T) : Prop := ¬ FlipExists Z.a Z.K Z.S.divisor

/-- Fixed discrepancy of the bare subpair, allowing negative coefficient. -/
def Q (Z : Chart T) (v : T.F → ℝ) (d : ℝ) : Prop :=
  ∃ a s : ℝ, Discrepancy Z.Y (v ∘ Z.ι.symm) a ∧ Value (v ∘ Z.ι.symm) Z.S.divisor s ∧
    d = a - (1-(Z.q : ℝ))*s

def PrimeOrder (Z : Chart T) (v : T.F → ℝ) : Prop := Divisorial Z.Y (v ∘ Z.ι.symm)

def AtPoint (Z : Chart T) (v : T.F → ℝ) : Prop :=
  NonnegativeOn Z.A v ∧ ∀ f ∈ Z.A, f ≠ 0 → (0 < v f ↔ f ∈ Z.m)

end Chart

def FiniteType (T : Variety k) (C : Set T.F) : Prop :=
  ∃ E : Finset T.F, C = (Subring.closure (Set.range (scalar T) ∪ (E : Set T.F)) : Set T.F)

def Invert (C : Set T.F) (s : T.F) : Set T.F := {f | ∃ m : ℕ, s^m*f ∈ C}

def Character (T : Variety k) (C : Set T.F) (χ : T.F → k) : Prop :=
  (∀ t : k, χ (scalar T t) = t) ∧
    ∀ f ∈ C, ∀ g ∈ C, χ (f+g) = χ f + χ g ∧ χ (f*g) = χ f * χ g

def BadCharacter (Z : Chart T) (χ : T.F → k) : Prop :=
  Character T Z.C χ ∧ (∀ f ∈ Z.A, χ f = 0 ↔ f ∈ Z.m) ∧
  ∀ s ∈ Z.C, χ s ≠ 0 → ¬FiniteType T (Invert Z.C s)

/-- Conditions preserved through shrinkings and a tower of graph changes. -/
def Transition (Z Y : Chart T) : Prop :=
  Z.A ⊆ Y.A ∧ Z.m = Z.A ∩ Y.m ∧
  (∃ s ∈ Z.C, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert Z.C s) ∧
  (∀ f ∈ Z.m, f ≠ 0 → 0 < Y.v f) ∧
  (∀ v, Y.PrimeOrder v → Z.PrimeOrder v) ∧
  (∀ v d, Y.Q v d → Z.Q v d)

def idealOrder (I : Set T.F) (v : T.F → ℝ) : ℝ :=
  sInf {t | ∃ f ∈ I, f ≠ 0 ∧ t = v f}

structure Marks (Z : Chart T) where
  count : ℕ
  f : Fin count → T.F
  regular : ∀ i, f i ∈ Z.A ∧ f i ≠ 0
  e : Fin count → ℚ
  effective : ∀ i, 0 ≤ e i

def Marks.val {Z : Chart T} (B : Marks Z) (v : T.F → ℝ) : ℝ :=
  ∑ i, (B.e i : ℝ)*v (B.f i)

def Positive (Z : Chart T) (B : (T.F → ℝ) → ℝ) (I : Set T.F) (t : ℝ) : Prop :=
  ∀ v, Z.PrimeOrder v → ∀ d, Z.Q v d → B v + t * idealOrder I v < d

def Residual (Y : Chart T) (f : T.F) (M : Divisor Y.Y) : Prop :=
  0 ≤ M ∧ Principal (M + Y.v f • Y.S.divisor) (Y.ι f)

def spanOf (T : Variety k) (F : Finset T.F) : Set T.F :=
  {g | ∃ a : T.F → k, g = ∑ f ∈ F, scalar T (a f) * f}

/-- The system in the transition is witnessed by an average of actual
order-minimal linear combinations. Marks use their residual divisors. -/
def MarkedPair {Z : Chart T} (Y : Chart T) (B : Marks Z)
    (I : Finset T.F) (t : ℚ) : Prop :=
  ∃ (M : Fin B.count → Divisor Y.Y) (n : ℕ)
      (g : Fin n → T.F) (G : Fin n → Divisor Y.Y),
    (∀ i, Residual Y (B.f i) (M i)) ∧ 0 < n ∧
    (∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i)) ∧
    Plt Y.K (Y.S.divisor + (∑ i, (B.e i : ℝ) • M i) + ((t:ℝ)/n) • ∑ i, G i)

/-! ### Thresholds and the limiting valuation (§16) -/

def Ratios (Z : Chart T) (B : (T.F → ℝ) → ℝ) : Set ℝ :=
  {s | ∃ (v : T.F → ℝ) (d : ℝ), Z.PrimeOrder v ∧ Z.Q v d ∧
    0 < idealOrder Z.m v ∧ s = (d - B v) / idealOrder Z.m v}

def threshold (Z : Chart T) (B : (T.F → ℝ) → ℝ) : ℝ := sInf (Ratios Z B)

def Descendant (Z Y : Chart T) : Prop :=
  Relation.ReflTransGen (fun X Y : Chart T => Transition X Y ∧ Y.Failed) Z Y

def ceiling (Z : Chart T) (B : (T.F → ℝ) → ℝ) : ℝ :=
  sSup {s | ∃ Y, Descendant Z Y ∧ s = threshold Y B}

/-- Inversion inequality for a system. The two orders on the left are
computed with the same generators before subtracting the floor contribution. -/
def Inverted (Y : Chart T) (B : (T.F → ℝ) → ℝ) (I : Set T.F) (c : ℝ) : Prop :=
  ∀ (v : T.F → ℝ) (d s : ℝ), Y.Q v d → Y.AtPoint v →
    Value (v ∘ Y.ι.symm) Y.S.divisor s →
    ((Y.q:ℝ) - B Y.v - c*idealOrder I Y.v) * s ≤ d - B v - c*idealOrder I v

/-- The residual system is represented on the normalized floor by
restrictions of order-minimal members. We test lc using diluted averages
and all rational decreases of the weights. -/
def FloorTest {Z : Chart T} (Y : Chart T) (B : Marks Z) (I : Finset T.F) (c : ℝ) : Prop :=
  ∀ t : ℚ, 0 < t → t < 1 →
    ∃ (M : Fin B.count → Divisor Y.Y) (n : ℕ) (g : Fin n → T.F) (G : Fin n → Divisor Y.Y)
        (N : PrimeNormalization Y.S) (L Θ : Divisor N.T),
      (∀ i, Residual Y (B.f i) (M i)) ∧ 0 < n ∧
      (∀ i, g i ∈ spanOf T I ∧ Y.v (g i) = idealOrder I Y.v ∧ Residual Y (g i) (G i)) ∧
      IsDifferent N Y.K ((t:ℝ) • ((∑ i, (B.e i : ℝ) • M i) + (c/n) • ∑ i, G i)) L Θ ∧
      KltPair L Θ

def Supports (Y : Chart T) (B : (T.F → ℝ) → ℝ) (I : Set T.F) (c : ℝ) : Prop :=
  ∀ v d, Y.Q v d → Y.AtPoint v → NonnegativeOn Y.C v → B v + c * idealOrder I v ≤ d

def GeneratesIdeal (Z : Chart T) (I : Finset T.F) : Prop :=
  (I : Set T.F) ⊆ Z.m ∧ 0 ∉ I ∧ ∀ g ∈ Z.m,
    ∃ a : T.F → T.F, (∀ f ∈ I, a f ∈ Z.A) ∧ g = ∑ f ∈ I, a f * f

/-- Infinite transcendence degree over the prime field. -/
def LargeConstants (k : Type u) [Field k] : Prop :=
  ∀ S : Finset k, ∃ x : k, ∀ P : Polynomial (Subring.closure (S : Set k)),
    P ≠ 0 → P.eval₂ (Subring.closure (S : Set k)).subtype x ≠ 0

/-! ### Spreading, constant extensions and the prime-floor flip (§17) -/

/-- Pullback of the given contraction and its divisors to a base open.
The two open immersions identify the whole inverse images. -/
def FlipOn (a : Modification X W) (K B : Divisor X) (V : W.S.Opens) : Prop :=
  ∃ (X' W' : Variety k) (i : X'.S ⟶ X.S) (j : W'.S ⟶ W.S) (b : Modification X' W')
    (L G : Divisor X'), IsOpenImmersion i ∧ IsOpenImmersion j ∧
    i ≫ X.toSpec = X'.toSpec ∧ j ≫ W.toSpec = W'.toSpec ∧ i ≫ a.f = b.f ≫ j ∧
    Set.range i = a.f ⁻¹' (V : Set W.S) ∧ Set.range j = (V : Set W.S) ∧
    ProperRestriction i K L ∧ ProperRestriction i B G ∧ FlipExists b L G

def FailsAt (a : Modification X W) (K B : Divisor X) (x : W.S) : Prop :=
  ∀ V : W.S.Opens, x ∈ V → ¬ FlipOn a K B V

/-- Each spread is over an open of the fixed relative target W. Changes
of W by restriction are recorded separately from the extremal steps. -/
structure Spread (W : Variety k) where
  B : Variety k
  j : B.S ⟶ W.S
  openImage : IsOpenImmersion j
  overK : j ≫ W.toSpec = B.toSpec
  stage : Stage B

def Shrink {S : Spread W} (R : Stage S.B) (T : Spread W) : Prop :=
  ∃ (u : T.B.S ⟶ S.B.S) (i : T.stage.X.S ⟶ R.X.S),
    IsOpenImmersion u ∧ u ≫ S.j = T.j ∧ IsOpenImmersion i ∧
    i ≫ R.π = T.stage.π ≫ u ∧ Set.range i = R.π ⁻¹' Set.range u ∧
    ProperRestriction i R.K T.stage.K ∧ ProperRestriction i R.B T.stage.B ∧
    ProperRestriction i R.C T.stage.C

/-- Retain an actual wall with a changing point on the generic scheme
and a negative unit prime. Restrict its result to the next spread. -/
def Retained (f : W.S ⟶ U.S) (S T : Spread W) (r : ℝ) : Prop :=
  ∃ (R : Stage S.B) (w : Wall S.stage R r), w.FloorNegative ∧ Shrink (S := S) R T ∧
    ∃ x : S.stage.X.S, f (S.j (S.stage.π x)) = genericPoint U.S ∧
      ¬IsoAt w.f.f (w.f.f x)

end BCHM.Graphs
end
end
