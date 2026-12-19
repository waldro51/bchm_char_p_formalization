module

public import BCHM.Definitions
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Algebra.BigOperators.Finprod

/-! Shared definitions for the intermediate statements. The two inequalities
in `InRange` express the maximum bound in the frozen statement. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

def InRange (p : ℕ) (X : Variety k) : Prop :=
  5 < p ∧ topologicalKrullDim X.S < p

def IntegralDiv (D : Divisor X) : Prop := ∀ P, ∃ m : ℤ, D P = (m : ℝ)
def RationalDiv (D : Divisor X) : Prop := ∀ P, ∃ m : ℚ, D P = (m : ℝ)
def Prime.divisor (P : Prime X) : Divisor X := Finsupp.single P 1
def Prime.locus (P : Prime X) : Set X.S := closure {P.val}
def support (D : Divisor X) : Set X.S := ⋃ P ∈ D.support, P.locus
def FloorLocus (D : Divisor X) : Set X.S := ⋃ P : Prime X, ⋃ (_ : D P = 1), P.locus

def Principal (D : Divisor X) (f : X.F) : Prop :=
  f ≠ 0 ∧ ∀ P, D P = (ord P f : ℝ)

def EquationOn (D : Divisor X) (V : X.S.Opens) (f : X.F) : Prop :=
  f ≠ 0 ∧ ∀ P : Prime X, P.val ∈ V → D P = (ord P f : ℝ)

def LocalEquation (D : Divisor X) (x : X.S) (f : X.F) : Prop :=
  ∃ V : X.S.Opens, x ∈ V ∧ EquationOn D V f

def PullsTo (a : Modification W X) (D : Divisor X) (G : Divisor W) : Prop :=
  ∀ E : Prime W, PullbackCoeff a D E (G E)

def LogDiscrepancy (a : Modification W X) (K B : Divisor X) (E : Prime W) (d : ℝ) : Prop :=
  ∃ L : Divisor W, IsCanonical L ∧ PushesTo a L K ∧
    PullbackCoeff a (K + B) E (1 + L E - d)

def SubPair (K B : Divisor X) : Prop :=
  IsNormal X.S ∧ IsCanonical K ∧ RCartier (K + B)

def KltPair (K B : Divisor X) : Prop := SubPair K B ∧ 0 ≤ B ∧ Klt K B

def SubLC (K B : Divisor X) : Prop :=
  SubPair K B ∧ ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
    ∃ d : ℝ, LogDiscrepancy a K B E d ∧ 0 ≤ d

def LC (K B : Divisor X) : Prop := 0 ≤ B ∧ SubLC K B

def Plt (K B : Divisor X) : Prop :=
  LC K B ∧ ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
    Order.coheight (a.f E.val) ≠ 1 → ∀ d : ℝ, LogDiscrepancy a K B E d → 0 < d

/-- A Zariski strict normal crossing chart at a point, with each prime through
that point cut out by a different member of one regular system of parameters. -/
def SNCAt (B : Divisor X) (x : X.S) : Prop :=
  let R := X.S.presheaf.stalk x
  IsRegularLocalRing R ∧
  ∃ (n : ℕ) (t : Fin n → R), ringKrullDim R = n ∧
    Ideal.span (Set.range t) = IsLocalRing.maximalIdeal R ∧
    ∃ j : {P : Prime X // B P ≠ 0 ∧ x ∈ P.locus} → Fin n, Function.Injective j ∧
      ∀ P, LocalEquation P.val.divisor x (algebraMap R X.S.functionField (t (j P)))

def Dlt (K B : Divisor X) : Prop :=
  LC K B ∧ ∃ V : X.S.Opens, (∀ x ∈ V, SNCAt B x) ∧
    ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
      LogDiscrepancy a K B E 0 → a.f E.val ∈ V

def Stratum (B : Divisor X) (Z : Set X.S) : Prop :=
  ∃ J : Finset (Prime X), J.Nonempty ∧ (∀ P ∈ J, B P = 1) ∧
    IsIrreducible Z ∧ (∀ P ∈ J, Z ⊆ P.locus) ∧
    ∀ T : Set X.S, IsIrreducible T → (∀ P ∈ J, T ⊆ P.locus) → Z ⊆ T → T ⊆ Z

/-- Restriction of a rational function regular at the generic image. -/
def RestrictsFunction (f : Y.S ⟶ X.S) (t : X.F) (s : Y.F) : Prop :=
  let η := genericPoint Y.S
  ∃ a : X.S.presheaf.stalk (f η),
    algebraMap (X.S.presheaf.stalk (f η)) X.S.functionField a = t ∧ f.stalkMap η a = s

/-- Pull back the line bundle associated to D, using a rational trivialization
at the generic image. This works even when f lands in the support of D. -/
def RestrictsCartier (f : Y.S ⟶ X.S) (D : Divisor X) (G : Divisor Y) : Prop :=
  Cartier D ∧ Cartier G ∧
  ∃ (t : X.F) (s : Y.F), LocalEquation D (f (genericPoint Y.S)) t ∧ s ≠ 0 ∧
    ∀ P : Prime Y, ∃ (a : X.F) (b : Y.F), LocalEquation D (f P.val) a ∧
      RestrictsFunction f (a / t) b ∧ b ≠ 0 ∧ G P = (ord P (s * b) : ℝ)

def Restricts (f : Y.S ⟶ X.S) (D : Divisor X) (G : Divisor Y) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X) (B : Fin r → Divisor Y),
    (∀ i, RestrictsCartier f (A i) (B i)) ∧
    D = ∑ i, c i • A i ∧ G = ∑ i, c i • B i

/-- The transition functions between local equations are pulled back from U.
Use units on overlaps so the base need not be normal. -/
def BaseTwist (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  Cartier D ∧ ∃ (I : Type u) (V : I → U.S.Opens) (t : I → X.F),
    iSup V = ⊤ ∧ (∀ i, EquationOn D (π ⁻¹ᵁ V i) (t i)) ∧
    ∃ g : ∀ i j, Γ(U.S, V i ⊓ V j)ˣ,
      (∀ i j, ∀ x : U.S, ∀ h : x ∈ V i ⊓ V j,
        ∀ l, ∀ hl : x ∈ V l,
          U.S.presheaf.germ _ x h (g i j).val *
          U.S.presheaf.germ (V j ⊓ V l) x ⟨h.2,hl⟩ (g j l).val =
          U.S.presheaf.germ (V i ⊓ V l) x ⟨h.1,hl⟩ (g i l).val) ∧
      ∀ i j, ∀ [Nonempty (π ⁻¹ᵁ (V i ⊓ V j))],
        X.S.germToFunctionField _ (π.app _ (g i j).val) = t i / t j

def LinEq (D G : Divisor X) : Prop := ∃ t, Principal (D - G) t

def RLinEq (D G : Divisor X) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X),
    (∀ i, ∃ t, Principal (A i) t) ∧ D - G = ∑ i, c i • A i

def RelLinEq (π : X.S ⟶ U.S) (D G : Divisor X) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X),
    (∀ i, BaseTwist π (A i)) ∧ D - G = ∑ i, c i • A i

def Generated (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  Cartier D ∧ ∀ V : U.S.affineOpens, ∀ x : X.S, π x ∈ V.1 →
    ∃ t : X.F, IsSection D (π ⁻¹ᵁ V.1) 1 t ∧ GeneratesAt D 1 t x

def SemiampleQ (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Generated π (m • D)

def Semiample (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ (r : ℕ) (c : Fin r → ℝ) (A : Fin r → Divisor X),
    (∀ i, 0 < c i ∧ SemiampleQ π (A i)) ∧ RelLinEq π D (∑ i, c i • A i)

def Contraction (π : X.S ⟶ U.S) : Prop :=
  ProjectiveOver π ∧ IsNormal U.S ∧ Function.Surjective π ∧ ∀ V : U.S.Opens, IsIso (π.app V)

structure Curve (X : Variety k) where
  T : Variety k
  normal : IsNormal T.S
  dim : topologicalKrullDim T.S = 1
  proper : IsHProjective T.toSpec
  f : T.S ⟶ X.S
  overK : f ≫ X.toSpec = T.toSpec
  nonconstant : ∃ x y : T.S, f x ≠ f y

def Curve.Vertical (C : Curve X) (π : X.S ⟶ U.S) : Prop :=
  ∀ x y : C.T.S, π (C.f x) = π (C.f y)

def Curve.Rational (C : Curve X) : Prop :=
  letI := C.T.scalars
  ∃ t : C.T.F, ∀ z : C.T.F, ∃ a b : Polynomial k,
    Polynomial.aeval t b ≠ 0 ∧ z = Polynomial.aeval t a / Polynomial.aeval t b

/-- Degree on a parametrized normal curve over the algebraically closed field. -/
def degree (C : Curve X) (D : Divisor X) : ℝ :=
  sInf {d | ∃ G : Divisor C.T, Restricts C.f D G ∧ d = G.sum (fun _ x => x)}

def NumEq (π : X.S ⟶ U.S) (D G : Divisor X) : Prop :=
  RCartier (D - G) ∧ ∀ C : Curve X, C.Vertical π → degree C (D - G) = 0

def RankOne (π : X.S ⟶ U.S) : Prop :=
  ∃ H : Divisor X, RCartier H ∧ ¬NumEq π H 0 ∧
    ∀ D : Divisor X, RCartier D → ∃ t : ℝ, NumEq π D (t • H)

def Small (a : Modification W X) : Prop :=
  ∀ E : Prime W, Order.coheight (a.f E.val) = 1

def FlipExists (a : Modification W X) (K B : Divisor W) : Prop :=
  ∃ (φ : BirationalContraction a.f) (b : Modification φ.Y X) (D : Divisor φ.Y),
    b.f = φ.ρ ∧ Small b ∧ Contraction b.f ∧ QFactorial φ.Y ∧
    TransformsTo φ (K + B) D ∧ Ample b.f D

end BCHM
end
end
