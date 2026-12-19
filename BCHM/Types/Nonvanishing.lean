module

public import BCHM.Types.Quotient
public import BCHM.Bridge
public import BCHM.Adjunction

/-!
# Nonvanishing via the limiting movable class

Continuation of §22. The descent calculation over the generic field weights
degrees of closed points by residue degree. The fixed-part estimates compare
actual pullbacks of divisors, including at exceptional primes.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.NV

variable {k : Type u} [Field k] {X Y U W V Z : Variety k}
attribute [local instance] Variety.scalars

/-! ## Numerical descent over the generic field -/

def fieldDegree (T : Variety k) (P : Prime T) : ℕ :=
  letI : Algebra k (T.S.residueField P.val) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.toSpec.appTop ≫
      T.S.presheaf.germ ⊤ P.val (Set.mem_univ _) ≫ T.S.residue P.val).hom.toAlgebra
  Module.finrank k (T.S.residueField P.val)

def ZeroOn (D : Divisor X) (C : Curve X) : Prop :=
  ∃ E : Divisor C.T, Restricts C.f D E ∧ E.sum (fun P t => fieldDegree C.T P * t) = 0

def FieldTrivial (D : Divisor X) : Prop :=
  RCartier D ∧ ∀ C : Curve X, ZeroOn D C

def ClosedMovable (D : Divisor X) : Prop :=
  RCartier D ∧ ∀ A : Divisor X, AbsAmple A →
    ∃ (n : ℕ) (z : Fin n → ℝ) (M : Fin n → Divisor X),
      (∀ i, 0 ≤ z i ∧ Cartier (M i) ∧ ∀ P : Prime X,
        ∃ s, IsSection (M i) ⊤ 1 s ∧ GeneratesAt (M i) 1 s P.val) ∧
      FieldTrivial (D + A - ∑ i, z i • M i)

def TrivialOnOpen (f : W.S ⟶ V.S) (D : Divisor W) : Prop :=
  ∃ O : V.S.Opens, O ≠ ⊥ ∧ ∀ C : Curve W, C.Vertical f →
    f (C.f (genericPoint C.T.S)) ∈ O → ZeroOn D C

/-- Numerical projection formula for the normalized pushforward of P times
the r-th power of H. The first equation fixes the degree of H on the fibre. -/
def FibreAverage (f : W.S ⟶ V.S) (r : ℕ) (P H : Divisor W) (B : Divisor V) : Prop :=
  (topologicalKrullDim V.S = 0 ∧ B = 0) ∨
  ∃ (m d : ℕ) (I : IntersectionForm W (m+r+1)) (J : IntersectionForm V (m+1)),
    0 < d ∧ ∀ (A : Fin m → Divisor V) (T : Fin m → Divisor W),
      (∀ i, RCartier (A i) ∧ Restricts f (A i) (T i)) →
      let E := Fin.append T (fun _ : Fin r => H)
      (∀ (D : Divisor V) (L : Divisor W), RCartier D → Restricts f D L →
        I.value (Fin.cons L E) = (d : ℝ) * J.value (Fin.cons D A)) ∧
      I.value (Fin.cons P E) = (d : ℝ) * J.value (Fin.cons B A)

/-! ## Uniform comparison of base ideals -/

/-- Local base ideal in a Cartier frame. -/
def baseGenerators (D : Divisor X) (x : X.S) : Set (X.S.presheaf.stalk x) :=
  {z | ∃ t s : X.F, LocalEquation D x t ∧ IsSection D ⊤ 1 s ∧
    algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t*s}

def IdealComparison (f : W.S ⟶ V.S) (A : Divisor W) (G : Divisor V) (d₀ : ℕ) : Prop :=
  ∀ (L : Divisor V) (D : Divisor W), Cartier L → RestrictsCartier f L D →
    ∀ d ≥ d₀, ∀ x : W.S, ∀ t : V.S.presheaf.stalk (f x),
    LocalEquation G (f x) (algebraMap (V.S.presheaf.stalk (f x)) V.S.functionField t) →
    ∀ z ∈ baseGenerators (D + d • A) x,
      (f.stalkMap x t)^d * z ∈ Ideal.span ((f.stalkMap x) '' baseGenerators (L + d • G) (f x))

structure TraceSystem (π : W.S ⟶ U.S) where
  Y : Variety k
  a : Modification Y W
  normal : IsNormal Y.S
  P : Divisor Y
  T : Divisor W
  free : Semiample (a.f ≫ π) P
  trace : PushesTo a P T

def Approximates (t : ℕ → ℝ) (B : Divisor V) (D : ℕ → Divisor V) : Prop :=
  (∀ i, QCartier (D i)) ∧ ∃ (r : ℕ) (F : Fin r → Divisor V) (c : ℕ → Fin r → ℝ),
    (∀ j, Cartier (F j)) ∧ (∀ i, D i = B + ∑ j, c i j • F j) ∧
    ∀ j, Tendsto (fun i => c i j / t i) atTop (𝓝 0)

/-- The free and fixed parts of a complete multiple on a model resolving
its base ideal. The order at every prime is the minimum over all sections. -/
structure Parts (D : Divisor V) where
  Y : Variety k
  normal : IsNormal Y.S
  a : Modification Y V
  Q : Divisor Y
  F : Divisor Y
  m : ℕ
  pos : 0 < m
  cartier : Cartier (m • D)
  freeCartier : Cartier (m • Q)
  total : PullsTo a D (Q+F)
  effective : 0 ≤ F
  gen : ∀ y : Y.S, ∃ s : V.F, IsSection D ⊤ m s ∧ GeneratesAt Q m (a.pull s) y
  allSections : ∀ s : V.F, IsSection D ⊤ m s → IsSection Q ⊤ m (a.pull s)

def Compares {ζ : V.S ⟶ U.S} (f : W.S ⟶ V.S) (A E : Divisor W) (B G : Divisor V)
    (T : TraceSystem (f ≫ ζ)) (t : ℝ) (D : Parts (B + t • G)) : Prop :=
  ∃ L M : Divisor W, ProperRestriction f B L ∧ ProperRestriction f G M ∧
    let R := L + t • A - T.T - E
    Ample (f ≫ ζ) R ∧
    ∀ (Y : Variety k) (a : Modification Y T.Y) (g : Y.S ⟶ D.Y.S),
      IsNormal Y.S → g ≫ D.a.f = a.f ≫ T.a.f ≫ f →
      ∀ (P Q F A' R' N : Divisor Y),
        PullsTo a T.P P → ProperRestriction g D.Q Q → ProperRestriction g D.F F →
        ProperRestriction (a.f ≫ T.a.f) A A' → ProperRestriction (a.f ≫ T.a.f) R R' →
        ProperRestriction (a.f ≫ T.a.f) (E + T.T + t • M) N →
        F ≤ N - P ∧ P + R' ≤ Q + t • A'

/-! ## Limit of the movable traces -/

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

def PositiveTrace (G : Polarized π) (a : Modification W X) (T : Divisor W) : Prop :=
  ∃ (Y : Variety k) (b : Modification Y W) (c : Modification Y G.W)
    (L : Divisor Y), IsNormal Y.S ∧ b.f ≫ a.f = c.f ≫ G.a.f ∧
    ProperRestriction (c.f ≫ G.b) G.L L ∧ PushesTo b L T

def MovingTrace {P : LimitProblem π ζ} (S : MovingSequence P) (i : ℕ)
    (a : Modification W X) (T : Divisor W) : Prop :=
  ∃ (Y : Variety k) (b : Modification Y W) (c : Modification Y (S.T i).φ.W)
    (L : Divisor Y), IsNormal Y.S ∧ b.f ≫ a.f = c.f ≫ (S.T i).φ.a.f ∧
    ProperRestriction (c.f ≫ (S.T i).φ.b.f)
      ((S.T i).D + S.t i • (S.T i).H) L ∧ PushesTo b L T

structure LimitingPart {P : LimitProblem π ζ} (S : MovingSequence P) (a : Modification W X) where
  D : Divisor W
  H : Divisor W
  d : PullsTo a P.D D
  h : PullsTo a P.H H
  N : ℕ → Divisor W
  traced : ∀ i, MovingTrace S i a (D + S.t i • H - N i)
  eff : ∀ i, 0 ≤ N i
  mono : Monotone N
  finite : ∃ F : Finset (Prime W), ∀ i, (N i).support ⊆ F
  limit : Divisor W
  positive : 0 ≤ limit
  convergence : ∀ E : Prime W, π (a.f E.val) = genericPoint U.S →
    Tendsto (fun i => N i E) atTop (𝓝 (limit E))

/-! ## Separation of very general fibres -/

def DisjointFibres (Q : MapGraph π) : Prop :=
  ∃ Z : ℕ → Set Q.Y.S, (∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ) ∧
    ∀ v w : Q.Y.S, v ≠ w → IsClosed ({v} : Set Q.Y.S) → IsClosed ({w} : Set Q.Y.S) →
      (∀ i, v ∉ Z i ∧ w ∉ Z i) →
      Disjoint (Q.a.f '' (Q.b ⁻¹' {v})) (Q.a.f '' (Q.b ⁻¹' {w}))

def ProperOverOpen (Q : MapGraph π) : Prop :=
  ∃ O : Q.Y.S.Opens, O ≠ ⊥ ∧ ∃ V : X.S.Opens,
    Q.b ⁻¹ᵁ O = Q.a.f ⁻¹ᵁ V ∧ IsIso (Q.a.f ∣_ V)

def Transports (Q : MapGraph π) (φ : BirationalContraction π) (R : MapGraph φ.ρ) : Prop :=
  ∃ (Y : Variety k) (a : Modification Y Q.W) (b : Modification Y φ.W)
    (c : Modification Y R.W) (u : R.Y.S ≅ Q.Y.S),
    a.f ≫ Q.a.f = b.f ≫ φ.a.f ∧ b.f ≫ φ.b.f = c.f ≫ R.a.f ∧
    c.f ≫ R.b ≫ u.hom = a.f ≫ Q.b ∧ u.hom ≫ Q.ρ = R.ρ

end BCHM.NV
end
end
