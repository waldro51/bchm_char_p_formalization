module

public import BCHM.Intersection
public import BCHM.Resolution
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Nonvanishing for a big klt boundary

Section 22. For sequences over an uncountable algebraically closed field the
very general fibre convention uses closed points outside a countable union
of proper closed subsets, after fixing the sequence of graphs. A fibre is
reduced before normalization. No separability assumption is imposed.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u
namespace BCHM.NV

variable {k : Type u} [Field k] {X Y U W V Z : Variety k}
attribute [local instance] Variety.scalars

def EffectiveOver (π : X.S ⟶ U.S) (D : Divisor X) : Prop :=
  ∃ G : Divisor X, 0 ≤ G ∧ RelLinEq π D G

def Regular (X : Variety k) : Prop :=
  ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)

def VeryAmple (D : Divisor X) : Prop :=
  Cartier D ∧ ∃ (n : ℕ) (s : Fin n → X.F),
    (∀ i, s i ≠ 0 ∧ IsSection D ⊤ 1 (s i)) ∧
    (∀ x : X.S, ∃ i, GeneratesAt D 1 (s i) x) ∧
    ∀ i, ∃ (O : X.S.Opens) (_ : Nonempty O), IsAffineOpen O ∧
      (∀ x : X.S, x ∈ O ↔ GeneratesAt D 1 (s i) x) ∧
      Set.range (fun y : Γ(X.S, O) => X.S.germToFunctionField O y) =
        ↑(Algebra.adjoin k (Set.range fun j => s j / s i))

/-- On a normal projective variety over any field, use Cartier section
growth on the lattice and continuity on every finite span. -/
def IsVolume (X : Variety k) (n : ℕ) (v : Divisor X → ℝ) : Prop :=
  (∀ D : Divisor X, Cartier D →
    Tendsto (fun m : ℕ => (n.factorial : ℝ) * hZero (m • D) / (m : ℝ)^n)
      atTop (𝓝 (v D))) ∧
  (∀ D : Divisor X, RCartier D → ∀ t : ℝ, 0 ≤ t → v (t • D) = t^n * v D) ∧
  ∀ m : ℕ, ∀ A : Fin m → Divisor X, (∀ i, Cartier (A i)) →
    Continuous fun z : Fin m → ℝ => v (∑ i, z i • A i)

/-! ## Positive parts and covering curves -/

def VeryGeneral (X : Variety k) (P : X.S → Prop) : Prop :=
  ∃ Z : ℕ → Set X.S, (∀ i, IsClosed (Z i) ∧ Z i ≠ Set.univ) ∧
    ∀ x : X.S, IsClosed ({x} : Set X.S) → (∀ i, x ∉ Z i) → P x

structure MapGraph (π : X.S ⟶ U.S) where
  W : Variety k
  normal : IsNormal W.S
  a : Modification W X
  Y : Variety k
  normalY : IsNormal Y.S
  ρ : Y.S ⟶ U.S
  projective : ProjectiveOver ρ
  b : W.S ⟶ Y.S
  compatible : b ≫ ρ = a.f ≫ π

variable {π : X.S ⟶ U.S}

structure Polarized (π : X.S ⟶ U.S) extends MapGraph π where
  L : Divisor Y
  ample : Ample ρ L

def Meets (C : Curve X) (x : X.S) : Prop := x ∈ Set.range C.f

def Lifts (G : MapGraph π) (C : Curve X) (h : C.T.S ⟶ G.W.S) : Prop :=
  h ≫ G.a.f = C.f ∧ ∃ O : X.S.Opens, C.f (genericPoint C.T.S) ∈ O ∧ IsIso (G.a.f ∣_ O)

def GraphDegree (G : Polarized π) (C : Curve X) (d : ℝ) : Prop :=
  ∃ h : C.T.S ⟶ G.W.S, Lifts G.toMapGraph C h ∧
    ∃ D : Divisor C.T, Restricts (h ≫ G.b) G.L D ∧ D.sum (fun _ t => t) = d

def NullCurve (G : ℕ → Polarized π) (C : Curve X) : Prop :=
  C.Vertical π ∧ ∃ d : ℕ → ℝ, (∀ i, GraphDegree (G i) C (d i)) ∧ Tendsto d atTop (𝓝 0)

def Contracted (G : MapGraph π) (C : Curve X) : Prop :=
  ∃ h : C.T.S ⟶ G.W.S, Lifts G C h ∧ ∀ x y : C.T.S, G.b (h x) = G.b (h y)

def NullFamily (G : ℕ → Polarized π) : Prop :=
  ∃ (B T : Variety k) (g : T.S ⟶ B.S) (h : T.S ⟶ X.S) (β : B.S ⟶ U.S),
    ProjectiveOver g ∧ Flat g ∧ h ≫ X.toSpec = T.toSpec ∧
    h ≫ π = g ≫ β ∧ DenseRange h ∧
    VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
      Set.range j = g ⁻¹' {b} ∧ j ≫ h = C.f ∧ NullCurve G C)

structure LimitProblem (π : X.S ⟶ U.S) (ζ : Z.S ⟶ U.S) where
  f : X.S ⟶ Z.S
  contraction : Contraction f
  comp : f ≫ ζ = π
  base : ProjectiveOver ζ
  normal : IsNormal X.S
  qfact : QFactorial X
  K : Divisor X
  B : Divisor X
  klt : KltPair K B
  big : Big π B
  M : Divisor Z
  pseudo : PseudoEffective ζ M
  D : Divisor X
  pull : Restricts f M D
  adjoint : RelLinEq π (K+B) D
  A : Divisor Z
  ample : VeryAmple A
  eff : 0 ≤ A
  H : Divisor X
  pullH : Restricts f A H
  effH : 0 ≤ H
  margin : ∃ η : ℝ, 0 < η ∧ (3*η) • H ≤ B ∧ Big π (B - (3*η) • H)

variable {ζ : Z.S ⟶ U.S}

structure PositivePart (P : LimitProblem π ζ) (t : ℝ) where
  pos : 0 < t
  klt : KltPair P.K (P.B + t • P.H)
  φ : BirationalContraction π
  model : LogTerminalModel φ P.K (P.B + t • P.H)
  D : Divisor φ.Y
  H : Divisor φ.Y
  td : TransformsTo φ P.D D
  th : TransformsTo φ P.H H
  neg : Negative φ (P.D + t • P.H) (D + t • H)
  free : Semiample φ.ρ (D + t • H)
  C : Variety k
  g : φ.Y.S ⟶ C.S
  stein : Contraction g
  b : C.S ⟶ U.S
  projective : ProjectiveOver b
  comp : g ≫ b = φ.ρ
  L : Divisor C
  ample : Ample b L
  pull : Restricts g L (D + t • H)

/-- The map between ample bases induced by the map of total spaces. -/
def Induced {P : LimitProblem π ζ} {t : ℝ} (T : PositivePart P t) (G : Polarized ζ) : Prop :=
  ∃ (u : G.Y.S ≅ T.C.S) (b : Modification G.W G.Y)
    (R : Variety k) (c : Modification R T.φ.W) (h : R.S ⟶ G.W.S),
    b.f = G.b ∧ u.hom ≫ T.b = G.ρ ∧ Restricts u.hom T.L G.L ∧
    h ≫ G.a.f = c.f ≫ T.φ.a.f ≫ P.f ∧ h ≫ G.b ≫ u.hom = c.f ≫ T.φ.b.f ≫ T.g

structure MovingSequence (P : LimitProblem π ζ) where
  t : ℕ → ℝ
  rational : ∀ i, ∃ q : ℚ, t i = q
  decreasing : StrictAnti t
  tends : Tendsto t atTop (𝓝 0)
  T : ∀ i, PositivePart P (t i)
  G : ℕ → Polarized ζ
  map : ∀ i, Induced (T i) (G i)

def MovingSequence.total {P : LimitProblem π ζ} (S : MovingSequence P) (i : ℕ) :
    Polarized π where
  W := (S.T i).φ.W
  normal := (S.T i).φ.normalW
  a := (S.T i).φ.a
  Y := (S.T i).C
  normalY := (S.T i).stein.2.1
  ρ := (S.T i).b
  projective := (S.T i).projective
  b := (S.T i).φ.b.f ≫ (S.T i).g
  compatible := (Category.assoc _ _ _).trans
    ((congrArg (fun f => (S.T i).φ.b.f ≫ f) (S.T i).comp).trans (S.T i).φ.overBase.symm)
  L := (S.T i).L
  ample := (S.T i).ample

def pointOrder (C : Curve X) (x : X.S) (m : ℕ) : Prop :=
  ∃ w : Prime C.T →₀ ℕ, m = w.sum (fun _ i => i) ∧
    ∀ E : Prime C.T, (C.f E.val ≠ x → w E = 0) ∧
      (C.f E.val = x → IsGreatest {i : ℕ |
        ∀ t ∈ IsLocalRing.maximalIdeal (X.S.presheaf.stalk (C.f E.val)),
        C.f.stalkMap E.val t ∈ IsLocalRing.maximalIdeal (C.T.S.presheaf.stalk E.val) ^ i} (w E))

/-! ## Null quotient -/

structure NormalizedFibre (f : W.S ⟶ V.S) (v : V.S) where
  R : Variety k
  i : R.S ⟶ W.S
  closed : IsClosedImmersion i
  image : Set.range i = f ⁻¹' {v}
  overK : i ≫ W.toSpec = R.toSpec
  F : Variety k
  normal : IsNormal F.S
  proper : IsHProjective F.toSpec
  a : Modification F R
  finite : AlgebraicGeometry.IsFinite a.f

def MixedDegree (G : Polarized π) (q : Y.S ⟶ X.S) (H : Divisor Y) (d : ℝ) : Prop :=
  ∃ (T : Variety k) (a : Modification T Y) (h : T.S ⟶ G.W.S)
    (L A : Divisor T) (n : ℕ) (I : IntersectionForm T (n+1)),
    IsNormal T.S ∧ h ≫ G.a.f = a.f ≫ q ∧
    (∃ O : X.S.Opens, q (genericPoint Y.S) ∈ O ∧ IsIso (G.a.f ∣_ O)) ∧
    Restricts (h ≫ G.b) G.L L ∧ PullsTo a H A ∧
    I.value (Fin.cons L (fun _ => A)) = d

def NullOnFibre (G : ℕ → Polarized π) (a : Modification W X) (f : W.S ⟶ V.S) : Prop :=
  VeryGeneral V fun v => ∃ F : NormalizedFibre f v,
    ∀ H : Divisor F.F, AbsAmple H → ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ i, MixedDegree (G i) (F.a.f ≫ F.i ≫ a.f) H (d i)

def Resolves (Q : MapGraph π) (a : Modification W X) (f : W.S ⟶ Q.Y.S) : Prop :=
  ∃ (R : Variety k) (b : Modification R W) (c : Modification R Q.W),
    b.f ≫ a.f = c.f ≫ Q.a.f ∧ b.f ≫ f = c.f ≫ Q.b

def NullQuotient (G : ℕ → Polarized π) (Q : MapGraph π) : Prop :=
  Contraction Q.b ∧ topologicalKrullDim Q.Y.S < topologicalKrullDim X.S ∧
    (∀ (W : Variety k) (a : Modification W X) (f : W.S ⟶ Q.Y.S),
      IsNormal W.S → Resolves Q a f → NullOnFibre G a f) ∧
    VeryGeneral X (fun x => ∀ C : Curve X, Meets C x → NullCurve G C → Contracted Q C)

end BCHM.NV
end
end
