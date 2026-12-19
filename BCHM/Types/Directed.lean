module

public import BCHM.Types.Steps

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter
open scoped Topology

def SameMarking {π : X.S ⟶ U.S} (φ ψ : BirationalContraction π) : Prop :=
  ∃ (i : φ.Y.S ≅ ψ.Y.S), i.hom ≫ ψ.ρ = φ.ρ ∧
    ∃ (T : Variety k) (a : Modification T φ.W) (b : Modification T ψ.W),
      a.f ≫ φ.a.f = b.f ≫ ψ.a.f ∧ a.f ≫ φ.b.f ≫ i.hom = b.f ≫ ψ.b.f

def SmallFactorial {π : X.S ⟶ U.S} (φ : BirationalContraction π) : Prop :=
  SmallMap φ ∧ QFactorial φ.Y

def NefOn {π : X.S ⟶ U.S} (φ : BirationalContraction π) (D : Divisor X) : Prop :=
  ∃ G, TransformsTo φ D G ∧ Nef φ.ρ G

def Fraction (B : Divisor X) := B.filter (fun P => B P ≠ 1)

structure Stage (U : Variety k) where
  X : Variety k
  π : X.S ⟶ U.S
  proj : ProjectiveOver π
  fac : QFactorial X
  K : Divisor X
  B : Divisor X
  C : Divisor X
  pair : Dlt K B

abbrev Stage.D (s : Stage U) := s.K+s.B

def SameTransform (a : Modification W X) (b : Modification W Y)
    (D : Divisor X) (G : Divisor Y) : Prop :=
  ∀ (E : Prime W) (P : Prime X) (Q : Prime Y),
    a.f E.val = P.val → b.f E.val = Q.val → G Q = D P

/-- A divisorial step or flip. The two markings are compared on a common
normal model, and a single divisor on the wall pulls back to both sides. -/
structure Wall (s t : Stage U) (v : ℝ) where
  Z : Variety k
  q : Z.S ⟶ U.S
  proj : ProjectiveOver q
  f : Modification s.X Z
  g : Modification t.X Z
  left : f.f ≫ q = s.π
  right : g.f ≫ q = t.π
  cf : Contraction f.f
  cg : Contraction g.f
  rank : RankOne f.f
  small : Small g
  step : (Small f ∧ RankOne g.f) ∨ (¬ Small f ∧ IsIso g.f)
  neg : Ample f.f (-s.D)
  pos : Ample g.f t.D
  W : Variety k
  normal : IsNormal W.S
  a : Modification W s.X
  b : Modification W t.X
  comm : a.f ≫ f.f = b.f ≫ g.f
  canonical : ∃ K, IsCanonical K ∧ PushesTo a K s.K ∧ PushesTo b K t.K
  boundary : SameTransform a b s.B t.B
  scaling : SameTransform a b s.C t.C
  nef : Nef s.π (s.D+v • s.C)
  descent : ∃ H, Restricts f.f H (s.D+v • s.C) ∧ Restricts g.f H (t.D+v • t.C)

def Wall.Avoids {s t : Stage U} {v : ℝ} (w : Wall s t v) : Prop :=
  (∀ x ∈ FloorLocus s.B, IsoAt w.f.f (w.f.f x)) ∧
  (∀ y ∈ FloorLocus t.B, IsoAt w.g.f (w.g.f y))

def Wall.FloorNegative {s t : Stage U} {v : ℝ} (w : Wall s t v) : Prop :=
  ∃ P : Prime s.X, s.B P = 1 ∧ Ample w.f.f (-P.divisor)

structure Run (U : Variety k) where
  s : ℕ → Stage U
  u : ℕ → ℝ
  pos : ∀ i, 0 < u i
  mono : Antitone u
  w : ∀ i, Wall (s i) (s (i+1)) (u i)

def Run.Controlled (r : Run U) : Prop :=
  0 ≤ (r.s 0).C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • (r.s 0).C ≤ Fraction (r.s 0).B

def AmpleFraction (π : X.S ⟶ U.S) (B : Divisor X) : Prop :=
  ∃ A, 0 ≤ A ∧ Ample π A ∧ A ≤ Fraction B

def Restart (s : Stage U) (v : ℝ) : Prop :=
  ∃ (W T : Variety k) (q : W.S ⟶ U.S) (a : Modification T W) (b : Modification T s.X)
    (L G A : Divisor W) (A' : Divisor s.X),
    IsNormal T.S ∧ ProjectiveOver q ∧ QFactorial W ∧ Dlt L G ∧ a.f ≫ q = b.f ≫ s.π ∧
    (∀ E, Exceptional a E → Exceptional b E) ∧ SameTransform a b L s.K ∧
    SameTransform a b G (s.B+v • s.C) ∧
    (∃ M N, PullsTo a (L+G) M ∧ PullsTo b (s.D+v • s.C) N ∧ N ≤ M) ∧
    0 ≤ A ∧ QCartier A ∧ Ample q A ∧ A ≤ Fraction G ∧
    SameTransform a b A A' ∧ A' ≤ Fraction s.B

end BCHM
end
end
