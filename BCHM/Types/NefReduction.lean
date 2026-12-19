module

public import BCHM.Intersection
public import BCHM.Types.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Nef reduction and numerical torsion

The audited route to CTX 2.9 uses the null quotient in §22. Its graph here
is the reduced graph in the product. We use normalization for intersection
calculations, keeping the actual graph when testing quasi-finiteness.
The torsion statement combines the two uses of Kleiman and CDL in §20.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective Filter
open scoped Topology Classical
universe u

namespace BCHM.NR

open BCHM.NV

variable {k : Type u} [Field k] {X Y W U Z : Variety k}
variable [alg : IsAlgClosed k] [unc : Uncountable k]
attribute [local instance] Variety.scalars

/-! ### Very general points, families and the identity sequence -/

def DominatedByNull (L : Divisor X) : Prop :=
  ∀ D : ℕ → Set X.S, (∀ i, IsClosed (D i) ∧ D i ≠ Set.univ) →
    ∃ (x : X.S) (C : Curve X), IsClosed ({x} : Set X.S) ∧
      (∀ i, x ∉ D i) ∧ Meets C x ∧ degree C L = 0

def IdSequence {π : X.S ⟶ U.S} (G : ℕ → Polarized π) (L H : Divisor X) : Prop :=
  ∀ i, ∃ e : (G i).Y.S ≅ X.S, (G i).b ≫ e.hom = (G i).a.f ∧
    e.hom ≫ π = (G i).ρ ∧
    Restricts e.hom (L + ((1:ℝ)/((i:ℝ)+1)) • H) (G i).L ∧ IsIso (G i).a.f

/-! ### The reduced graph and its two projections -/

/-- The projections exhibit Γ as a closed integral subscheme of the
product, birational over X. No normality of Γ is required. -/
structure Graph (X : Variety k) where
  Γ : Variety k
  Y : Variety k
  normal : IsNormal Y.S
  projective : IsHProjective Y.toSpec
  p : Modification Γ X
  q : Γ.S ⟶ Y.S
  proj : ProjectiveOver q
  surj : Function.Surjective q
  graph : ∃ h : p.f ≫ X.toSpec = q ≫ Y.toSpec,
    IsClosedImmersion (pullback.lift p.f q h)

namespace Graph

def fibre (G : Graph X) (y : G.Y.S) : Set X.S := G.p.f '' (G.q ⁻¹' {y})

def Good (G : Graph X) (L : Divisor X) (V : G.Y.S.Opens) : Prop :=
  (V : Set G.Y.S).Nonempty ∧ Flat (G.q ∣_ V) ∧
    ∀ y ∈ V, IsClosed ({y} : Set G.Y.S) →
      IsIrreducible (G.q ⁻¹' {y}) ∧
      ∀ C : Curve X, Set.range C.f ⊆ G.fibre y → degree C L = 0

def Detects (G : Graph X) (L : Divisor X) (x : X.S) : Prop :=
  IsoAt G.p.f x ∧ ∀ C : Curve X, Meets C x → degree C L = 0 →
    ∃ y : G.Y.S, Set.range C.f ⊆ G.fibre y

def ProperOpen (G : Graph X) (O : X.S.Opens) (V : G.Y.S.Opens) : Prop :=
  (V : Set G.Y.S).Nonempty ∧ IsIso (G.p.f ∣_ O) ∧
    G.p.f ⁻¹ᵁ O = G.q ⁻¹ᵁ V

def Reduction (G : Graph X) (L : Divisor X) : Prop :=
  ∃ (O : X.S.Opens) (V : G.Y.S.Opens), G.ProperOpen O V ∧
    G.Good L V ∧ VeryGeneral X (fun x => x ∈ O ∧
      ∀ C : Curve X, Meets C x → (degree C L = 0 ↔ ∃ y ∈ V, Set.range C.f ⊆ G.fibre y))

end Graph

/-! ### The generic chains used to construct the quotient in §22

A generic point over the ground field is given by an embedding of
function fields into an algebraically closed extension Ω. Two lifts to the
incidence family form a generic pair over a common parameter when their
images are linearly disjoint over the common parameter field. -/

variable {π : X.S ⟶ U.S} {Ω : Type u} [Field Ω] [Algebra k Ω]

def FieldMap (f : Y.S ⟶ X.S) (e : X.F →ₐ[k] Y.F) : Prop :=
  Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)

structure Incidence (G : ℕ → Polarized π) where
  B : Variety k
  T : Variety k
  g : T.S ⟶ B.S
  projective : ProjectiveOver g
  flat : Flat g
  eval : T.S ⟶ X.S
  overK : eval ≫ X.toSpec = T.toSpec
  β : B.S ⟶ U.S
  overBase : eval ≫ π = g ≫ β
  param : B.F →ₐ[k] T.F
  pt : X.F →ₐ[k] T.F
  gField : FieldMap g param
  evalField : FieldMap eval pt
  generic : VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
    Set.range j = g ⁻¹' {b} ∧ j ≫ eval = C.f ∧ NullCurve G C)
  geom : ∀ t : T.F, IsAlgebraic param.fieldRange t → t ∈ param.fieldRange

def Edge (G : ℕ → Polarized π) (x y : X.F →ₐ[k] Ω) : Prop :=
  ∃ (F : Incidence G) (a b : F.T.F →ₐ[k] Ω),
    a.comp F.pt = x ∧ b.comp F.pt = y ∧ a.comp F.param = b.comp F.param ∧
    ∀ (n : ℕ) (t : Fin n → F.T.F),
      (∀ c : Fin n → F.B.F, ∑ i, F.param (c i) * t i = 0 → ∀ i, c i = 0) →
      ∀ c : Fin n → F.T.F, ∑ i, a (c i) * b (t i) = 0 → ∀ i, c i = 0

def Chain (G : ℕ → Polarized π) (x y : X.F →ₐ[k] Ω) : Prop :=
  Relation.EqvGen (Edge G) x y

def ChainField (G : ℕ → Polarized π) (L : IntermediateField k X.F) : Prop :=
  ∀ z : X.F, z ∈ L ↔ ∀ F : Incidence G, F.pt z ∈ F.param.fieldRange

def EndpointDimension (x y : X.F →ₐ[k] Ω) :=
  Algebra.trdeg x.fieldRange (IntermediateField.adjoin x.fieldRange (Set.range y))

/-! ### Numerical torsion, the joint input from Kleiman and CDL

Use a bounded family of matrices and the Jacobian of a smooth projective
curve, as in MINIMAL_DEPENDENCIES.md. Products below are over the original
field. Both fibre restrictions retain the line bundle up to equivalence. -/

/-- Rational curve classes span the numerical space, expressed dually. -/
def RationalSpanning (X : Variety k) : Prop :=
  ∀ D : Divisor X, RCartier D →
    (∀ C : Curve X, C.Rational → degree C D = 0) → AbsTrivial D

def GeneratedBy {n : ℕ} (D : Divisor X) (s : Fin n → X.F) : Prop :=
  Cartier D ∧ (∀ i, IsSection D ⊤ 1 (s i)) ∧
    ∀ x : X.S, ∃ i, GeneratesAt D 1 (s i) x

/-- The matrix is a nowhere vanishing section of a direct sum of copies
of O(D), and its two-by-two minors vanish identically. -/
def RankOneMatrix {n : ℕ} (D : Divisor X) (M : Fin n → Fin n → X.F) : Prop :=
  Cartier D ∧ (∀ i j, IsSection D ⊤ 1 (M i j)) ∧
  (∀ i j r s, M i j * M r s = M i s * M r j) ∧
  ∀ x : X.S, ∃ i j, GeneratesAt D 1 (M i j) x

def Factors {n : ℕ} (M : Fin n → Fin n → X.F) (A B : Divisor X) : Prop :=
  ∃ s t : Fin n → X.F, GeneratedBy A s ∧ GeneratedBy B t ∧ ∀ i j, M i j = s i * t j

structure Product (X Y : Variety k) where
  W : Variety k
  fst : W.S ⟶ X.S
  snd : W.S ⟶ Y.S
  overK : fst ≫ X.toSpec = W.toSpec
  square : IsPullback fst snd X.toSpec Y.toSpec
  normal : IsNormal W.S

namespace Product
variable (P : Product X Y)

/-- Restriction to X over a closed point of Y. -/
def atSecond (D : Divisor P.W) (y : Y.S) (A : Divisor X) : Prop :=
  ∃ i : X.S ⟶ P.W.S, i ≫ P.fst = 𝟙 X.S ∧ (∀ x, P.snd (i x) = y) ∧ RestrictsCartier i D A

/-- Restriction to Y over a closed point of X. -/
def atFirst (D : Divisor P.W) (x : X.S) (A : Divisor Y) : Prop :=
  ∃ i : Y.S ⟶ P.W.S, i ≫ P.snd = 𝟙 Y.S ∧ (∀ y, P.fst (i y) = x) ∧ RestrictsCartier i D A

def DegreeZero (D : Divisor P.W) : Prop :=
  ∀ x : X.S, IsClosed ({x} : Set X.S) →
    ∃ A, P.atFirst D x A ∧ A.sum (fun _ t => t) = 0

end Product

def CurveEquiv (A B : Divisor X) : Prop :=
  ∃ (T : Variety k) (P : Product X T) (D : Divisor P.W) (s t : T.S),
    Regular T ∧ topologicalKrullDim T.S = 1 ∧ Cartier D ∧
    IsClosed ({s} : Set T.S) ∧ IsClosed ({t} : Set T.S) ∧
    P.atSecond D s A ∧ P.atSecond D t B

/-- The part of the curve Picard functor used here. A Poincaré line
bundle distinguishes closed points and classifies each degree-zero
family on a normal variety by a morphism to the projective Jacobian. -/
structure Jacobian (C : Variety k) where
  J : Variety k
  projective : IsHProjective J.toSpec
  normal : IsNormal J.S
  P : Product J C
  D : Divisor P.W
  cartier : Cartier D
  zero : P.DegreeZero D
  points : ∀ E : Divisor C, Cartier E → E.sum (fun _ t => t) = 0 →
    ∃! j : J.S, IsClosed ({j} : Set J.S) ∧ P.atFirst D j E
  families : ∀ (T : Variety k), IsNormal T.S → ∀ (Q : Product T C) (B : Divisor Q.W),
    Cartier B → Q.DegreeZero B → ∃ f : T.S ⟶ J.S, f ≫ J.toSpec = T.toSpec ∧
      ∀ t : T.S, IsClosed ({t} : Set T.S) → ∀ E : Divisor C,
        Q.atFirst B t E → P.atFirst D (f t) E

end BCHM.NR
end
end
