module

public import BCHM.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-!
# Divisorial limits and residual perturbation (§15)

Orders are stored as real-valued functions with the unused slot at zero set to zero.
All valuation inequalities involving a finite order restrict to nonzero arguments.
Working with finite test lists allows nets over uncountable fields.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter

universe u

namespace BCHM.Graphs

variable {k : Type u} [Field k] {X W : Variety k}

def Regular (X : Variety k) : Prop := ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)

def Weight (X : Variety k) (v : X.F → ℝ) : Prop :=
  v 0 = 0 ∧ (∀ c : k, v (letI := X.scalars; algebraMap k X.F c) = 0) ∧
  (∀ f g, f ≠ 0 → g ≠ 0 → v (f*g) = v f + v g) ∧
  ∀ f g, f ≠ 0 → g ≠ 0 → f + g ≠ 0 → min (v f) (v g) ≤ v (f + g)

abbrev germ (X : Variety k) (x : X.S) :=
  algebraMap (X.S.presheaf.stalk x) X.S.functionField

def Center (X : Variety k) (v : X.F → ℝ) (x : X.S) : Prop :=
  ∀ a : X.S.presheaf.stalk x, a ≠ 0 →
    0 ≤ v (germ X x a) ∧ (0 < v (germ X x a) ↔ ¬ IsUnit a)

def Centered (X : Variety k) (v : X.F → ℝ) : Prop :=
  Weight X v ∧ ∃ x : X.S, Center X v x

def Divisorial (X : Variety k) (v : X.F → ℝ) : Prop :=
  ∃ (T : Variety k) (_ : IsNormal T.S) (a : Modification T X) (P : Prime T)
      (r : ℝ), 0 < r ∧ ∀ f, v f = r * (ord P (a.pull f) : ℝ)

/-- Value of a real Cartier divisor using local equations at the centre. -/
def Value (v : X.F → ℝ) (D : Divisor X) (d : ℝ) : Prop :=
  ∃ (x : X.S) (V : X.S.Opens) (r : ℕ) (c : Fin r → ℝ) (f : Fin r → X.F),
    Center X v x ∧ x ∈ V ∧ (∀ i, f i ≠ 0) ∧
    (∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (f i) : ℝ)) ∧
    d = ∑ i, c i * v (f i)

/-- The pullback of the discrepancy expression on a regular higher model.
At the centre take a complete regular system of parameters as local crossing
coordinates, and add the value of the relative canonical divisor. -/
def Test (K B : Divisor X) (v : X.F → ℝ) (d : ℝ) : Prop :=
  ∃ (T : Variety k) (_ : Regular T) (a : Modification T X) (L G : Divisor T),
    IsCanonical L ∧ PushesTo a L K ∧ PullsTo a (K+B) G ∧
    ∃ (x : T.S) (r : ℕ) (t : Fin r → T.S.presheaf.stalk x) (b : ℝ),
      Center T (v ∘ a.pull.symm) x ∧ ringKrullDim (T.S.presheaf.stalk x) = r ∧
      Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _ ∧
      Value (v ∘ a.pull.symm) (L - G) b ∧
      d = b + ∑ i, v (a.pull.symm (germ T x (t i)))

/-- Finite discrepancy of a possibly non-effective subpair. -/
def PairDiscrepancy (K B : Divisor X) (v : X.F → ℝ) (d : ℝ) : Prop :=
  SubPair K B ∧ Centered X v ∧ IsLUB {r | Test K B v r} d

/-- Finite ordinary log discrepancy, expressed by its least upper bound. -/
def Discrepancy (X : Variety k) (v : X.F → ℝ) (d : ℝ) : Prop :=
  ∃ K : Divisor X, PairDiscrepancy K 0 v d

def Discrete (v : X.F → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ f, ∃ z : ℤ, v f = r * z

abbrev Profile (X : Variety k) := X.F →₀ ℝ

def evaluate (P : Profile X) (v : X.F → ℝ) : ℝ :=
  P.sum fun f c => c * v f

def NonnegativeOn (C : Set X.F) (v : X.F → ℝ) : Prop := ∀ f ∈ C, 0 ≤ v f

def SameResidue (C : Set X.F) (v w : X.F → ℝ) : Prop :=
  NonnegativeOn C w ∧ ∀ f ∈ C, 0 < w f ↔ 0 < v f

def Complement (a : Modification X W) (D : Prime W) : Set X.F :=
  {f | f = 0 ∨ ∀ P : Prime W, P ≠ D → 0 ≤ ord P (a.pull.symm f)}

def Proportional (w v : X.F → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ f, w f = r * v f

/-- Characteristic-p coordinate operators, with uniqueness imposed on every input. -/
structure Projections (X : Variety k) (p n : ℕ) where
  basis : Fin (p^n) → X.F
  coord : Fin (p^n) → X.F → X.F
  expansion : ∀ f, f = ∑ i, basis i * coord i f ^ p
  unique : ∀ (f : X.F) (z : Fin (p^n) → X.F),
    f = ∑ i, basis i * z i ^ p → ∀ i, coord i f = z i

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

/-- A smooth prime has regular quotient local rings along its support. -/
def SmoothPrime (J : Prime X) : Prop := ∀ x ∈ J.locus, SNCAt J.divisor x

/-- Q is the fixed discrepancy and L records discrepancy transverse to J. -/
def Scores (J : Prime X) (Θ : Divisor X) (v : X.F → ℝ) (q l : ℝ) : Prop :=
  ∃ a t j : ℝ, Discrepancy X v a ∧ Value v Θ t ∧ Value v J.divisor j ∧
    q = a - t ∧ l = a - j

def primeWeight (J : Prime X) (Θ : Divisor X) : X.F → ℝ :=
  fun f => (ord J f : ℝ) / (1 - Θ J)

/-- The finite list of profiles and the approximating divisorial sequence of §15.
The eventual lower bound uses a single constant even though the starting index
can depend on the element of the kernel. -/
structure ResidualData (J : Prime X) (Θ : Divisor X) (C : Set X.F) where
  positive : 0 < 1 - Θ J
  count : ℕ
  rows : Fin (count + 1) → Profile X
  normalized : ∀ j, evaluate (rows j) (primeWeight J Θ) = 1
  u_nonnegative : NonnegativeOn C (primeWeight J Θ)
  b : X.F
  mem : b ∈ C
  c : ℝ
  c_positive : 0 < c
  scale : c * primeWeight J Θ b = 1
  sequence : ℕ → X.F → ℝ
  L : ℕ → ℝ
  Q : ℕ → ℝ
  divisorial : ∀ i, Divisorial X (sequence i)
  scores : ∀ i, Scores J Θ (sequence i) (Q i) (L i)
  transverse : ∀ i, 0 < L i
  divergent : ∀ M : ℝ, ∀ᶠ i in atTop, ∃ j, Value (sequence i) J.divisor j ∧ M * L i < j
  upper : ∀ i j, Q i ≤ evaluate (rows j) (sequence i)
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ C, 0 < primeWeight J Θ f →
    ∀ᶠ i in atTop,
      -B * primeWeight J Θ f * L i ≤ sequence i f - c * primeWeight J Θ f * sequence i b

def Perturbed {J : Prime X} {Θ : Divisor X} {C : Set X.F}
    (D : ResidualData J Θ C) (w : X.F → ℝ) (s : ℚ) : Prop :=
  SameResidue C (primeWeight J Θ) w ∧ ¬ Proportional w (primeWeight J Θ) ∧
  Value w J.divisor 1 ∧ ∃ q l : ℝ, Scores J Θ w q l ∧
    l ≤ (s : ℝ) ∧ 0 < q ∧ ∀ j, q ≤ evaluate (D.rows j) w

/-- An affine open of the smooth prime with a local defining parameter. -/
structure PrimeChart (J : Prime X) where
  S : Variety k
  regular : Regular S
  affine : IsAffine S.S
  i : S.S ⟶ X.S
  immersion : IsImmersion i
  overK : i ≫ X.toSpec = S.toSpec
  V : X.S.Opens
  image : Set.range i = J.locus ∩ (V : Set X.S)
  t : X.F
  cuts : EquationOn J.divisor V t

def Leading {J : Prime X} (U : PrimeChart J) (f : X.F) (r : U.S.F) : Prop :=
  f ≠ 0 ∧ r ≠ 0 ∧ RestrictsFunction U.i (f * U.t ^ (-ord J f)) r

/-- The generic complement ring is obtained by inverting all nonzero
functions on the affine base of the spread. -/
def Localized (C : Set X.F) (A : Subring X.F) : Set X.F :=
  {f | ∃ d ∈ A, d ≠ 0 ∧ d * f ∈ C}

def TrivialOn (A : Subring X.F) (v : X.F → ℝ) : Prop := ∀ f ∈ A, v f = 0

/-- The residue of f is algebraic over the localized base. A polynomial with
coefficients in A is sufficient after clearing denominators. -/
def AlgebraicResidue (A : Subring X.F) (v : X.F → ℝ) (f : X.F) : Prop :=
  ∃ P : Polynomial A, P ≠ 0 ∧
    (P.eval₂ A.subtype f = 0 ∨ 0 < v (P.eval₂ A.subtype f))

end BCHM.Graphs
end
end
