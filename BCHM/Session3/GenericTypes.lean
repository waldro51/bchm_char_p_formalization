module
public import BCHM.GraphsSteps

/-! A centre on the generic scheme need not be closed on the total
space. Keep the underlying affine chart and specify the actual centre
separately. Positivity on its prime ideal means that the image of a
valuation centre is in its closure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T : Variety k}

structure Chart (T : Variety k) where
  base : Graphs.Chart T
  x : base.W.S
  floor : x ∈ base.D.locus

namespace Chart
abbrev Y (Z : Chart T) := Z.base.Y
abbrev W (Z : Chart T) := Z.base.W
abbrev a (Z : Chart T) := Z.base.a
abbrev affine (Z : Chart T) := Z.base.affine
abbrev K (Z : Chart T) := Z.base.K
abbrev S (Z : Chart T) := Z.base.S
abbrev data (Z : Chart T) := Z.base.data
abbrev q (Z : Chart T) := Z.base.q
abbrev slope (Z : Chart T) := Z.base.slope
abbrev D (Z : Chart T) := Z.base.D
abbrev image (Z : Chart T) := Z.base.image
abbrev ι (Z : Chart T) := Z.base.ι
abbrev const (Z : Chart T) := Z.base.const
abbrev A (Z : Chart T) := Z.base.A
abbrev C (Z : Chart T) := Z.base.C
abbrev Failed (Z : Chart T) := Z.base.Failed
abbrev Q (Z : Chart T) := Z.base.Q
abbrev PrimeOrder (Z : Chart T) := Z.base.PrimeOrder

def v (Z : Chart T) (f : T.F) : ℝ := ord Z.S (Z.ι f)

def m (Z : Chart T) : Set T.F :=
  {f ∈ Z.A | ∃ t : Z.W.S.presheaf.stalk Z.x, ¬ IsUnit t ∧
    germ Z.W Z.x t = Z.a.pull.symm (Z.ι f)}

def R (Z : Chart T) : Set T.F :=
  {f | ∃ d ∈ Z.A, d ∉ Z.m ∧ d*f ∈ Z.A}

def AtPoint (Z : Chart T) (v : T.F → ℝ) : Prop :=
  NonnegativeOn Z.A v ∧ ∀ f ∈ Z.m, f ≠ 0 → 0 < v f

end Chart

/-- Conditions preserved through shrinkings and a tower of graph changes. -/
def Transition (Z Y : Chart T) : Prop :=
  Z.A ⊆ Y.A ∧ Z.m = Z.A ∩ Y.m ∧
  (∃ s ∈ Z.C, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert Z.C s) ∧
  (∀ f ∈ Z.m, f ≠ 0 → 0 < Y.v f) ∧
  (∀ v, Y.PrimeOrder v → Z.PrimeOrder v) ∧
  (∀ v d, Y.Q v d → Z.Q v d)

abbrev Marks (Z : Chart T) := Graphs.Marks Z.base

abbrev Positive (Z : Chart T) := Graphs.Positive Z.base

abbrev MarkedPair {Z : Chart T} (Y : Chart T) (B : Marks Z) := Graphs.MarkedPair Y.base B

abbrev FloorTest {Z : Chart T} (Y : Chart T) (B : Marks Z) := Graphs.FloorTest Y.base B

abbrev CloseRows {Z : Chart T} (Y : Chart T) (B : Marks Z) := Graphs.CloseRows Y.base B

def Ratios (Z : Chart T) (B : (T.F → ℝ) → ℝ) : Set ℝ :=
  {s | ∃ (v : T.F → ℝ) (d : ℝ), Z.PrimeOrder v ∧ Z.Q v d ∧
    0 < idealOrder Z.m v ∧ s = (d - B v) / idealOrder Z.m v}

def threshold (Z : Chart T) (B : (T.F → ℝ) → ℝ) : ℝ := sInf (Ratios Z B)

def Descendant (Z Y : Chart T) : Prop :=
  Relation.ReflTransGen (fun X Y : Chart T => Transition X Y ∧ Y.Failed) Z Y

/-- Inversion inequality for a system. The two orders on the left are
computed with the same generators before subtracting the floor contribution. -/
def Inverted (Y : Chart T) (B : (T.F → ℝ) → ℝ) (I : Set T.F) (c : ℝ) : Prop :=
  ∀ (v : T.F → ℝ) (d s : ℝ), Y.Q v d → Y.AtPoint v →
    Value (v ∘ Y.ι.symm) Y.S.divisor s →
    ((Y.q:ℝ) - B Y.v - c*idealOrder I Y.v) * s ≤ d - B v - c*idealOrder I v

def Supports (Y : Chart T) (B : (T.F → ℝ) → ℝ) (I : Set T.F) (c : ℝ) : Prop :=
  ∀ v d, Y.Q v d → Y.AtPoint v → NonnegativeOn Y.C v → B v + c * idealOrder I v ≤ d

def GeneratesIdeal (Z : Chart T) (I : Finset T.F) : Prop :=
  (I : Set T.F) ⊆ Z.m ∧ 0 ∉ I ∧ ∀ g ∈ Z.m,
    ∃ a : T.F → T.F, (∀ f ∈ I, a f ∈ Z.A) ∧ g = ∑ f ∈ I, a f * f

def Selected {Z : Chart T} (B : Marks Z) (X Y : Chart T) (I : Finset T.F)
    (t : ℚ) (c ρ : ℝ) : Prop :=
  Descendant Z X ∧ Transition X Y ∧ Y.Failed ∧ GeneratesIdeal X I ∧
    c-ρ < (t:ℝ) ∧ (t:ℝ) < threshold X B.val ∧ MarkedPair Y B I t ∧
    B.val Y.v + (t:ℝ)*idealOrder I Y.v < Y.q

structure Tower {Z : Chart T} (B : Marks Z) (X : Chart T) (a : ℝ) where
  Y : ℕ → Chart T
  start : Y 0 = X
  step : ∀ i, Transition (Y i) (Y (i+1))
  failed : ∀ i, (Y i).Failed
  pole : ∀ i : ℕ, ∀ f ∈ X.C, -((i:ℝ)+1) ≤ X.v f → f ∈ (Y (i+1)).A
  upper : ∀ i, ((Y (i+1)).q:ℝ) ≤ B.val (Y (i+1)).v +
    a * idealOrder (Y i).m (Y (i+1)).v

end BCHM.Graphs.Generic
end
