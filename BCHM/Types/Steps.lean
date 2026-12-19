module

public import BCHM.Bridge
public import BCHM.Adjunction

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

def IsBoundary (B : Divisor X) : Prop := 0 ≤ B ∧ ∀ P, B P ≤ 1

def NonLocus (K B : Divisor X) : Set X.S :=
  {x | ∃ (v : Place X) (d : ℝ), LogDiscrepancy v.a K B v.E d ∧ d < 0 ∧
    x ∈ closure {v.center}}

def LowPlace (K B : Divisor X) (v : Place X) : Prop :=
  Exceptional v.a v.E ∧ ∃ d, LogDiscrepancy v.a K B v.E d ∧ d ≤ 1

def Extracts (a : Modification Y X) (F : Finset (Place X)) : Prop :=
  (∀ v ∈ F, Displays a v) ∧
  ∀ E, Exceptional a E → ∃ v ∈ F, ∀ t : X.F, ord E (a.pull t) = v.value t

def RationalGenerator (π : X.S ⟶ U.S) (D : Divisor X) (n : ℕ) (α : CurveClass X) : Prop :=
  ∃ C : Curve X, C.Vertical π ∧ C.Rational ∧ OnRay α C.cls ∧
    0 < -degree C D ∧ -degree C D ≤ 2*n

def SupportsRay (π : X.S ⟶ U.S) (L : Divisor X) (α : CurveClass X) : Prop :=
  Nef π L ∧ ∀ β ∈ Cone π, β L = 0 ↔ OnRay α β

def ContractsRay (π : X.S ⟶ U.S) (f : X.S ⟶ Y.S) (α : CurveClass X) : Prop :=
  Contraction f ∧ RankOne f ∧ (∃ q, ProjectiveOver q ∧ f ≫ q = π) ∧
    ∀ C : Curve X, C.Vertical f ↔ C.Vertical π ∧ OnRay α C.cls

def Descent (f : X.S ⟶ Y.S) (D : Divisor X) : Prop :=
  (∃ G : Divisor Y, Restricts f G D) ∧
  (QCartier D → ∃ (m : ℕ) (H : Divisor Y), 0 < m ∧ RestrictsCartier f H (m • D))

end BCHM
end
end
