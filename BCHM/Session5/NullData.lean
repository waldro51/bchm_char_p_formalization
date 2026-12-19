module

public import BCHM.Types.NefReduction
public import BCHM.Intersection

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
variable {k : Type u} [Field k] {X B T : Variety k}

structure NullIncidence (L : Divisor X) where
  B : Variety k
  T : Variety k
  g : T.S ⟶ B.S
  projective : ProjectiveOver g
  flat : Flat g
  eval : T.S ⟶ X.S
  overK : eval ≫ X.toSpec = T.toSpec
  members : ∀ b : B.S, IsClosed ({b} : Set B.S) →
    ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
      Set.range j = g ⁻¹' {b} ∧ j ≫ eval = C.f ∧ degree C L = 0


namespace Null

def Slicing (k : Type u) [Field k] : Prop :=
  ∀ (R : Variety k), IsNormal R.S → IsHProjective R.toSpec →
    ∀ {n : ℕ} (I : IntersectionForm R (n+2)) {H F D : Divisor R},
    RCartier H → RCartier F → RCartier D →
    (∀ C : Curve R, Set.range C.f ⊆ support F → degree C D = 0) → I.pair H F D = 0

def Represents {L : Divisor X} (Z : NullIncidence L) (C : Curve X) : Prop :=
  ∃ b : Z.B.S, IsClosed ({b} : Set Z.B.S) ∧ Set.range C.f = Z.eval '' (Z.g ⁻¹' {b})

def Member (g : T.S ⟶ B.S) (h : T.S ⟶ X.S) (C : Curve X) (b : B.S) : Prop :=
  ∃ j : C.T.S ⟶ T.S, Set.range j = g ⁻¹' {b} ∧ j ≫ h = C.f

theorem represents {L : Divisor X} (Z : NullIncidence L) (C : Curve X)
    (b : Z.B.S) (hc : IsClosed ({b} : Set Z.B.S)) (h : Member Z.g Z.eval C b) :
    Represents Z C := by
  obtain ⟨j,hj,he⟩ := h
  refine ⟨b,hc,?_⟩
  rw [← hj,← he,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp]

end Null
end BCHM.NR
end
