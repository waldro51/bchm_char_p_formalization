module

public import BCHM.Types.Directed
public import BCHM.Types.Quotient

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

def GraphDifference {π : X.S ⟶ U.S} (φ : BirationalContraction π)
    (D : Divisor X) (E : Divisor φ.W) : Prop :=
  ∃ G M N, TransformsTo φ D G ∧ PullsTo φ.a D M ∧ PullsTo φ.b G N ∧ E = M-N

def StrictDlt {π : X.S ⟶ U.S} (φ : BirationalContraction π) (K B N : Divisor X) : Prop :=
  QFactorial φ.Y ∧ ∃ L G, Dlt L G ∧ TransformsTo φ K L ∧ TransformsTo φ B G ∧
    Nef φ.ρ (L+G) ∧ Negative φ (K+B) (L+G) ∧
    ∀ (E : Prime φ.W) (P : Prime X), φ.a.f E.val = P.val → Exceptional φ.b E → 0 < N P

def SmoothInput (π : X.S ⟶ U.S) (K B N : Divisor X) : Prop :=
  Dlt K B ∧ (∀ x, SNCAt B x) ∧ 0 ≤ N ∧ NumEq π (K+B) N ∧
    FloorLocus B ⊆ support N ∧ support N ⊆ support B ∧
    ∃ (A : Prime X) (G : Divisor X) (γ : ℝ),
      NV.VeryAmple A.divisor ∧ G A = 0 ∧ N A = 0 ∧ 0 < γ ∧ γ < 1/2 ∧
      B = G + γ • A.divisor ∧
      ∀ T, IsBoundary T → T.support ⊆ G.support → Ample π (K+T+(1/2 : ℝ) • A.divisor)

def Avoidable (π : X.S ⟶ U.S) (D H : Divisor X) (P : Prime X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, 0 ≤ M ∧ RelLinEq π M (D+ε • H) ∧ M P = 0

end BCHM
end
end
