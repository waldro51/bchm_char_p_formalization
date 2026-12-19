module

public import BCHM.BasePointFreeStages

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace BCHM.BPF

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

/-- The common model relating the chosen extraction and the polarized
replacement. The lowered adjoint has an effective error supported over
the exceptional locus of the map to the replacement. -/
structure ReplacementGraph (T : LocalReplacement A) where
  W : Variety k
  a : Modification W A.X₁
  b : Modification W T.T
  normal : IsNormal W.S
  comm : a.f ≫ A.extract.f ≫ A.f = b.f ≫ T.v
  puncture : ∀ (w : W.S) (x : T.O.S), A.extract.f (a.f w) = T.i x → b.f w = T.j x
  overlap : ∃ (V : Variety k) (u : V.S ⟶ W.S) (l : V.S ⟶ T.O.S),
    IsOpenImmersion u ∧ u ≫ a.f ≫ A.extract.f = l ≫ T.i ∧ u ≫ b.f = l ≫ T.j
  noExtraction : ∀ E, ¬Exceptional b E → ¬Exceptional a E
  marked : ∀ (E : Prime W) (P : Prime A.X₁) (Q : Prime T.T),
    a.f E.val = P.val → b.f E.val = Q.val → T.S Q = A.S.divisor P
  canonical : ∃ K, IsCanonical K ∧ PushesTo a K A.K ∧ PushesTo b K T.K
  comparison : ∃ D G, PullsTo a A.adjoint D ∧ PullsTo b (T.K + T.B) G ∧
    G ≤ D ∧ ∀ E, ¬Exceptional b E → G E = D E

end BCHM.BPF
end
