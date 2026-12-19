module

public import BCHM.Session2.ResolutionFanBoundary
public import BCHM.Session2.ResolutionFanCartier
public import BCHM.Session2.ResolutionFanOccurs

/-! The regular crepant subdivision over the given crossing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

theorem resolve [IsAlgClosed k] (C : Crossing D) (F : Fan m) :
    ∃ (Y : Variety k) (p : Modification Y X) (E : Fin (m+1) → Prime Y)
      (K B : Divisor Y), QFactorial Y ∧ Function.Injective E ∧ separated E ∧
      p.f (E 0).val = D.S.val ∧ p.f (E (Fin.last m)).val = D.A.val ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last m → p.f (E i).val = C.x) ∧
      PullsTo p D.S.divisor (∑ i, (F.v i).1 • (E i).divisor) ∧
      PullsTo p D.A.divisor (∑ i, (F.v i).2 • (E i).divisor) ∧
      PushesTo p K D.K ∧ PushesTo p B D.B ∧ (∀ i, B (E i) = 0) ∧
      Dlt K ((∑ i, (E i).divisor) + B) ∧
      PullsTo p (D.K + D.S.divisor + D.A.divisor + D.B)
        (K + (∑ i, (E i).divisor) + B) := by
  obtain ⟨Y,a,N,h⟩ := model D F
  obtain ⟨E,hr⟩ := h.allRays C
  obtain ⟨K,B,hK,hB,he,hd,hp⟩ := hr.divisors
  exact ⟨Y,a,E,K,B,hr.factorial,hr.inj,hr.separated,hr.centres.1,hr.centres.2.1,
    hr.centres.2.2,hr.pull.1,hr.pull.2,hK,hB,he,hd,hp⟩

end BCHM.Comparison.FanBlowup
end
end

