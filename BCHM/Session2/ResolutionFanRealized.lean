module

public import BCHM.Session2.ResolutionFanExistence
public import BCHM.Session2.ResolutionFanDesc
import BCHM.Divisors
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two total transforms and the centres of all rays. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

open FanBase Session1
variable {C : Crossing D} {E : Fin (m+1) → Prime Y}

theorem Realized.inj (h : Realized C F a N E) : Function.Injective E := by
  intro i j e
  exact vector_injective F ((h.weight i).unique (by rw [e];exact h.weight j))

theorem Realized.separated (h : Realized C F a N E) : Comparison.separated E :=
  fun i j hij => h.model.separate hij (h.weight i) (h.weight j)

theorem Realized.centres (h : Realized C F a N E) :
    a.f (E 0).val = D.S.val ∧ a.f (E (Fin.last m)).val = D.A.val ∧
    ∀ i, i ≠ 0 → i ≠ Fin.last m → a.f (E i).val = C.x := by
  have hne : (0 : Fin (m+1)) ≠ Fin.last m :=
    fun e => (by simpa using F.first.symm.trans ((congrArg F.v e).trans F.last))
  refine ⟨?_,?_,fun i hi hi' => ?_⟩
  · exact (h.model.where_weight C (h.weight 0)).resolve_right (by simp [hne]) |>.2
  · rcases h.model.where_weight C (h.weight (Fin.last m)) with ⟨e,_⟩|⟨_,e⟩|⟨_,e,_⟩
    · exact (hne e.symm).elim
    · exact e
    exact (e rfl).elim
  rcases h.model.where_weight C (h.weight i) with ⟨e,_⟩|⟨e,_⟩|⟨_,_,e⟩
  · exact (hi e).elim
  · exact (hi' e).elim
  exact e

theorem Realized.exceptional (h : Realized C F a N E) (P : Prime Y)
    (hp : Order.coheight (a.f P.val) ≠ 1) :
    ∃ i, E i = P := by
  obtain ⟨i,hi,_⟩ := h.model.weight (h.model.exceptional C P hp)
  exact ⟨i,h.model.unique_weight C i (h.weight i) hi⟩

theorem Realized.outside (h : Realized C F a N E) (P : Prime Y) (hp : P ∉ Set.range E) :
    Weight D a P (0,0) := by
  rcases h.model.classify C P with hw|⟨i,hi⟩
  · exact hw
  exact (hp ⟨i,h.model.unique_weight C i (h.weight i) hi⟩).elim

theorem Realized.pull (h : Realized C F a N E) :
    PullsTo a D.S.divisor (first F E) ∧ PullsTo a D.A.divisor (second F E) := by
  have hl (P : Prime Y) : PullbackCoeff a D.S.divisor P ((first F E) P) ∧
      PullbackCoeff a D.A.divisor P ((second F E) P) := by
    unfold first second
    by_cases hp : P ∈ Set.range E
    · obtain ⟨i,rfl⟩ := hp
      simp only [Finset.sum_apply',Finsupp.smul_apply,Prime.divisor,Finsupp.single_apply,h.inj.eq_iff,
        nsmul_eq_mul,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      exact h.weight i
    have hn (i) : E i ≠ P := fun e => hp ⟨i,e⟩
    simpa [Finset.sum_apply',Finsupp.smul_apply,Prime.divisor,hn,Weight]
      using h.outside P hp
  exact ⟨fun P => (hl P).1,fun P => (hl P).2⟩

theorem Realized.total_real (h : Realized C F a N E) :
    RCartier (first F E) ∧ RCartier (second F E) := by
  have hx := D.dlt.1.2.1.1
  have he {A : Divisor X} {B : Divisor Y} (hp : PullsTo a A B) : RCartier B := by
    obtain ⟨G,hG,hR,_⟩ := pullbackExists hx h.model.normal a A (realCartierOfFactorial D.factorial _)
    exact (show G = B from Finsupp.ext fun P => (hG P).unique (hp P) hx) ▸ hR
  exact ⟨he h.pull.1,he h.pull.2⟩

end BCHM.Comparison.FanBlowup
end
end

