module

public import BCHM.Session2.ResolutionFanUnique
public import BCHM.Session2.ResolutionFanDirections
import BCHM.Divisors
import BCHM.Session3.GStepsSupport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The nonzero weights are precisely the strict transforms of
the two axes and the exceptional components over the crossing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup

variable {k : Type u} [Field k] {X Y W : Variety k} {m N : ℕ}
    {a : Modification Y X} {D : TwoFloors X W} {F : Fan m}

variable {E : Prime Y} {C : Crossing D}

theorem vector_injective (F : Fan m) : Function.Injective F.v := by
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · have ht := FanBase.positive F _ _ h
    simp [he,det,mul_comm] at ht
  · exact h
  · have ht := FanBase.positive F _ _ h
    simp [he,det,mul_comm] at ht

theorem vector_ne_zero (F : Fan m) (i : Fin (m+1)) : F.v i ≠ (0,0) := by
  intro he
  rcases (Fin.zero_le i).eq_or_lt with e|h
  · rw [← e,F.first] at he
    contradiction
  have hh := FanBase.positive F _ _ h
  simp [he,det] at hh

theorem Model.strict (h : Model D F a N) {P : Prime X} (e : a.f E.val = P.val) :
    Weight D a E (if D.S = P then (1,0) else if D.A = P then (0,1) else (0,0)) := by
  have hx := D.dlt.1.2.1.1
  have hw (Q : Prime X) : PullbackCoeff a Q.divisor E (Q.divisor P) := by
    obtain ⟨G,hG,_,hp⟩ := pullbackExists hx h.normal a Q.divisor (realCartierOfFactorial D.factorial _)
    rw [← hp P E e]
    exact hG E
  unfold Weight
  by_cases hS : D.S = P
  · subst P
    simpa [Prime.divisor,D.distinct.symm] using And.intro (hw D.S) (hw D.A)
  by_cases hA : D.A = P
  · subst P
    simpa [Prime.divisor,D.distinct] using And.intro (hw D.S) (hw D.A)
  simpa [Prime.divisor,hS,hA] using And.intro (hw D.S) (hw D.A)

theorem Model.classify (h : Model D F a N) (C : Crossing D) (E : Prime Y) :
    Weight D a E (0,0) ∨ ∃ i, Weight D a E (F.v i) := by
  by_cases he : Order.coheight (a.f E.val) = 1
  · have hw := h.strict (E := E) (P := ⟨_,he⟩) rfl
    split at hw
    · exact Or.inr ⟨0,by rwa [F.first]⟩
    split at hw
    · exact Or.inr ⟨Fin.last m,by rwa [F.last]⟩
    exact Or.inl hw
  obtain ⟨i,hi,_⟩ := h.weight (h.exceptional C E he)
  exact Or.inr ⟨i,hi⟩

theorem Model.where_weight (h : Model D F a N) (C : Crossing D) {i : Fin (m+1)}
    (hr : Weight D a E (F.v i)) :
    (i = 0 ∧ a.f E.val = D.S.val) ∨ (i = Fin.last m ∧ a.f E.val = D.A.val) ∨
    (i ≠ 0 ∧ i ≠ Fin.last m ∧ a.f E.val = C.x) := by
  by_cases he : Order.coheight (a.f E.val) = 1
  · let P : Prime X := ⟨_,he⟩
    have hw := hr.unique (h.strict (E := E) (P := P) rfl)
    split at hw
    next hS => exact Or.inl ⟨vector_injective F (hw.trans F.first.symm),congrArg Subtype.val hS.symm⟩
    split at hw
    next hA => exact Or.inr (Or.inl ⟨vector_injective F (hw.trans F.last.symm),
      congrArg Subtype.val hA.symm⟩)
    exact (vector_ne_zero F i hw).elim
  have e := h.exceptional C E he
  obtain ⟨j,hj,hj₀,hjₘ⟩ := h.weight e
  obtain rfl := vector_injective F (hr.unique hj)
  exact Or.inr (Or.inr ⟨hj₀,hjₘ,e⟩)

theorem Model.unique_weight (h : Model D F a N) (C : Crossing D) (i : Fin (m+1)) {P : Prime Y}
    (hr : Weight D a E (F.v i)) (hr' : Weight D a P (F.v i)) : E = P := by
  have hne : (0 : Fin (m+1)) ≠ Fin.last m :=
    fun e => (by simpa using F.first.symm.trans ((congrArg F.v e).trans F.last))
  have hx := D.dlt.1.2.1.1
  rcases h.where_weight C hr with ⟨rfl,e⟩|⟨rfl,e⟩|⟨hi,hj,e⟩
  · rcases h.where_weight C hr' with ⟨_,e'⟩|⟨h0,_⟩|⟨h0,_⟩
    · exact (a.primeOver hx D.S).unique e e'
    · exact (hne h0).elim
    · exact (h0 rfl).elim
  · rcases h.where_weight C hr' with ⟨h0,_⟩|⟨_,e'⟩|⟨_,h0,_⟩
    · exact (hne h0.symm).elim
    · exact (a.primeOver hx D.A).unique e e'
    · exact (h0 rfl).elim
  · rcases h.where_weight C hr' with ⟨h0,_⟩|⟨h0,_⟩|⟨_,_,e'⟩
    · exact (hi h0).elim
    · exact (hj h0).elim
    exact h.unique e e' hj hr hr'

theorem Model.cover (h : Model D F a N) (C : Crossing D) {y : Y.S} (hy : a.f y = C.x) :
    ∃ i, ∃ P : Prime Y, Weight D a P (F.v i) ∧ y ∈ P.locus := by
  have hx := D.dlt.1.2.1.1
  obtain ⟨G,hG,_,_⟩ := pullbackExists hx h.normal a D.S.divisor (realCartierOfFactorial D.factorial _)
  have hsup := Graphs.pull_support_eq hx h.normal (D.factorial _ (primeIntegral D.S))
    (primeEffective _) hG
  have hm : y ∈ support G := by
    rw [hsup,Set.mem_preimage,hy,show support D.S.divisor = D.S.locus from
      by ext x; simp [support,Prime.divisor]]
    exact (show C.x ∈ D.S.locus ∩ D.A.locus by rw [C.cut];exact subset_closure rfl).1
  obtain ⟨P,hp,hy⟩ := Set.mem_iUnion₂.mp hm
  rcases h.classify C P with hz|⟨i,hi⟩
  · exact (Finsupp.mem_support_iff.mp hp (by simpa using (hG P).unique hz.1 hx)).elim
  exact ⟨i,P,hi,hy⟩

end BCHM.Comparison.FanBlowup
end
end

