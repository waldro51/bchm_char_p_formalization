module

public import BCHM.Session3.GStepsFractions
import Mathlib.Tactic.Linarith

/-! Normalized system of a selected row. Unused background functions
are kept in the list with a zero divisor and weight one, so that
the ACC input only needs strictly positive background weights. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Inversion
variable {k : Type u} [Field k] {T : Variety k} {Y Z : Chart T} {B : Marks Z}
    {N : PrimeNormalization Y.S} {D : Fin B.count → Divisor Y.Y}
    {r p : ℕ} {t : ℚ} {I : Finset T.F}

def weights (B : Marks Z) (i : Fin B.count) := if B.e i = 0 then (1:ℚ) else B.e i

theorem weight_pos (B : Marks Z) (i : Fin B.count) : 0 < weights B i := by
  unfold weights
  split
  · exact one_pos
  · exact lt_of_le_of_ne (B.effective i) (Ne.symm ‹_›)

attribute [local instance] Variety.scalars

private theorem background (N : PrimeNormalization Y.S)
    (hD : ∀ i, Residual Y (B.f i) (D i)) :
    ∃ (M : Fin B.count → Mark N.T) (R : Fin B.count → Divisor Y.Y),
      (∀ i, (M i).V = Submodule.span k {1}) ∧
      (∀ i, 0 ≤ R i ∧ IntegralDiv (R i) ∧ R i Y.S = 0 ∧
        ProperRestriction N.ν (R i) (M i).G) ∧
      ProperRestriction N.ν (∑ i, (B.e i:ℝ) • D i)
        (∑ i, (weights B i:ℝ) • (M i).G) := by
  let R (i : Fin B.count) : Divisor Y.Y := if B.e i = 0 then 0 else D i
  have hR (i) : 0 ≤ R i ∧ IntegralDiv (R i) ∧ R i Y.S = 0 := by
    unfold R
    split
    · exact ⟨le_rfl,fun _ => ⟨0,by simp⟩,rfl⟩
    · exact ⟨(hD i).1,(residual_integral (hD i)).2,(residual_integral (hD i)).1⟩
  choose E he hq hr using fun i => restrict_effective Y.data.2.1.1.2.1.1 N
    (Y.data.1 _ (hR i).2.1) (hR i).1 (hR i).2.2
  refine ⟨fun i => divisorMark ⟨he i,hq i⟩,R,fun _ => rfl,fun i =>
    ⟨(hR i).1,(hR i).2.1,(hR i).2.2,hr i⟩,proper_sum (fun i => ?_) _⟩
  have h : (weights B i:ℝ) • R i = (B.e i:ℝ) • D i := by
    by_cases e : B.e i = 0 <;> simp [R,weights,e]
  rw [← h]
  exact proper_smul (hr i) _

theorem weighted_zero {n : ℕ} (b : Fin n → ℚ) {f : Fin n → T.F}
    {M : Fin n → Divisor Y.Y} (hm : ∀ i, Residual Y (f i) (M i)) :
    (∑ i, (b i:ℝ) • M i) Y.S = 0 := by
  simp [Finset.sum_apply',fun i => (residual_integral (hm i)).1]

theorem plain_zero {n : ℕ} {f : Fin n → T.F} {M : Fin n → Divisor Y.Y}
    (hm : ∀ i, Residual Y (f i) (M i)) : (∑ i, M i) Y.S = 0 := by
  simp [Finset.sum_apply',fun i => (residual_integral (hm i)).1]

private theorem from_normalization {L Θ : Divisor N.T}
    (h0 : IsDifferent N Y.K 0 L Θ)
    {M : Fin (B.count+1) → Mark N.T}
    (hD : ∀ i, Residual Y (B.f i) (D i))
    (hB : ProperRestriction N.ν (∑ i, (B.e i:ℝ) • D i)
      (∑ i : Fin B.count, (weights B i:ℝ) • (M i.succ).G))
    (hconst : ∀ i : Fin B.count, (M i.succ).V = Submodule.span k {1})
    (hlift : ∀ A : Divisor N.T, (∃ s ∈ (M 0).V, Principal (A-(M 0).G) s) →
      ∃ (f : T.F) (H : Divisor Y.Y), f ∈ spanOf T I ∧ Y.v f = idealOrder I Y.v ∧
        Residual Y f H ∧ ProperRestriction N.ν H A)
    [IsAlgClosed k] (h : RationalPair L Θ) {c : ℝ} (hc : 0 < c)
    (hs : TestSystems L Θ M (Fin.cons c (fun i => (weights B i : ℝ))) false)
    (ha : AdmitsAverages L Θ M) : FloorTest Y B I c := by
  intro u hu hu'
  have h1 : 0 < (u:ℝ) := by exact_mod_cast hu
  have h2 : (u:ℝ) < 1 := by exact_mod_cast hu'
  obtain ⟨m,A,hm,hA,hk⟩ :=
    samples_of_test h (fun i => (weight_pos B i).le) hc h1 h2 hconst hs ha
  choose g G hg hv hr hpr using fun i => hlift _ (hA i).2
  refine ⟨D,m,g,G,N,L,_,hD,hm,fun i => ⟨hg i,hv i,hr i⟩,?_,hk⟩
  refine add_different h0 ?_
    (proper_smul (add_proper hB (proper_sum hpr Finset.univ) (c/m)) (u:ℝ))
  simp only [Finsupp.smul_apply,Finsupp.add_apply,weighted_zero B.e hD,plain_zero hr,
    smul_zero,add_zero]

variable [IsAlgClosed k] [CharP k p]

set_option maxHeartbeats 1200000 in
theorem normalized_test (hp : p.Prime) (hd : InRange p Y.Y)
    (snc : ∀ (F : Divisor Y.Y) (R : Prime Y.Y),
      ∃ V : Y.Y.S.Opens, R.val ∈ V ∧ ∀ x ∈ V, SNCAt F x)
    (h : MarkedPair Y B I t) (ht : 0 < (t:ℝ)) :
    ∃ (N : PrimeNormalization Y.S) (L Θ : Divisor N.T)
      (M : Fin (B.count+1) → Mark N.T),
      topologicalKrullDim Y.Y.S = topologicalKrullDim N.T.S + 1 ∧
      RationalPair L Θ ∧ Fractions Θ (L+Θ) (fun i => (M i).G) ∧
      TestSystems L Θ M (Fin.cons 0 (fun i => (weights B i:ℝ))) true ∧
      TestSystems L Θ M (Fin.cons (t:ℝ) (fun i => (weights B i:ℝ))) false ∧
      ∀ c : ℝ, 0 < c → TestSystems L Θ M (Fin.cons c (fun i => (weights B i:ℝ))) false →
        AdmitsAverages L Θ M → FloorTest Y B I c := by
  obtain ⟨D,r,g,G,hD,hr,hg,hplt⟩ := h
  obtain ⟨N,_,_,hdim⟩ := normalizeFloor Y.S
  have hbare : Plt Y.K Y.S.divisor := by simpa using Y.data.2.1
  have hb : Plt Y.K (Y.S.divisor+0) := by rwa [add_zero]
  obtain ⟨L,Θ,h0,_⟩ := lcAdjunction hp hd Y.K 0 hb.1 rfl N
  have hk := (dltAdjunction hp hd _ _ (plt_dlt hb (snc _)) rfl Y.data.1 N L Θ h0).2.1 hb
  have hrat := bare_rational hp hd hbare Y.data.1 h0 hk
  obtain ⟨A,E,hE,hA,hlift⟩ := residual_mark N hr hg
  obtain ⟨F,R,hF,hR,hres⟩ := background N hD
  let M : Fin (B.count+1) → Mark N.T := Fin.cons A F
  have hconst (i : Fin B.count) : (M i.succ).V = Submodule.span k {1} := by
    simpa only [M,Fin.cons_succ] using hF i
  have hB : ProperRestriction N.ν (∑ i, (B.e i:ℝ) • D i)
      (∑ i : Fin B.count, (weights B i:ℝ) • (M i.succ).G) := by
    simpa only [M,Fin.cons_succ] using hres
  let W := (∑ i, (B.e i:ℝ) • D i) + ((t:ℝ)/r) • ∑ i, G i
  have hw : W Y.S = 0 := by
    simp only [W,Finsupp.add_apply,Finsupp.smul_apply,weighted_zero B.e hD,
      plain_zero (fun i => (hg i).2.2),smul_zero,add_zero]
  have hp' : Plt Y.K (Y.S.divisor + W) := by unfold W; rwa [← add_assoc]
  have ha := add_different h0 hw
    (add_proper hB (proper_sum (fun i => (hE i).1) Finset.univ) ((t:ℝ)/r))
  have hfull := (dltAdjunction hp hd _ _ (plt_dlt hp' (snc _)) hw Y.data.1 N _ _ ha).2.1 hp'
  have hw' (i) : 0 ≤ (weights B i : ℝ) := by exact_mod_cast (weight_pos B i).le
  have htest := test_of_samples (M := M) hrat hr hw' ht.le E
    (fun i => by simpa only [M,Fin.cons_zero] using (hE i).2) (fun i => by
      rw [hconst]; exact Submodule.subset_span (Set.mem_singleton _)) hfull
  refine ⟨N,L,Θ,M,hdim,hrat,?_,htest.decrease hrat.1.1.1 ?_,
    test_lower hrat htest le_rfl,fun c hc hs =>
      from_normalization h0 hD hB hconst ?_ hrat hc hs⟩
  · refine fractions hp hd hbare Y.data.1 h0 hk.1.2.1
      (R := Fin.cons (G ⟨0,hr⟩) R) ?_
    intro i
    cases i using Fin.cases
    · have h0' := (hg ⟨0,hr⟩).2.2
      simpa only [Fin.cons_zero,M,hA] using
        And.intro h0'.1 (And.intro (residual_integral h0').2
          (And.intro (residual_integral h0').1 (hE ⟨0,hr⟩).1))
    · rename_i i
      simpa only [M,Fin.cons_succ] using hR i
  · intro i
    cases i using Fin.cases <;> simp [ht.le]
  · simpa only [M,Fin.cons_zero] using hlift

end BCHM.Graphs.SystemGap
end
