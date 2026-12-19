module
public import BCHM.Session2.LowerShift
import BCHM.Session2.TraceMargin
import BCHM.Session2.TraceSplit
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative estimates for the residue system. The prime support
in the strict margin controls every member of the error sequence,
even if the individual summands of a presentation have larger support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open scoped Classical
universe u
namespace BCHM.Comparison.ShiftTest
open Session1
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n}
  {M : Envelope A} {D : Divisor M.V}

theorem growth [IsAlgClosed k] (S : ShiftTest M) {C : Divisor M.T} (hc : Cartier C) :
    AmpleMargin M.τ.f (fun i => S.C i + C) := by
  obtain ⟨r,H,u,hH,hu,ht⟩ := S.tends
  let L : Fin (r+1) → Divisor M.T := Fin.cons (S.V₀ - S.G - C) H
  let w (i : ℕ) : Fin (r+1) → ℝ := Fin.cons (1:ℝ) (u i)
  have hr (j : Fin (r+1)) : RCartier (L j) := by
    cases j using Fin.cases
    · exact realSub (realSub S.realCartier (transferReal S.eq)) (Session1.realCartier hc)
    · exact Session1.realCartier (hH _)
  refine boundedMargin Finset.univ M.normal M.τ.projective M.H M.ample S.m S.increases _
    (fun i => cartierAdd (S.cartier i) hc) L hr w (fun _ => 1) ?_
  obtain ⟨N,hN⟩ := ht 1 one_pos
  refine ⟨N,fun i hi => ⟨fun j _ => ?_,?_⟩⟩
  · cases j using Fin.cases
    · simp [w]
    · exact (hN i hi _).le
  change S.m i • M.H - (S.C i + C) = _
  simp only [Fin.sum_univ_succ,L,w,Fin.cons_zero,Fin.cons_succ,one_smul,← hu]
  rw [← sub_eq_iff_eq_add'.mpr (S.error i)]
  abel

theorem chartError (S : ShiftTest M) (V : Chart M D) :
    ∃ E : ℕ → Divisor V.Y, (∀ i, PullsTo V.π (S.U i) (E i)) ∧
      ∀ P, Tendsto (fun i => E i P) atTop (𝓝 0) := by
  obtain ⟨r,H,u,hH,hu,ht⟩ := S.tends
  choose L hL _ using fun j => (hH j).pull M.normal V.π
  have hzero (j : Fin r) : Tendsto (fun i => u i j) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := ht ε he
    exact eventually_atTop.2 ⟨N,fun i hi => by simpa [Real.dist_eq] using hN i hi j⟩
  refine ⟨fun i => ∑ j, u i j • L j,fun i => ?_,fun P => ?_⟩
  · rw [hu]
    intro P
    suffices ∀ s : Finset (Fin r), PullbackCoeff V.π (∑ j ∈ s, u i j • H j) P
        ((∑ j ∈ s, u i j • L j) P) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using coeffZero V.π P
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,Finsupp.add_apply,
        Finsupp.smul_apply,smul_eq_mul]
      exact coeffAdd (coeffSmul (hL j P) _) ih
  simpa only [Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,zero_mul,Finset.sum_const_zero]
    using tendsto_finsetSum Finset.univ (fun j _ => (hzero j).mul_const (L j P))

def slope (S : ShiftTest M) (η : ℚ) (i : ℕ) : ℚ := S.m i + S.J.θ - S.c + η

theorem late (S : ShiftTest M) (V : Chart M D) {P' R : Divisor V.Y} (hr : 0 ≤ R)
    (hs : ∀ Q, Q ∈ V.B.support ∨ (P'-V.H) Q ≠ 0 ∨
      (∃ i d, PullbackCoeff V.π (S.U i) Q d ∧ d ≠ 0) → 0 < R Q) :
    ∃ (η : ℚ) (c : ℝ) (N : ℕ), 0 < η ∧ 0 < c ∧ ∀ i ≥ N,
      0 < S.slope η i ∧ ∃ E, PullsTo V.π (S.U i) E ∧
      (4*c) • (V.B + R) ≤ R + E - (η:ℝ) • (P'-V.H) := by
  obtain ⟨d,hd,hd'⟩ := supportBound R (P'-V.H) hr fun Q hQ =>
    Finsupp.mem_support_iff.mpr (hs Q (.inr (.inl (Finsupp.mem_support_iff.mp hQ)))).ne'
  obtain ⟨b,hb,hb'⟩ := supportBound R V.B hr fun Q hQ =>
    Finsupp.mem_support_iff.mpr (hs Q (.inl hQ)).ne'
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (show (0:ℝ) < (1/4)/d by positivity)
  let c := (1:ℝ)/8/(b+1)
  have hc : 0 < c := by unfold c; positivity
  have hcb : 4*c*(b+1) = 1/2 := by
    rw [mul_assoc,show c*(b+1) = 1/8 from div_mul_cancel₀ _ (by positivity)]
    norm_num
  obtain ⟨E,hE,he⟩ := S.chartError V
  have hlim : ∀ᶠ i in atTop, ∀ Q ∈ R.support, -(R Q)/4 < E i Q := by
    refine (eventually_all_finset _).mpr fun Q hQ => ?_
    have hp : 0 < R Q := lt_of_le_of_ne (hr Q) (Finsupp.mem_support_iff.mp hQ).symm
    exact (he Q).eventually (lt_mem_nhds (show -(R Q)/4 < 0 by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
  obtain ⟨T,hT⟩ := exists_nat_gt (S.c - S.J.θ)
  refine ⟨η,c,max N T,by exact_mod_cast hη,hc,fun i hi => ⟨?_,E i,hE i,?_⟩⟩
  · have hi' : S.c - S.J.θ < (S.m i:ℚ) :=
      hT.trans_le (Nat.cast_le.mpr ((le_of_max_le_right hi).trans (S.increases.id_le i)))
    unfold slope
    linarith [show 0 < η by exact_mod_cast hη]
  intro Q
  have hq : -(R Q)/4 ≤ E i Q := by
    by_cases hQ : Q ∈ R.support
    · exact (hN i (le_of_max_le_left hi) Q hQ).le
    have hz : E i Q = 0 := by
      by_contra hn
      exact hQ (Finsupp.mem_support_iff.mpr (hs Q (.inr (.inr ⟨i,_,hE i Q,hn⟩))).ne')
    simp [hz,Finsupp.notMem_support_iff.mp hQ]
  have h1 : (η:ℝ) * (P'-V.H) Q ≤ 1/4 * R Q := by
    calc
      _ ≤ (η:ℝ) * (d * R Q) := mul_le_mul_of_nonneg_left (hd' Q) hη.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ hd).mp hη').le (hr Q)
  have h2 : 4*c * (V.B Q + R Q) ≤ 1/2 * R Q := by
    rw [← hcb,mul_assoc (4*c)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul,one_mul]
    exact add_le_add (show V.B Q ≤ b * R Q from hb' Q) le_rfl
  rw [Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul]
  linarith only [hq,h1,h2]

end BCHM.Comparison.ShiftTest
end
