module

public import BCHM.ComparisonStages
import BCHM.Session2.LocalTraceTest
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.TraceSplit
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-! The finite set of centres in the shifted trace test includes all
components of the discrepancy before the last splitting perturbation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n}
    {M : Envelope A} {D : Divisor M.V}

theorem Chart.localMargin {p : ℕ} (hp : p.Prime) (V : Chart M D) (S : ShiftTest M)
    (x : M.T.S) (hΛ : 0 ≤ S.Λ) (hs : Splits p S.K S.Λ x) (C : Divisor M.T)
    (hc : Cartier C) (hle : C ≤ S.V₀) :
    ∃ (e : ℕ) (Ξ : Divisor M.T), 0 < e ∧ StrictMargins V S C Ξ ∧
      Cartier ((p^e-1) • (S.K.K+Ξ)) ∧ SurjectiveTrace S.K Ξ (p^e) x := by
  have := A.affine
  have := A.finite
  have := isAffine_of_isAffineHom A.base
  obtain ⟨P,hP,_,hp'⟩ := restrictionExists A.normalX A.ν A.index A.Pavoids
  obtain ⟨P',hP',_⟩ := pullbackExists A.ν.normal V.normal V.r P hp'
  obtain ⟨L,hL,_⟩ := pullbackExists M.normal V.normal V.π _ (transferReal S.target)
  obtain ⟨r,H,u,hH,hu,_⟩ := S.tends
  obtain ⟨J,hJ⟩ := finitePullSupports M.normal V.π H hH
  let Z := V.B.support ∪ (P'-V.H).support ∪ J ∪ (L-V.K.K).support
  obtain ⟨B,B',hB,hb,hB',hb',hpos⟩ := LocalTest.centers M.normal V.normal V.π M.ample Z
  obtain ⟨e,Ξ,he,hΞ,h0,hc',hdom,ht⟩ :=
    LocalTest.traceTest hp M.normal M.ample S.K S.Λ hΛ hs B hB hb
  have hd : 0 < p^e-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt he.ne')
  have hd' : (0 : ℝ) < (p^e-1 : ℕ) := by exact_mod_cast hd
  obtain ⟨H₀,h₀,_⟩ := pullbackExists M.normal V.normal V.π _ (realOfQCartier ⟨_,hd,hc'⟩)
  obtain ⟨R,hR,_⟩ := pullbackExists M.normal V.normal V.π _
    (Session1.realSub S.realCartier (Session1.realCartier hc))
  have hnn : 0 ≤ R := fun E => (hR E).nonneg M.normal (sub_nonneg.mpr hle)
  have hδ (E) : PullbackCoeff V.π (Ξ - S.Λ) E (H₀ E - L E) := by
    simpa only [add_sub_add_left_eq_sub] using coeffSub (h₀ E) (hL E)
  have hbound (E) : B' E ≤ ((p^e-1 : ℕ) : ℝ) * (H₀ E - L E) := by
    have hl := coeffSmul (hδ E) ((p^e-1 : ℕ) : ℝ)
    rw [Nat.cast_smul_eq_nsmul] at hl
    exact sub_nonneg.mp ((coeffSub hl (hB' E)).nonneg M.normal (sub_nonneg.mpr hdom))
  refine ⟨e,Ξ,he,⟨hc,hΞ,h0,P,P',R+(H₀-L),H₀,hP,hP',?_,h₀,?_,?_⟩,hc',ht⟩
  · intro E
    rw [add_sub_assoc,Finsupp.add_apply,Finsupp.sub_apply]
    exact coeffAdd (hR E) (hδ E)
  · exact add_nonneg hnn (fun E =>
      nonneg_of_mul_nonneg_right ((hb' E).trans (hbound E)) hd')
  · intro E hE
    rw [Finsupp.add_apply,Finsupp.sub_apply]
    refine add_pos_of_nonneg_of_pos (hnn E) ?_
    by_cases he' : L E ≤ V.K.K E ∧ V.K.K E < H₀ E
    · exact sub_pos.mpr (he'.1.trans_lt he'.2)
    have hm : E ∈ Z := by
      rcases hE with hE|hE|⟨i,d,hd,hne⟩|hE
      · simp [Z,hE]
      · have h : E ∈ (P'-V.H).support := Finsupp.mem_support_iff.mpr hE
        simp [Z,h]
      · rw [hu] at hd
        have h := hJ _ E d hd hne
        simp [Z,h]
      · have h : E ∈ (L-V.K.K).support := Finsupp.mem_support_iff.mpr (by
          rw [Finsupp.sub_apply]
          exact sub_ne_zero.mpr (fun he => he' ⟨he.le,hE⟩))
        simp [Z,h]
    exact pos_of_mul_pos_right ((hpos E hm).trans_le (hbound E)) hd'.le

end BCHM.Comparison
end
