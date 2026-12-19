module

public import BCHM.Types.BasePointFree
import BCHM.Numerical
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1
variable {k : Type u} [Field k] {W U : Variety k} {f : W.S ⟶ U.S}

private theorem rationalIntervalAvoiding (a b : ℝ) (hab : a < b) (F : Finset ℝ) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∉ F := by
  induction F using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨q,hqa,hqb⟩ := exists_rat_btwn hab
    exact ⟨q,hqa,hqb,Finset.notMem_empty _⟩
  | @insert t s ht ih =>
    by_cases hat : a < t
    · obtain ⟨q,hqa,hqb,hqs⟩ := ih a (min b t) (lt_min hab hat)
      refine ⟨q,hqa,hqb.trans_le (min_le_left _ _),?_⟩
      intro h
      obtain h | h := Finset.mem_insert.mp h
      · exact (hqb.trans_le (min_le_right _ _)).ne h
      · exact hqs h
    · obtain ⟨q,hqa,hqb,hqs⟩ := ih a b hab
      refine ⟨q,hqa,hqb,?_⟩
      intro h
      obtain h | h := Finset.mem_insert.mp h
      · exact ((le_of_not_gt hat).trans_lt hqa).ne' h
      · exact hqs h

/-- Rational perturbations on a finite set of prime divisors separate the
positive thresholds, while keeping a strict ample margin. -/
theorem separatedPerturbation [IsAlgClosed k] (hw : IsNormal W.S)
    (hπ : ProjectiveOver f) (E : Finset (Prime W))
    (hCart : ∀ P ∈ E, RCartier P.divisor) (A G : Divisor W)
    (hG : RationalDiv G) (hA : Ample f (A-G)) (a v : Prime W → ℝ)
    (hGle : ∀ P ∈ E, 0 ≤ G P ∧ G P < a P) :
    ∃ H : Divisor W, RationalDiv H ∧ Ample f (A-H) ∧
      (∀ P ∈ E, G P < H P ∧ H P < a P) ∧
      (∀ P ∉ E, H P = G P) ∧
      ∀ P ∈ E, ∀ Q ∈ E, 0 < v P → 0 < v Q →
        (a P-H P)/v P = (a Q-H Q)/v Q → P = Q := by
  induction E using Finset.induction_on with
  | empty => exact ⟨G,hG,hA,by simp,by simp,by simp⟩
  | @insert P s hPs ih =>
    have hSin (Q : Prime W) (hQ : Q ∈ s) : Q ∈ insert P s := Finset.mem_insert_of_mem hQ
    have hPin : P ∈ insert P s := Finset.mem_insert_self _ _
    obtain ⟨H,hHrat,hHamp,hHin,hHout,hHsep⟩ :=
      ih (fun Q hQ => hCart Q (hSin Q hQ)) (fun Q hQ => hGle Q (hSin Q hQ))
    obtain ⟨ε,hε,hsmall⟩ := ampleOpen f hπ hw (A-H) P.divisor hHamp (hCart P hPin)
    let b := min ε (a P-G P)
    have hb : 0 < b := lt_min hε (sub_pos.mpr (hGle P hPin).2)
    let F := s.image fun Q => a P - H P - v P * ((a Q-H Q)/v Q)
    obtain ⟨δ,hδ,hδb,hδF⟩ := rationalIntervalAvoiding 0 b hb F
    let J := H + (δ : ℝ) • P.divisor
    have hJ (Q : Prime W) : J Q = if Q = P then H Q + δ else H Q := by
      by_cases h : Q = P
      · subst Q
        simp [J,Prime.divisor]
      · simp [J,Prime.divisor,h]
    have hrat : RationalDiv J := by
      intro Q
      obtain ⟨q,hq⟩ := hHrat Q
      rw [hJ]
      split
      · exact ⟨q+δ,by rw [hq,Rat.cast_add]⟩
      · exact ⟨q,hq⟩
    have hamp : Ample f (A-J) := by
      have hclose : |-(δ : ℝ)| < ε := by
        rw [abs_neg,abs_of_pos hδ]
        exact hδb.trans_le (min_le_left _ _)
      rw [show A-J = (A-H) + (-(δ : ℝ)) • P.divisor by
        change A-(H+(δ:ℝ) • P.divisor) = (A-H)+(-(δ:ℝ)) • P.divisor
        rw [neg_smul]
        abel]
      exact hsmall (-(δ : ℝ)) hclose
    have hJP : J P = G P + δ := by simp [hJ,hHout P hPs]
    have hJS (Q : Prime W) (hQ : Q ∈ s) : J Q = H Q :=
      by simp [hJ,show Q ≠ P from fun e => hPs (e ▸ hQ)]
    have hsep (Q : Prime W) (hQ : Q ∈ s) (hvP : 0 < v P)
        (he : (a P-J P)/v P = (a Q-J Q)/v Q) : False := by
      rw [hJS Q hQ] at he
      have hh := (div_eq_iff hvP.ne').mp he
      apply hδF
      refine Finset.mem_image.mpr ⟨Q,hQ,?_⟩
      rw [hJP] at hh
      rw [hHout P hPs]
      linarith
    refine ⟨J,hrat,hamp,?_,?_,?_⟩
    · intro Q hQ
      obtain e | hQ := Finset.mem_insert.mp hQ
      · subst Q
        rw [hJP]
        have hδa : (δ : ℝ) < a P-G P := hδb.trans_le (min_le_right ε _)
        exact ⟨lt_add_of_pos_right _ hδ,by linarith⟩
      · rw [hJS Q hQ]
        exact hHin Q hQ
    · intro Q hQ
      have ht : Q ≠ P := fun e => hQ (e.symm ▸ hPin)
      have hqs : Q ∉ s := fun he => hQ (hSin Q he)
      simpa [hJ,ht] using hHout Q hqs
    · intro Q hQ R hR hvQ hvR he
      obtain eQ | hQ := Finset.mem_insert.mp hQ
      · subst Q
        obtain eR | hR := Finset.mem_insert.mp hR
        · exact eR.symm
        · exact (hsep R hR hvQ he).elim
      · obtain eR | hR := Finset.mem_insert.mp hR
        · subst R
          exact (hsep Q hQ hvR he.symm).elim
        · rw [hJS Q hQ,hJS R hR] at he
          exact hHsep Q hQ R hR hvQ hvR he

end BCHM.BPF
end
