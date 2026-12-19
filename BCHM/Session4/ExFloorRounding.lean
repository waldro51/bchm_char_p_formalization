module

public import BCHM.Numerical
public import BCHM.Types.Steps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- Lower the finitely many coefficients off a chosen subset of the floor
to rational coefficients, preserving relative anti-ampleness. -/
theorem roundBoundaryAtSet [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (K B : Divisor X) (hb : IsBoundary B) (S : Set (Prime X))
    (hS : ∀ P ∈ S, B P = 1) (ha : Ample π (-(K+B))) :
    ∃ G : Divisor X, 0 ≤ G ∧ G ≤ B ∧ RationalDiv G ∧ (∀ P ∈ S, G P = 1) ∧
      (∀ P, P ∉ S → G P < 1) ∧ Ample π (-(K+G)) := by
  have round (F : Finset (Prime X)) (hSF : ∀ P ∈ F, P ∉ S) (D : Divisor X)
      (hD : 0 ≤ D) (hDB : D ≤ B) (hDS : ∀ P ∈ S, D P = 1) (hDa : Ample π (-(K+D)))
      (hr : ∀ Q, Q ∉ F → (∃ q : ℚ, D Q = (q : ℝ)) ∧ (Q ∉ S → D Q < 1)) :
      ∃ G : Divisor X, 0 ≤ G ∧ G ≤ B ∧ RationalDiv G ∧ (∀ P ∈ S, G P = 1) ∧
        (∀ P, P ∉ S → G P < 1) ∧ Ample π (-(K+G)) := by
    induction F using Finset.induction_on generalizing D with
    | empty =>
      exact ⟨D, hD, hDB, fun Q => (hr Q (Finset.notMem_empty Q)).1, hDS,
        fun Q => (hr Q (Finset.notMem_empty Q)).2, hDa⟩
    | @insert P F hP ih =>
      have hPS : P ∉ S := hSF P (Finset.mem_insert_self _ _)
      have hSF' : ∀ Q ∈ F, Q ∉ S := fun Q h => hSF Q (Finset.mem_insert_of_mem h)
      by_cases hz : D P = 0
      · refine ih hSF' D hD hDB hDS hDa (fun Q hQ => ?_)
        by_cases he : Q = P
        · subst Q
          exact ⟨⟨0, by simp [hz]⟩, fun _ => hz ▸ zero_lt_one⟩
        · exact hr Q (by simp [he, hQ])
      have hp : 0 < D P := (hD P).lt_of_ne (Ne.symm hz)
      obtain ⟨ε, hε, hopen⟩ :=
        ampleOpen π hπ hx (-(K+D)) P.divisor hDa (realCartierOfFactorial hf _)
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (max_lt hp (sub_lt_self (D P) hε))
      have hqpos : 0 < (q : ℝ) := (le_max_left _ _).trans_lt hqlo
      have heps : |D P-(q : ℝ)| < ε := by
        rw [abs_of_pos (sub_pos.mpr hqhi)]
        linarith [(le_max_right 0 (D P-ε)).trans_lt hqlo]
      let G := D-(D P-(q : ℝ)) • P.divisor
      have hGP : G P = (q : ℝ) := by simp [G, Prime.divisor]
      have hGQ (Q : Prime X) (hQ : Q ≠ P) : G Q = D Q := by
        simp [G, Prime.divisor, Ne.symm hQ]
      have hG0 : 0 ≤ G := by
        intro Q
        change 0 ≤ G Q
        by_cases hQ : Q = P
        · subst Q
          rw [hGP]
          exact hqpos.le
        · rw [hGQ Q hQ]
          exact hD Q
      have hGD : G ≤ D := by
        intro Q
        by_cases hQ : Q = P
        · subst Q
          rw [hGP]
          exact hqhi.le
        · exact (hGQ Q hQ).le
      have hGA : Ample π (-(K+G)) := by
        rw [show -(K+G) = -(K+D)+(D P-(q : ℝ)) • P.divisor by dsimp [G]; abel]
        exact hopen _ heps
      refine ih hSF' G hG0 (hGD.trans hDB) (fun Q h =>
        (hGQ Q (fun e => hPS (e ▸ h))).trans (hDS Q h)) hGA (fun Q hQ => ?_)
      by_cases hQP : Q = P
      · subst Q
        refine ⟨⟨q, hGP⟩, fun _ => ?_⟩
        rw [hGP]
        exact hqhi.trans_le ((hDB P).trans (hb.2 P))
      · rw [hGQ Q hQP]
        exact hr Q (by simp [hQP, hQ])
  refine round (B.support.filter fun P => P ∉ S) (fun P h => (Finset.mem_filter.mp h).2)
    B hb.1 le_rfl hS ha (fun Q hQ => ?_)
  by_cases hQS : Q ∈ S
  · exact ⟨⟨1,by simpa using hS Q hQS⟩,fun h => (h hQS).elim⟩
  · have hz : B Q = 0 := Finsupp.notMem_support_iff.mp (fun h =>
      hQ (Finset.mem_filter.mpr ⟨h,hQS⟩))
    exact ⟨⟨0, by simpa using hz⟩, fun _ => hz ▸ zero_lt_one⟩

/-- Lower the finitely many coefficients off a designated unit prime
to rational coefficients, preserving relative anti-ampleness. -/
theorem roundBoundaryOffFloor [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hf : QFactorial X) (K B : Divisor X) (hb : IsBoundary B) (S : Prime X)
    (hS : B S = 1) (ha : Ample π (-(K+B))) :
    ∃ G : Divisor X, 0 ≤ G ∧ G ≤ B ∧ RationalDiv G ∧ G S = 1 ∧
      (∀ P, P ≠ S → G P < 1) ∧ Ample π (-(K+G)) := by
  obtain ⟨G,he,hle,hr,hg,hlt,ha'⟩ := roundBoundaryAtSet hπ hx hf K B hb {S}
    (by rintro P (rfl : P = S); exact hS) ha
  exact ⟨G,he,hle,hr,hg S rfl,fun P hP => hlt P hP,ha'⟩

end BCHM.Session4
end
