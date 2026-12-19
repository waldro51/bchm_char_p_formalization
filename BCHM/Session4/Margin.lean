module

public import BCHM.Session5.Box
public import BCHM.Types.BasePointFree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K L B : Divisor X}

/-- Decrease one coefficient at a time, taking a new ample neighbourhood
after each choice. This only uses monotonicity of klt under subtraction. -/
private theorem roundBoundary (hπ : ProjectiveOver π) (hf : QFactorial X)
    (S : Finset (Prime X)) (h : KltPair K B) (ha : Ample π (L-(K+B)))
    (hr : ∀ P, P ∉ S → ∃ q : ℚ, B P = q) :
    ∃ G, RationalDiv G ∧ KltPair K G ∧ Ample π (L-(K+G)) := by
  induction S using Finset.induction_on generalizing B with
  | empty => exact ⟨B, fun P => hr P (Finset.notMem_empty P), h, ha⟩
  | @insert P S hP ih =>
    by_cases hz : B P = 0
    · refine ih h ha (fun Q hQ => ?_)
      by_cases he : Q = P
      · exact ⟨0, by rw [he, hz, Rat.cast_zero]⟩
      exact hr Q (by simp [he, hQ])
    have hp : 0 < B P := lt_of_le_of_ne (h.2.1 P) (Ne.symm hz)
    obtain ⟨ε, he, ho⟩ := ampleOpen π hπ h.1.1 _ P.divisor ha (realCartierOfFactorial hf _)
    obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (max_lt hp (sub_lt_self (B P) he))
    have hpos := sub_pos.mpr hhi
    have hlow := lt_of_le_of_lt (le_max_right _ _) hlo
    have hamp := ho (B P - q) (by rw [abs_of_pos hpos]; linarith)
    let G := B - (B P - q) • P.divisor
    have hval : G P = q := by simp [G, Prime.divisor]
    have hval' (Q) (hne : Q ≠ P) : G Q = B Q := by simp [G, Prime.divisor, Ne.symm hne]
    have heff : 0 ≤ G := by
      intro Q
      change 0 ≤ G Q
      by_cases hq : Q = P
      · rw [hq, hval]
        exact (le_max_left _ _).trans hlo.le
      rw [hval' Q hq]
      exact h.2.1 Q
    have hle : G ≤ B := by
      intro Q
      by_cases hq : Q = P
      · rw [hq, hval]
        exact hhi.le
      exact (hval' Q hq).le
    refine ih (Session5.kltDown hf h heff hle) ?_ (fun Q hQ => ?_)
    · rw [show L - (K + G) = L - (K + B) + (B P - q) • P.divisor by dsimp [G]; abel]
      exact hamp
    · by_cases hq : Q = P
      · exact ⟨q, hq.symm ▸ hval⟩
      rw [hval' Q hq]
      exact hr Q (by simp [hq, hQ])

private theorem scaleNef (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (h : Nef π L) {t : ℝ} (ht : 0 ≤ t) : Nef π (t • L) := by
  apply (nefCurveCriterion π hπ hx _ (realSmul h.1 t)).mpr
  intro C hv
  rw [degree_smul hx C h.1]
  exact mul_nonneg ht ((nefCurveCriterion π hπ hx L h.1).mp h C hv)

theorem makeMargin {p : ℕ} [CharP k p] (hp : p.Prime)
    (hπ : ProjectiveOver π) (hf : QFactorial X) (h : BPF.Margin π K B L) :
    ∃ (G : Divisor X) (m : ℕ), 0 < m ∧ RationalDiv G ∧ KltPair K G ∧
      Ample π (m • L - (K+G)) := by
  obtain ⟨hk, _, hn, a, ha, hN, A, hA, hle⟩ := h
  let N := a • L - (K+B)
  let E := N - A
  have hx := hk.1.1
  obtain ⟨ε, he, hb⟩ := kltSmallAddition hp K B E hk
    (realCartierOfFactorial hf E) (sub_nonneg.mpr hle)
  let t := min ε (1 / 2)
  have ht : 0 < t := lt_min he (by norm_num)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num))
  have h₁ := ampleAddNef π hπ hx _ _ (Session5.scaleAmple hA ht) (scaleNef hπ hx hN ht')
  obtain ⟨m, hm⟩ := exists_nat_gt a
  have h₂ := ampleAddNef π hπ hx _ _ h₁ (scaleNef hπ hx hn (sub_nonneg.mpr hm.le))
  have ha' : Ample π (m • L - (K+(B+t • E))) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    convert h₂ using 1
    dsimp [N, E]
    module
  obtain ⟨G, hr, hk', hG⟩ := roundBoundary hπ hf (B+t • E).support
    (hb t ht.le (min_le_left _ _)) ha' (fun P hP =>
      ⟨0, by rw [Finsupp.notMem_support_iff.mp hP, Rat.cast_zero]⟩)
  exact ⟨G, m, Nat.cast_pos.mp (ha.trans hm), hr, hk', hG⟩

end BCHM.Session4
end
end
