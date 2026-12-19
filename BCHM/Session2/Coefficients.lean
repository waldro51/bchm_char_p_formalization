module

public import BCHM.Session2.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Local pullback expressions. Linearity of the relation works even
without assuming that the centre of a valuation is on a normal model. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X Y : Variety k} {g : Modification Y X}
    {P : Prime Y} {D G : Divisor X} {x y : ℝ}

theorem coeffZero (g : Modification Y X) (P : Prime Y) : PullbackCoeff g 0 P 0 :=
  ⟨⊤, 0, 0, 0, trivial, fun i => Fin.elim0 i, by simp, by simp⟩

theorem coeffSmul (h : PullbackCoeff g D P x) (r : ℝ) :
    PullbackCoeff g (r • D) P (r*x) := by
  obtain ⟨U, n, a, f, hu, hf, hd, rfl⟩ := h
  refine ⟨U, n, fun i => r * a i, f, hu, hf, fun E he => ?_, ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul, hd E he, Finset.mul_sum]
    simp only [mul_assoc]
  · simp only [Finset.mul_sum, mul_assoc]

theorem coeffAdd (h : PullbackCoeff g D P x) (h' : PullbackCoeff g G P y) :
    PullbackCoeff g (D+G) P (x+y) := by
  obtain ⟨U, n, a, f, hu, hf, hd, rfl⟩ := h
  obtain ⟨V, m, b, t, hv, ht, hg, rfl⟩ := h'
  refine ⟨U ⊓ V, n+m, Fin.append a b, Fin.append f t, ⟨hu, hv⟩, ?_, fun E he => ?_, ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hf, ht]
  · simp only [Finsupp.add_apply, hd E he.1, hg E he.2, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right]
  · simp [Fin.sum_univ_add]

theorem coeffSub (h : PullbackCoeff g D P x) (h' : PullbackCoeff g G P y) :
    PullbackCoeff g (D-G) P (x-y) := by
  simpa [sub_eq_add_neg] using coeffAdd h (coeffSmul h' (-1))

theorem coeffExists (g : Modification Y X) (P : Prime Y) (h : RCartier D) :
    ∃ x, PullbackCoeff g D P x := by
  obtain ⟨m, c, H, hh, rfl⟩ := h
  suffices ∀ s : Finset (Fin m), ∃ x, PullbackCoeff g (∑ i ∈ s, c i • H i) P x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using coeffZero g P⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨V, f, hv, hf, he⟩ := hh i (g.f P.val)
    have hp : PullbackCoeff g (H i) P (ord P (g.pull f)) :=
      ⟨V, 1, fun _ => 1, fun _ => f, hv, fun _ => hf,
        fun Q hQ => by simp [he Q hQ], by simp⟩
    rw [Finset.sum_insert hi]
    exact ⟨_, coeffAdd (coeffSmul hp (c i)) hx⟩

/-- Even if the value is not unique, the discrepancy of two expressions
for the same divisor can be added to any other expression. -/
theorem coeffSplit (hd : RCartier D) (hg : RCartier G) (r s : ℝ) (hrs : r + s = 1)
    (h : PullbackCoeff g (r • D + s • G) P x) :
    ∃ a b, PullbackCoeff g D P a ∧ PullbackCoeff g G P b ∧ x = r*a+s*b := by
  obtain ⟨a, ha⟩ := coeffExists g P hd
  obtain ⟨b, hb⟩ := coeffExists g P hg
  have hz := coeffSub h (coeffAdd (coeffSmul ha r) (coeffSmul hb s))
  rw [sub_self] at hz
  have h1 := coeffAdd ha hz
  have h2 := coeffAdd hb hz
  rw [add_zero] at h1 h2
  refine ⟨_, _, h1, h2, ?_⟩
  linear_combination -(x - (r*a + s*b)) * hrs

theorem supportBound (D E : Divisor X) (hz : 0 ≤ D) (hs : E.support ⊆ D.support) :
    ∃ c : ℝ, 0 < c ∧ E ≤ c • D := by
  let C (P : Prime X) := |E P| / D P
  have hn (P) : 0 ≤ C P := div_nonneg (abs_nonneg _) (hz P)
  refine ⟨(∑ P ∈ E.support, C P) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun P _ => hn P) one_pos, fun P => ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases h : P ∈ E.support
  · have hp : 0 < D P := lt_of_le_of_ne (hz P) (Finsupp.mem_support_iff.mp (hs h)).symm
    apply (div_le_iff₀ hp).mp
    calc
      _ ≤ C P := div_le_div_of_nonneg_right (le_abs_self _) hp.le
      _ ≤ ∑ Q ∈ E.support, C Q := Finset.single_le_sum (fun Q _ => hn Q) h
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  · rw [Finsupp.notMem_support_iff.mp h]
    exact mul_nonneg (add_nonneg (Finset.sum_nonneg fun Q _ => hn Q) zero_le_one) (hz P)

end BCHM.Comparison
end
end
