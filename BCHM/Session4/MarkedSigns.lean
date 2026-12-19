module

public import BCHM.Session4.MarkedWall
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.Marked
open BPF
variable {k : Type u} [Field k] {X Y : Variety k}

def mark (D : Divisor X) : Divisor X := (-D) ⊔ 0

theorem coeff (D : Divisor X) (E : Prime X) : mark D E = max (-(D E)) 0 := by
  simp only [mark,Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply]

theorem neg_iff (D : Divisor X) (E : Prime X) : mark D E ≠ 0 ↔ D E < 0 := by
  rw [coeff]
  by_cases h : 0 ≤ D E
  · simp [max_eq_right (neg_nonpos.mpr h),not_lt.mpr h]
  have hh := neg_pos.mpr (lt_of_not_ge h)
  rw [max_eq_left hh.le]
  exact iff_of_true hh.ne' (lt_of_not_ge h)

theorem parts (D : Divisor X) : (D ⊔ 0) - mark D = D := by
  ext E
  rw [Finsupp.sub_apply,Finsupp.sup_apply,Finsupp.zero_apply,coeff]
  change max (D E) 0 - max (-(D E)) 0 = D E
  rcases le_total 0 (D E) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem rational {D : Divisor X} (h : RationalDiv D) : RationalDiv (mark D) := by
  intro E
  obtain ⟨q,hq⟩ := h E
  rcases le_total 0 (D E) with he|he
  · exact ⟨0,by rw [coeff,max_eq_right (neg_nonpos.mpr he),Rat.cast_zero]⟩
  exact ⟨-q,by rw [coeff,max_eq_left (neg_nonneg.mpr he),Rat.cast_neg,hq]⟩

theorem support_eq (P N : Divisor X) (hp : 0 ≤ P) (hn : 0 ≤ N)
    (hdis : ∀ E, P E ≠ 0 → N E = 0) : mark (P-N) = N := by
  ext E
  rw [coeff,Finsupp.sub_apply]
  by_cases he : P E = 0
  · rw [he,zero_sub,neg_neg,max_eq_left (show 0 ≤ N E from hn E)]
  rw [hdis E he,sub_zero,max_eq_right (neg_nonpos.mpr (show 0 ≤ P E from hp E))]

/-- Only the finitely many positive errors on the exceptional polarization
need a bound. All negative errors keep their sign. -/
theorem reserve {D J : Divisor X} (hj : 0 ≤ J)
    (hnz : ∀ E, J E ≠ 0 → D E ≠ 0) {v : ℝ} (hv : 0 < v) :
    ∃ δ : ℚ, 0 < (δ : ℝ) ∧ (δ : ℝ) < v ∧
      ∀ E, (D-(δ : ℝ) • J) E < 0 ↔ D E < 0 := by
  let I := J.support.filter fun E => 0 < D E
  have hm : ∃ b : ℝ, 0 < b ∧ ∀ E ∈ I, b ≤ D E / J E := by
    by_cases hi : I.Nonempty
    · let b := I.inf' hi fun E => D E / J E
      refine ⟨b,(Finset.lt_inf'_iff hi).mpr ?_,fun E hE => Finset.inf'_le _ hE⟩
      intro E hE
      obtain ⟨hm,hpos⟩ := Finset.mem_filter.mp hE
      exact div_pos hpos ((hj E).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.mp hm)))
    exact ⟨1,one_pos,fun E hE => (hi ⟨E,hE⟩).elim⟩
  obtain ⟨b,hb,hmin⟩ := hm
  obtain ⟨δ,hd,hlt⟩ := exists_rat_btwn (lt_min hv hb)
  refine ⟨δ,hd,(lt_min_iff.mp hlt).1,fun E => ?_⟩
  rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
  by_cases he : J E = 0
  · rw [he,mul_zero,sub_zero]
  have hj' : 0 < J E := (hj E).lt_of_ne (Ne.symm he)
  refine ⟨fun h => ?_,fun h => by linarith [mul_pos hd hj']⟩
  by_contra! hne
  have hpos := lt_of_le_of_ne hne (Ne.symm (hnz E he))
  have hi : E ∈ I := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr he,hpos⟩
  exact (sub_pos.mpr ((lt_div_iff₀ hj').mp
    ((lt_min_iff.mp hlt).2.trans_le (hmin E hi)))).not_ge h.le

end BCHM.Session4.Marked
end
