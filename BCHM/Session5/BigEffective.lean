module

public import BCHM.Session5.Vertical
public import BCHM.Session5.Principal
public import BCHM.Session5.Relative
public import BCHM.Numerical
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Clearing vertical poles and obtaining actual representatives of big divisors. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.Session5
universe u
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D H : Divisor X}

theorem clearVertical (hx : IsNormal X.S) (O : U.S.Opens)
    (ho : π (genericPoint X.S) ∈ O)
    (h : ∀ P : Prime X, π P.val ∈ O → 0 ≤ D P) :
    ∃ E, 0 ≤ E ∧ RelLinEq π D E := by
  obtain ⟨H, hH, he, hp⟩ := verticalTwist hx O ho
  obtain ⟨b, hb⟩ := (D.support.finite_toSet.image (fun P => -D P)).bddAbove
  let t := max b 0
  have ht : 0 ≤ t := le_max_right _ _
  refine ⟨D + t • H, ?_, ?_⟩
  · intro P
    rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hm : P ∈ D.support
    · by_cases hP : π P.val ∈ O
      · exact add_nonneg (h P hP) (mul_nonneg ht (he P))
      rw [add_comm]
      apply neg_le_iff_add_nonneg.mp
      exact (hb (Set.mem_image_of_mem _ hm)).trans
        ((le_max_left b 0).trans (le_mul_of_one_le_right ht (hp P hP)))
    rw [Finsupp.notMem_support_iff.mp hm, zero_add]
    exact mul_nonneg ht (he P)
  simpa only [smul_zero, add_zero] using
    (RelLinEq.refl π D).add ((RelLinEq.ofTwist hH).symm.smul t)

theorem localAmple (V : U.S.affineOpens) (hx : π (genericPoint X.S) ∈ V.val)
    (ha : AmpleCartier π D) :
    ∃ E, RelLinEq π D E ∧ ∀ P : Prime X, π P.val ∈ V.val → 0 ≤ E P := by
  obtain ⟨m, f, O, hm, hsec, hin, _, hv⟩ := ha.2 V _ hx
  have hf := ((hv _).mp hin).2.1
  obtain ⟨L, hl, _⟩ := principalExists f hf
  refine ⟨D + (m : ℝ)⁻¹ • L, ?_, fun P hp => ?_⟩
  · simpa only [smul_zero, add_zero] using
      (RelLinEq.refl π D).add ((RelLinEq.ofTwist (principalTwist hl π)).symm.smul (m : ℝ)⁻¹)
  have hpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := (unroundedSectionTest _ _ _ _ hf).mp hsec P hp
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hl.2]
  rw [← mul_nonneg_iff_of_pos_left hpos, mul_add, mul_inv_cancel_left₀ hpos.ne', add_comm]
  exact h

theorem bigEffective (hx : IsNormal X.S) (h : Big π D) :
    ∃ E, 0 ≤ E ∧ RelLinEq π D E := by
  obtain ⟨A, ⟨n, c, L, hc, rfl⟩, hle⟩ := h
  obtain ⟨V, hv, hp, _⟩ := exists_isAffineOpen_mem_and_subset
    (show π (genericPoint X.S) ∈ (⊤ : U.S.Opens) from trivial)
  choose G hg hg' using fun i => localAmple (π := π) ⟨V, hv⟩ hp (hc i).2
  let M := ∑ i, c i • L i
  let N := ∑ i, c i • G i
  have he : RelLinEq π M N := RelLinEq.sum Finset.univ (fun i => (hg i).smul (c i))
  have hrel : RelLinEq π D (D-M+N) := he.congrDiff (by abel)
  have hloc (P : Prime X) (hP : π P.val ∈ V) : 0 ≤ (D-M+N) P := by
    rw [Finsupp.add_apply]
    refine add_nonneg ((show 0 ≤ D-M from sub_nonneg.mpr hle) P) ?_
    simp only [N, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i).1.le (hg' i P hP)
  obtain ⟨E, hE, heq⟩ := clearVertical hx V hp hloc
  exact ⟨E, hE, hrel.trans heq⟩

end BCHM.Session5
