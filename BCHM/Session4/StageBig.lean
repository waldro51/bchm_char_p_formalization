module

public import BCHM.Types.BasePointFree
public import BCHM.Divisors
import BCHM.Numerical
import BCHM.Session4.Rational
import BCHM.Session5.AmpleSums
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u

namespace BCHM.BPF
open Session1 Session5
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {D : Divisor X}

/-- Changing the representative of an ample Cartier divisor by a principal
divisor preserves its generating affine opens. -/
theorem ampleAddPrincipal {E : Divisor X} {t : X.F}
    (hD : AmpleCartier π D) (hE : Principal E t) :
    AmpleCartier π (D+E) := by
  have hCE : Cartier E := fun x => ⟨⊤, t, trivial, hE.1, fun P _ => hE.2 P⟩
  have hCD := cartier_add hD.1 hCE
  refine ⟨hCD, fun V x hx => ?_⟩
  obtain ⟨m, f, O, hm, hf, hxO, hO, he⟩ := hD.2 V x hx
  have hf0 := ((he x).mp hxO).2.1
  let q := f / t^m
  have hq := div_ne_zero hf0 (pow_ne_zero m hE.1)
  have hord (P : Prime X) : (ord P q : ℝ) + m * (D+E) P = ord P f + m * D P := by
    simp only [q, Finsupp.add_apply, hE.2, ord, Scheme.ord_div P.val hf0 (pow_ne_zero m hE.1),
      Scheme.ord_pow, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  refine ⟨m, q, O, hm, ?_, hxO, hO, fun y => ?_⟩
  · refine (unroundedSectionTest _ _ _ _ hq).mpr fun P hP => ?_
    rw [hord]
    exact (unroundedSectionTest _ _ _ _ hf0).mp hf P hP
  · rw [he y]
    constructor
    · rintro ⟨hy, _, A, hAy, hA⟩
      exact ⟨hy, hq, A, hAy, fun P hP => (hord P).trans (hA P hP)⟩
    · rintro ⟨hy, _, A, hAy, hA⟩
      exact ⟨hy, hf0, A, hAy, fun P hP => (hord P).symm.trans (hA P hP)⟩

theorem bigAmpleIndex (hD : RationalDiv D) (h : Big π D) :
    ∃ (m : ℕ) (B : Divisor X), 0 < m ∧ AmpleCartier π B ∧ B ≤ m • D := by
  obtain ⟨A, ⟨r, c, F, hF, hA⟩, hle⟩ := h
  let E := D-A
  let S := insert 1 (Finset.univ.image c ∪ E.support.image E)
  have hS : ∀ x ∈ S, 0 < x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hF i).1
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
      exact lt_of_le_of_ne (sub_nonneg.mpr (hle P)) (Finsupp.mem_support_iff.mp hP).symm
  obtain ⟨φ, hφpos, hφint⟩ := integerWeights S S hS
  have hone : 1 ∈ S := Finset.mem_insert_self ..
  obtain ⟨m, hm, hφ⟩ := positiveIndex φ (hφpos 1 hone) (hφint 1 hone)
  have hc (i : Fin (r+1)) : c i ∈ S := Finset.mem_insert_of_mem <|
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  choose n hn hn' using fun i => positiveIndex φ (hφpos _ (hc i)) (hφint _ (hc i))
  refine ⟨m, mapped φ A, hm, ?_, ?_⟩
  · rw [hA, map_sum]
    refine sumAmpleCartier _ _ (fun i => ?_) Finset.univ_nonempty
    rw [mappedCartier φ (hF i).2.1
      (show φ (c i) = ((n i : ℤ) : ℚ) by simpa using hn' i), natCast_zsmul]
    exact natAmpleCartier (hF i).2 (hn i)
  · rw [← mappedRational φ hD hφ, ← sub_nonneg, ← map_sub]
    intro P
    rw [Finsupp.zero_apply, mappedApply]
    change (0 : ℝ) ≤ (φ (E P) : ℝ)
    by_cases hP : P ∈ E.support
    · have hEP : E P ∈ S := Finset.mem_insert_of_mem <|
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP)
      exact_mod_cast (hφpos _ hEP).le
    · rw [Finsupp.notMem_support_iff.mp hP, map_zero]
      norm_num

theorem bigDecompositionProof [IsAlgClosed k] (hu : IsAffine U.S)
    (hq : QCartier D) (hb : Big π D) :
    ∃ A E : Divisor X, 0 ≤ A ∧ QCartier A ∧ Ample π A ∧
      0 ≤ E ∧ QCartier E ∧ QLin D (A+E) := by
  obtain ⟨m, B, hm, hB, hBl⟩ := bigAmpleIndex (ratOfQC hq) hb
  letI := hu
  let V : U.S.affineOpens := ⟨⊤, by exact isAffineOpen_top _⟩
  obtain ⟨n, f, O, hn, hf, hxO, _, hgen⟩ := hB.2 V (genericPoint X.S) trivial
  have hf0 := ((hgen _).mp hxO).2.1
  obtain ⟨P, hp⟩ := (principalExists f hf0).exists
  have hC := ampleAddPrincipal (natAmpleCartier hB hn) hp
  have hCpos : 0 ≤ n • B + P := by
    intro Q
    rw [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, hp.2 Q, add_comm]
    exact (unroundedSectionTest _ _ _ _ hf0).mp hf Q trivial
  let q := m*n
  let A := (q : ℝ)⁻¹ • (n • B + P)
  let F := (m : ℝ)⁻¹ • B
  let E := D - F
  have hqpos : 0 < q := Nat.mul_pos hm hn
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hqA : q • A = n • B + P := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hq0 _
  have hmF : m • F = B := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hm0 _
  have hqF : q • F = n • B := by
    rw [show q = n*m by exact mul_comm m n, mul_smul, hmF]
  refine ⟨A, E, smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hCpos,
    ⟨q, hqpos, hqA.symm ▸ hC.1⟩, ?_, ?_, hq.subDiv ⟨m, hm, hmF.symm ▸ hB.1⟩, ?_⟩
  · exact ⟨0, fun _ => (q : ℝ)⁻¹, fun _ => n • B + P, fun _ =>
      ⟨inv_pos.mpr (Nat.cast_pos.mpr hqpos), hC⟩, by simp [A]⟩
  · apply sub_nonneg.mpr
    have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    intro Q
    change ((m : ℝ)⁻¹ • B) Q ≤ D Q
    rw [Finsupp.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hpos]
    simpa only [Finsupp.smul_apply, nsmul_eq_mul] using hBl Q
  · have hadd : q • D - q • (A+E) = -P := by
      have hqE : q • E = q • D - n • B := by
        change q • (D-F) = _
        rw [smul_sub, hqF]
      rw [smul_add, hqE, hqA]
      abel
    refine ⟨q, hqpos, f⁻¹, ?_⟩
    rw [hadd]
    refine ⟨inv_ne_zero hf0, fun Q => ?_⟩
    rw [Finsupp.neg_apply, hp.2 Q]
    simp [ord, Scheme.ord_inv]

end BCHM.BPF
end
