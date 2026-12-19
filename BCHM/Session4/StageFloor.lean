module

public import BCHM.Types.BasePointFree
import BCHM.Dilution
import BCHM.Numerical
import BCHM.Session4.StageEquivalence
import BCHM.Session4.DirAmple
import BCHM.Session1.SystemsTwists
import BCHM.Session5.AmpleSums
import BCHM.Session5.Relative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.BPF
open Session1 Session5 Bounded
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {D E : Divisor X}

private theorem ratNeg (h : RationalDiv D) : RationalDiv (-D) := by
  intro P
  obtain ⟨q,hq⟩ := h P
  refine ⟨-q, ?_⟩
  rw [Finsupp.neg_apply, hq, Rat.cast_neg]

private theorem ratSmul (r : ℚ) (h : RationalDiv D) : RationalDiv ((r : ℝ) • D) := by
  intro P
  obtain ⟨q,hq⟩ := h P
  refine ⟨r*q, ?_⟩
  rw [Finsupp.smul_apply, smul_eq_mul, hq, Rat.cast_mul]

private theorem realOfIndex (h : QCartier D) : RCartier D := by
  obtain ⟨m, hm, hd⟩ := h
  have h' := realSmul (realCartier hd) (m : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')] at h'

private theorem nefOfAmpleLocal [IsAlgClosed k] (hn : IsNormal X.S)
    (hp : ProjectiveOver π) (ha : Ample π D) : Nef π D := by
  have hr := ampleReal ha
  refine (nefCurveCriterion π hp hn D hr).mpr fun C hC => ?_
  have hval : 0 ≤ C.cls D := by
    by_cases hz : C.cls = 0
    · simp [hz]
    exact ((ampleConeCriterion π hp hn _ hr).mp ha C.cls (curve_mem hC) hz).le
  simpa [Curve.cls,hr] using hval

theorem negativeFloorBoundaryProof [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : QFactorial X) (hc : Contraction π) {K Δ : Divisor X}
    (h : Dlt K Δ) (hq : RationalDiv Δ) (ha : Ample π (-(K+Δ))) :
    ∃ (B H : Divisor X) (ε β t : ℚ), 0 < ε ∧ 0 < β ∧ 0 < t ∧
      QCartier H ∧ Ample π H ∧ 0 ≤ H ∧ RationalDiv B ∧
      Δ + (β : ℝ) • H ≤ B ∧ Dlt K B ∧ Floor B = Floor Δ ∧
      Dlt K (B + (t : ℝ) • H) ∧ Floor (B + (t : ℝ) • H) = Floor Δ ∧
      QRel π (K+B) (-(ε : ℝ) • Floor Δ) ∧ Nef π (K+B+(t : ℝ) • H) := by
  have hn := h.1.2.1.1
  have hK := ratOfCanonical h.1.2.1.2.1
  have hD := ratAdd hK hq
  have hF : QCartier (Floor Δ) := by
    apply hx
    intro P
    simp only [Floor, Finsupp.mapRange_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨η,hη,hopen⟩ := ampleOpen π hc.1 hn _ _ ha (realOfIndex hF)
  obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn (show (0 : ℝ) < η/2 by positivity)
  let A := -(K+Δ) + (-(ε : ℝ)) • Floor Δ
  have hA : Ample π A := by
    apply hopen
    rw [abs_neg, abs_of_pos hε]
    linarith
  have hA2 : Ample π (-(K+Δ) + (-2*(ε : ℝ)) • Floor Δ) := by
    apply hopen
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le)]
    linarith
  have hArat : RationalDiv A := by
    refine ratAdd (ratNeg hD) ?_
    simpa only [Rat.cast_neg] using ratSmul (-ε) (ratOfQC hF)
  obtain ⟨m,hm,hAm⟩ := ampleMultiple hArat hA
  obtain ⟨n,hn',hAn⟩ := Directed.ample_multiple hn _ hAm
  have hAsemi : SemiampleQ π A := ⟨n*m,Nat.mul_pos hn' hm,by rwa [mul_smul]⟩
  obtain ⟨G,hG,hGA,hGr,_,hfamily⟩ := Dilution.dltPerturbation hp π hc.1 K Δ A h
    (Directed.semiample_of_ample hn _ hA) 2 (by norm_num)
  have hGrat := hGr hAsemi
  have hGq := qcOfRat hx hGrat
  let B := Δ+G
  have hB := ratAdd hq hGrat
  have h1 := hfamily 1 (by norm_num) (by norm_num)
  have h2 := hfamily 2 (by norm_num) (by norm_num)
  have heq : B + ((1 : ℚ) : ℝ) • G = Δ + (2 : ℝ) • G := by
    simp only [Rat.cast_one, one_smul, two_smul, B, add_assoc]
  refine ⟨B,G,ε,1,1,by exact_mod_cast hε,one_pos,one_pos,hGq,
    ampleOfRealEquivalent hn hc.1 (realOfIndex hGq) hA hGA,
    hG,hB,by simp [B],by simpa [B] using h1.1,?_,?_,?_,?_,?_⟩
  · ext P
    have h1P : B P = 1 ↔ Δ P = 1 := by simpa [B] using h1.2.2 P
    simp only [Floor,Finsupp.mapRange_apply,h1P]
  · exact heq.symm ▸ h2.1
  · rw [heq]
    ext P
    simp only [Floor,Finsupp.mapRange_apply,h2.2.2 P]
  · apply qRelOfReal (ratAdd hK hB)
    · simpa only [neg_smul,Rat.cast_neg] using ratSmul (-ε) (ratOfQC hF)
    · apply hGA.congrDiff
      simp only [A,neg_smul]
      abel
  · rw [show K+B+((1 : ℚ) : ℝ) • G =
      K+Δ+(2 : ℝ) • G by simpa only [add_assoc] using congrArg (K + ·) heq]
    apply nefOfAmpleLocal hn hc.1
    refine ampleOfRealEquivalent hn hc.1 ?_ hA2 ?_
    · have hR : RationalDiv (K+Δ+(2 : ℝ) • G) :=
        ratAdd hD (by simpa using ratSmul (2 : ℚ) hGrat)
      exact realOfIndex (qcOfRat hx hR)
    · apply (hGA.smul 2).congrDiff
      have hTwo : (2 : ℝ) • A = -(2 : ℝ) • (K+Δ) + (-2*(ε : ℝ)) • Floor Δ := by
        simp only [A, smul_add, smul_neg, smul_smul, neg_mul, neg_smul]
        abel
      rw [hTwo]
      simp only [neg_smul, two_smul]
      abel

end BCHM.BPF
end
