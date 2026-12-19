module

public import BCHM.Session2.WallNumbers
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform margin at the wall. Normalize nonzero classes by an
ample degree. On the compact subset where a prescribed divisor is
nonnegative the wall has a strictly positive minimum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallNumbers
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {m : ℕ} {F : Fan m} {i : Fin m} (A : Test F i X W)

theorem margin (D : Divisor X) (hD : ∀ α ∈ Cone A.π.f, α ≠ 0 →
    α A.H = 0 → α D < 0) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → Ample A.π.f (n • A.H - D) := by
  have hx := A.dlt.1.2.1.1
  let M := A.H
  obtain ⟨H,hH,_⟩ := effectiveAmple hx A.π.projective
  obtain ⟨hc,hh⟩ := compactBase hx _ A.π.projective H hH
  let S := {α ∈ Cone A.π.f | α H = 1} ∩ {α | 0 ≤ α D}
  have hs : IsCompact S := hc.inter_right (isClosed_le continuous_const (continuous_apply D))
  have hbound : ∃ N : ℕ, ∀ n : ℕ, N < n → ∀ α ∈ S, α D < (n : ℝ) * α M := by
    rcases S.eq_empty_or_nonempty with he | he
    · exact ⟨0,fun _ _ _ h => (Set.notMem_empty _ (he ▸ h)).elim⟩
    obtain ⟨β,hβ,hm⟩ := hs.exists_isMinOn he (continuous_apply M).continuousOn
    obtain ⟨γ,hγ,hd⟩ := hs.exists_isMaxOn he (continuous_apply D).continuousOn
    have hb : β ≠ 0 := by
      intro e
      have := hβ.1.2
      simp [e] at this
    have hp : 0 < β M := lt_of_le_of_ne (wallNonneg A hβ.1.1)
      (fun e => (hD β hβ.1.1 hb e.symm).not_ge hβ.2)
    obtain ⟨N,hN⟩ := exists_nat_gt (γ D / β M)
    refine ⟨N,fun n hn α hα => ?_⟩
    exact (hd hα).trans_lt (((div_lt_iff₀ hp).mp (hN.trans (Nat.cast_lt.mpr hn))).trans_le
      (mul_le_mul_of_nonneg_left (hm hα) (Nat.cast_nonneg _)))
  obtain ⟨N,hN⟩ := hbound
  refine ⟨N,fun n hn => (ampleConeCriterion _ A.π.projective hx _
    (realCartierOfFactorial A.factorial _)).mpr ?_⟩
  intro α hα hne
  change 0 < functional A hα ((n • M) - D)
  rw [map_sub,map_nsmul,nsmul_eq_mul,sub_pos]
  change α D < (n:ℝ) * α M
  by_cases hd : 0 ≤ α D
  · have hp := hh α hα hne
    have hv : (α H)⁻¹ • α ∈ S :=
      ⟨⟨cone_scale hα (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne'⟩,
        mul_nonneg (inv_nonneg.mpr hp.le) hd⟩
    have h := hN n hn _ hv
    simp only [Pi.smul_apply,smul_eq_mul] at h
    rw [mul_left_comm (n:ℝ)] at h
    exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hp)).mp h
  exact (lt_of_not_ge hd).trans_le (mul_nonneg (Nat.cast_nonneg _) (wallNonneg A hα))

theorem margins :
    ∃ n : ℕ, 0 < n ∧ Ample A.π.f (n • A.H - (A.K + ((∑ j, (A.E j).divisor) + A.B))) ∧
      Ample A.π.f (n • A.H - (A.E i.castSucc).divisor) := by
  obtain ⟨a,ha⟩ := margin A (A.K + ((∑ j, (A.E j).divisor) + A.B)) (by
    intro α hα hne hw
    have he := principal A hα A.adjoint
    rw [add_assoc A.K,map_add,map_smul,smul_eq_mul] at he
    have hpos := mul_pos (Rat.cast_pos.mpr A.positive : (0:ℝ) < A.κ)
      (nullPositive A hα hw hne).1
    change α (A.K + ((∑ j, (A.E j).divisor) + A.B)) + (A.κ:ℝ) * α A.L = 0 at he
    linarith only [he,hpos])
  obtain ⟨b,hb⟩ := margin A (A.E i.castSucc).divisor
    (fun _ hα hn hw => (nullPositive A hα hw hn).2)
  exact ⟨a+b+1,by omega,ha _ (by omega),hb _ (by omega)⟩

theorem scaleNef (n : ℕ) : Nef A.π.f (n • A.H) := by
  have hx := A.dlt.1.2.1.1
  have hr := realCartierOfFactorial A.factorial
  apply (nefCurveCriterion _ A.π.projective hx _ (hr _)).mpr
  intro C hC
  rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hx C (hr _)]
  exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ A.π.projective hx _ (hr _)).mp
    (wallNef A) C hC)

theorem floor : ((∑ j, (A.E j).divisor) + A.B) (A.E i.castSucc) = 1 := by
  rw [Finsupp.add_apply,A.smallB.2.1,add_zero,Finsupp.finsetSum_apply,
    Finset.sum_eq_single i.castSucc]
  · simp [Prime.divisor]
  · intro j _ hj
    simp [Prime.divisor,A.distinct.ne hj]
  · simp

end BCHM.Comparison.WallNumbers
end
