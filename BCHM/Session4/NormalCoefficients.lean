module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring

/-! The coefficients, numbered from the leading term, are homogeneous of
their respective weights. At a unit root some positive weight is a unit. -/
@[expose] public noncomputable section
open Polynomial IsLocalRing
universe u
namespace BCHM.BPF.NormalCoefficients
variable {R S : Type u} [CommRing R] [CommRing S]

def weight (d : ℕ) (P : R[X]) : R :=
  if d ≤ P.natDegree then P.coeff (P.natDegree - d) else 0

theorem weight_map (f : R →+* S) [Nontrivial S] {P : R[X]} (hP : P.Monic) (d : ℕ) :
    weight d (P.map f) = f (weight d P) := by
  simp only [weight,hP.natDegree_map,coeff_map]
  split <;> simp

theorem weight_scale (a : R) (P : R[X]) (d : ℕ) :
    weight d (P.scaleRoots a) = a^d * weight d P := by
  rw [weight,weight,natDegree_scaleRoots]
  split
  · rename_i h
    rw [coeff_scaleRoots,Nat.sub_sub_self h,mul_comm]
  · rw [mul_zero]

theorem unitWeight [Algebra R S] [IsLocalRing S]
    (P : R[X]) (hP : P.Monic) (x : S) (hu : IsUnit x) (hx : aeval x P = 0) :
    ∃ d : ℕ, 0 < d ∧ IsUnit (algebraMap R S (weight d P)) := by
  by_contra! hn
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hP.coeff_natDegree,one_smul] at hx
  have hmem : ∑ i ∈ Finset.range P.natDegree, P.coeff i • x^i ∈ maximalIdeal S := by
    apply Ideal.sum_mem
    intro i hi
    have hlt := Finset.mem_range.mp hi
    have h := hn (P.natDegree-i) (Nat.sub_pos_of_lt hlt)
    rw [weight,if_pos (Nat.sub_le _ _),Nat.sub_sub_self hlt.le] at h
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (show algebraMap R S (P.coeff i) ∈ maximalIdeal S by
      rwa [mem_maximalIdeal,mem_nonunits_iff])
  rw [eq_neg_of_add_eq_zero_left hx,Ideal.neg_mem_iff,mem_maximalIdeal,
    mem_nonunits_iff] at hmem
  exact hmem (hu.pow _)

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

theorem homogeneous (a : K) (ha : a ≠ 0) {s : L} (hs : IsIntegral K s) (d n : ℕ) :
    weight d (minpoly K (algebraMap K L a ^ n * s)) =
      a^(n*d) * weight d (minpoly K s) := by
  rw [← map_pow,← Algebra.smul_def,IsIntegrallyClosed.minpoly_smul (pow_ne_zero n ha) hs,
    weight_scale,pow_mul]

theorem fractionWeight [IsDomain R] [IsIntegrallyClosed R] [IsDomain S]
    [Algebra R S] [Algebra R K] [IsFractionRing R K] [Algebra R L] [Algebra S L]
    [IsScalarTower R S L] [IsScalarTower R K L] {s : S} (hs : IsIntegral R s) (d : ℕ) :
    weight d (minpoly K (algebraMap S L s)) =
      algebraMap R K (weight d (minpoly R s)) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hs,weight_map _ (minpoly.monic hs)]

end BCHM.BPF.NormalCoefficients
end
