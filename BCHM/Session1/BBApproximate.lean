module

public import BCHM.Session1.BBVeryAmple
public import BCHM.Session1.BBDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximation of an ample real class by very ample Cartier systems
with simultaneous lower bounds on the degrees of all curves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB
open Session1
variable {k : Type u} [Field k] {X Y : Variety k} {A D : Divisor X} {π : X.S ⟶ Y.S}

private theorem sumPower {ι : Type*} (hp : IsHProjective X.toSpec)
    (D : ι → Divisor X) (hd : ∀ i, WithAffinePower (D i))
    (s : Finset ι) (hs : s.Nonempty) : WithAffinePower (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    by_cases h : s.Nonempty
    · exact WithAffinePower.add hp (hd i) (ih h)
    simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hd i

variable [IsAlgClosed k] (hx : IsNormal X.S)

include hx in
theorem positiveCartier (hy : IsIso Y.toSpec) (ha : AmpleCartier π A) (C : Curve X) :
    0 < degree C A := by
  obtain ⟨E, hE⟩ := restrictCartier_exists hx C.f ha.1
  have hv : C.Vertical π := fun _ _ => Y.toSpec.homeomorph.injective (Subsingleton.elim _ _)
  rw [(degreeRestriction C A (realCartier ha.1) hx).2 E
    ⟨1, fun _ => 1, fun _ => A, fun _ => E, fun _ => hE, by simp, by simp⟩]
  exact ampleCurveTotal hx ha hv hE

include hx in
private theorem positiveSum (C : Curve X) {n : ℕ} (r : Fin n → ℝ)
    (M : Fin n → Divisor X) (hm : ∀ i, Cartier (M i)) :
    degree C (∑ i, r i • M i) = ∑ i, r i * degree C (M i) := by
  rw [degree_sum hx C _ _ (fun i => realSmul (realCartier (hm i)) _)]
  exact Finset.sum_congr rfl fun i _ => degree_smul hx C (realCartier (hm i)) _

include hx in
theorem positiveAmple (ha : AbsAmple A) (C : Curve X) : 0 < degree C A := by
  obtain ⟨Y, π, hy, _, n, r, M, h, he⟩ := ha
  rw [he, positiveSum hx C r M (fun i => (h i).2.1)]
  exact Finset.sum_pos (fun i _ => mul_pos (h i).1 (positiveCartier hx hy (h i).2 C))
    Finset.univ_nonempty

include hx in
/-- Round each coefficient upwards after scaling. This controls the degree
on the selected curve from above and all degrees from below. -/
theorem approximateAmple (hp : IsHProjective X.toSpec) (ha : AbsAmple A) (C : Curve X)
    (a b : ℝ) (ha0 : 0 ≤ a) (hb : a * degree C A < b) :
    ∃ (G : Divisor X) (t : ℝ), NV.VeryAmple G ∧ 0 < t ∧ a * degree C G < t * b ∧
      ∀ R : Curve X, t * degree R A ≤ degree R G := by
  obtain ⟨Y, π, hy, _, n, r, M, h, he⟩ := ha
  have hc (i) := (h i).2.1
  have hpos (i) (R : Curve X) := positiveCartier hx hy (h i).2 R
  have hA (R : Curve X) : degree R A = ∑ i, r i * degree R (M i) := by
    rw [he, positiveSum hx R _ _ hc]
  let e := ∑ i, degree C (M i)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (a * e / (b - a * degree C A)))
  have hmp : 0 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hg := (div_lt_iff₀ (sub_pos.mpr hb)).mp ((le_max_right _ _).trans_lt hm)
  let c := fun i => ⌈m * r i⌉₊
  have hcp (i) : 0 < c i := Nat.ceil_pos.mpr (mul_pos hmp (h i).1)
  let B := ∑ i, c i • M i
  have hB : WithAffinePower B :=
    sumPower hp _ (fun i => (affinePower hy (h i).2).power (hcp i)) _ Finset.univ_nonempty
  have hreal : RCartier B := by
    refine realSum _ _ (fun i => ?_)
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realSmul (realCartier (hc i)) _
  have hdeg (R : Curve X) : degree R B = ∑ i, (c i : ℝ) * degree R (M i) := by
    have eq : B = ∑ i, (c i : ℝ) • M i := by simp [B, Nat.cast_smul_eq_nsmul]
    rw [eq, positiveSum hx R _ _ hc]
  have hlo (R : Curve X) : m * degree R A ≤ degree R B := by
    rw [hA, hdeg, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hpos i R).le
  have hhi : degree C B ≤ m * degree C A + e := by
    rw [hA, hdeg, Finset.mul_sum, show e = ∑ i, degree C (M i) from rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (mul_pos hmp (h i).1).le).le (hpos i C).le
  have hlt : a * degree C B < m * b := by
    linarith only [hg, mul_le_mul_of_nonneg_left hhi ha0]
  obtain ⟨l, hl, hv⟩ := veryAmplePower hx hp hB
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have he' (R : Curve X) : degree R (l • B) = (l : ℝ) * degree R B := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul hx R hreal]
  refine ⟨_, l * (m : ℝ), hv, mul_pos hl' hmp, ?_, fun R => ?_⟩
  · rw [he', mul_left_comm a, mul_assoc (l : ℝ)]
    exact mul_lt_mul_of_pos_left hlt hl'
  · rw [he', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlo R) hl'.le

/-- A uniform positive gap above a bound on a finite set of values. -/
theorem finiteGap {ι : Type*} (f : ι → ℝ) (s : Set ι) (hs : s.Finite) (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, b < f i → b+δ ≤ f i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases hi : b < f i
    · refine ⟨min δ (f i - b), lt_min hδ (sub_pos.mpr hi), fun j hj hj' => ?_⟩
      rcases hj with rfl | hj
      · linarith [min_le_right δ (f j - b)]
      exact le_trans (add_le_add_right (min_le_left _ _) _) (h j hj hj')
    · refine ⟨δ,hδ,fun j hj hj' => ?_⟩
      rcases hj with rfl | hj
      · exact (hi hj').elim
      exact h j hj hj'

end BCHM.BB
