module

public import BCHM.Session5.Vertices
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational ample summands and coefficient boxes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {K B G : Divisor X}

/-- Finitely many sign conditions enforce a prescribed relative error.
The intervals are cut out by rational endpoints on each side. -/
private theorem relativeBounds (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : Finset ℝ, ∀ f : ℝ →ₗ[ℚ] ℝ, f 1 = 1 → (∀ x ∈ T, 0 < x → 0 < f x) →
      ∀ x ∈ S, |f x - x| ≤ δ * |x| := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, fun _ _ _ _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert x S _ ih =>
    obtain ⟨T, ht⟩ := ih
    by_cases hx : x = 0
    · refine ⟨T, fun f hf hp y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp [hx]
      exact ht f hf hp y hy
    have hpos := mul_pos hδ (abs_pos.mpr hx)
    obtain ⟨a, ha, hax⟩ := exists_rat_btwn (sub_lt_self x hpos)
    obtain ⟨b, hbx, hb⟩ := exists_rat_btwn (lt_add_of_pos_right x hpos)
    refine ⟨insert (x-a) (insert (b-x) T), fun f hf hp y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have h₁ := hp _ (Finset.mem_insert_self _ _) (sub_pos.mpr hax)
      have h₂ := hp _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (sub_pos.mpr hbx)
      rw [map_sub, linear_rat f hf] at h₁ h₂
      rw [abs_le]
      constructor <;> linarith
    exact ht f hf (fun t h => hp t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))) y hy

theorem scaleAmple {A : Divisor X} (ha : Ample π A) {t : ℝ} (ht : 0 < t) :
    Ample π (t • A) := by
  obtain ⟨r, c, D, h, rfl⟩ := ha
  exact ⟨r, fun i => t * c i, D, fun i => ⟨mul_pos ht (h i).1, (h i).2⟩,
    by simp only [Finset.smul_sum, mul_smul]⟩

theorem reserveAmple (hb : Big π B) (he : 0 ≤ B) :
    ∃ A, Ample π A ∧ RationalDiv A ∧ A ≤ B := by
  obtain ⟨H, ⟨r, c, D, hc, eq⟩, hle⟩ := hb
  obtain ⟨T, ht⟩ := relativeBounds (H.support.image H) 1 one_pos
  let S := T ∪ Finset.univ.image c
  let s : Set (Fin (r+1) → ℝ) := {d | (∀ i, 0 < d i) ∧
    RationalDiv (∑ i, d i • D i) ∧ (∑ i, d i • D i) ≤ (2:ℝ) • B}
  have h : c ∈ convexHull ℝ s := by
    apply rationalHull c S
    intro f hf hp hr
    have hrat (i) (Q : Prime X) : ∃ q : ℚ, D i Q = q :=
      ratOfQC (D := D i) ⟨1, one_pos, by simpa using (hc i).2.1⟩ Q
    refine ⟨fun i => hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem c
      (Finset.mem_univ i))) (hc i).1, ?_, ?_⟩
    · intro Q
      choose a ha using hr
      choose b hd using fun i => hrat i Q
      exact ⟨∑ i, a i * b i, by simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, ha, hd, Rat.cast_sum, Rat.cast_mul]⟩
    intro Q
    have hq : f (H Q) = (∑ i, f (c i) • D i) Q := by
      rw [eq]
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      obtain ⟨q, hq⟩ := hrat i Q
      rw [hq, mul_comm (c i), linear_rat_mul, mul_comm]
    rw [← hq, Finsupp.smul_apply, smul_eq_mul]
    by_cases hm : Q ∈ H.support
    · have hu := (abs_le.mp (ht f hf (fun x hx => hp x (Finset.mem_union_left _ hx)) _
        (Finset.mem_image_of_mem H hm))).2
      rcases le_total 0 (H Q) with h | h
      · rw [abs_of_nonneg h] at hu
        linarith [show H Q ≤ B Q from hle Q]
      · rw [abs_of_nonpos h] at hu
        linarith [show 0 ≤ B Q from he Q]
    · rw [Finsupp.notMem_support_iff.mp hm, map_zero]
      exact mul_nonneg (by norm_num) (he Q)
  obtain ⟨d, hd, hr, hle'⟩ := convexHull_nonempty_iff.mp ⟨c, h⟩
  let A := ∑ i, d i • D i
  have ha : Ample π A := ⟨r, d, D, fun i => ⟨hd i, (hc i).2⟩, rfl⟩
  refine ⟨(1/2:ℝ) • A, scaleAmple ha (by norm_num), ?_, ?_⟩
  · intro P
    obtain ⟨q, hq⟩ := hr P
    exact ⟨(1/2:ℚ)*q, by rw [Finsupp.smul_apply, smul_eq_mul, show A P = q from hq]; norm_num⟩
  · intro P
    have hp : A P ≤ 2 * B P := hle' P
    rw [Finsupp.smul_apply, smul_eq_mul]
    linarith

/-- Work on the finite support. The rational divisors obtained by
approximating the coordinates stay inside the closed coefficient box. -/
theorem boxHull (he : 0 ≤ G) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (Divisor X), G ∈ convexHull ℝ (F : Set (Divisor X)) ∧
      (∀ E ∈ F, RationalDiv E) ∧
      ∀ E ∈ convexHull ℝ (F : Set (Divisor X)),
        G - ε • G ≤ E ∧ E ≤ G + ε • G := by
  let d (i : G.support) := G i
  let T (v : G.support → ℝ) : Divisor X := Finsupp.indicator G.support fun i h => v ⟨i, h⟩
  let P := {v | RationalDiv (T v) ∧ T v ∈ Set.Icc (G - ε • G) (G + ε • G)}
  obtain ⟨S, hs⟩ := relativeBounds (G.support.image G) ε hε
  have h : d ∈ convexHull ℝ P := by
    apply rationalHull d S
    intro f hf hp hq
    let v := fun i => f (d i)
    have hv (Q : Prime X) : T v Q = f (G Q) := by
      by_cases hQ : Q ∈ G.support
      · exact Finsupp.indicator_of_mem hQ _
      · simp only [T, Finsupp.indicator_of_notMem hQ, Finsupp.notMem_support_iff.mp hQ, map_zero]
    have hle (Q : Prime X) : |f (G Q) - G Q| ≤ ε * G Q := by
      by_cases hQ : Q ∈ G.support
      · simpa only [abs_of_nonneg (show 0 ≤ G Q from he Q)] using
          hs f hf hp _ (Finset.mem_image_of_mem G hQ)
      simp [Finsupp.notMem_support_iff.mp hQ]
    change RationalDiv (T v) ∧ T v ∈ Set.Icc _ _
    refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_⟩
    · rw [hv]
      by_cases hQ : Q ∈ G.support
      · exact hq ⟨Q, hQ⟩
      exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hQ]⟩
    · rw [hv, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      linarith [(abs_le.mp (hle Q)).1]
    · rw [hv, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      linarith [(abs_le.mp (hle Q)).2]
  obtain ⟨r, w, z, hw, hw1, hz, heq⟩ := positiveCombination h
  let F := Finset.univ.image (T ∘ z)
  have hF : ∀ E ∈ F, RationalDiv E ∧ E ∈ Set.Icc (G - ε • G) (G + ε • G) := by
    intro E hE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    exact hz i
  refine ⟨F, ?_, fun E hE => (hF E hE).1,
    fun _ hE => convexHull_min (fun E h => (hF E h).2) (convex_Icc _ _) hE⟩
  apply mem_convexHull_of_exists_fintype w (T ∘ z) (fun i => (hw i).le) hw1
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))
  ext Q
  by_cases hQ : Q ∈ G.support
  · have h' := congrFun heq ⟨Q, hQ⟩
    simpa only [Function.comp_apply, T, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.indicator_of_mem hQ, Finset.sum_apply, Pi.smul_apply, d] using h'
  simp [Function.comp_apply, T, Finsupp.indicator_of_notMem hQ, Finsupp.notMem_support_iff.mp hQ]

theorem kltDown (hf : QFactorial X) (h : KltPair K B) (he : 0 ≤ G) (hle : G ≤ B) :
    KltPair K G := by
  refine ⟨⟨h.1.1, h.1.2.1, realCartierOfFactorial hf _⟩, he, ?_⟩
  intro T ht a
  obtain ⟨L, hl, hl', hc⟩ := h.2.2 T ht a
  obtain ⟨D, hd, _⟩ := pullbackExists h.1.1 ht a (K+G) (realCartierOfFactorial hf _)
  refine ⟨L, hl, hl', fun P => ?_⟩
  obtain ⟨d, hd', hlt⟩ := hc P
  have hh := (hd'.add_smul (hd P) (-1)).nonneg h.1.1
    (by rw [neg_one_smul, ← sub_eq_add_neg, sub_nonneg]; exact add_le_add le_rfl hle)
  exact ⟨D P, hd P, lt_of_le_of_lt (by linarith) hlt⟩

end BCHM.Session5
