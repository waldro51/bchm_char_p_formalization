module

public import BCHM.Numerical
public import BCHM.Session5.Rational
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp

/-! Finite rational decompositions of a translated nef slice. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session5
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D E : Divisor X}

theorem ratOfCanonical (h : IsCanonical D) : RationalDiv D := by
  obtain ⟨_, _, _, _, h⟩ := h
  intro P
  obtain ⟨z, hz, _⟩ := h P
  exact ⟨z, by simpa using hz⟩

theorem ratAdd (hd : RationalDiv D) (he : RationalDiv E) : RationalDiv (D + E) := by
  intro P
  obtain ⟨a, ha⟩ := hd P
  obtain ⟨b, hb⟩ := he P
  exact ⟨a+b, by rw [Finsupp.add_apply, ha, hb, Rat.cast_add]⟩

theorem ratOfQC (hd : QCartier D) : RationalDiv D := by
  obtain ⟨m, hm, hc⟩ := hd
  intro P
  obtain ⟨_, t, hi, _, he⟩ := hc P.val
  have hz := he P hi
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at hz
  refine ⟨(ord P t : ℚ) / m, ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast,
    eq_div_iff (by exact_mod_cast hm.ne'), mul_comm, hz]

theorem qcOfRat (hf : QFactorial X) (hd : RationalDiv D) : QCartier D := by
  choose r hr using hd
  let d := ∏ P ∈ D.support, (r P).den
  have hd' : 0 < d := Finset.prod_pos fun i _ => (r i).den_pos
  have hi : IntegralDiv (d • D) := by
    intro P
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    by_cases hP : P ∈ D.support
    · obtain ⟨m, hm⟩ := (show (r P).den ∣ d from Finset.dvd_prod_of_mem _ hP)
      refine ⟨m * (r P).num, ?_⟩
      have hp : ((r P).den : ℝ) ≠ 0 := by exact_mod_cast (r P).den_pos.ne'
      rw [hm, hr, Rat.cast_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      field_simp
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hP]⟩
  obtain ⟨n, hn, hc⟩ := hf _ hi
  exact ⟨n*d, Nat.mul_pos hn hd', by rwa [mul_smul]⟩

theorem ratDegree [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X) (hd : RationalDiv D)
    (C : Curve X) : ∃ q : ℚ, degree C D = q := by
  obtain ⟨m, hm, hc⟩ := qcOfRat hf hd
  obtain ⟨z, hz⟩ := integralDegree hx C _ hc
  rw [← Nat.cast_smul_eq_nsmul ℝ, degree_smul hx C (realCartierOfFactorial hf _)] at hz
  refine ⟨(z : ℚ) / m, ?_⟩
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_intCast,
    eq_div_iff (by exact_mod_cast hm.ne'), mul_comm, hz]

private theorem sumPositive {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    {M : Type*} [AddCommMonoid M] (g : ι → M) (hg : ∀ i, w i = 0 → g i = 0) :
    ∑ i : {i // 0 < w i}, g i = ∑ i, g i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) g]
  rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {i // ¬ 0 < w i} => g i)
    (fun i _ => hg i (le_antisymm (le_of_not_gt i.property) (hw i))), add_zero]

theorem positiveCombination {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} {x : V} (hx : x ∈ convexHull ℝ s) :
    ∃ (r : ℕ) (w : Fin (r+1) → ℝ) (z : Fin (r+1) → V),
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ s) ∧ ∑ i, w i • z i = x := by
  obtain ⟨ι, _, w, z, hw, hw1, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let I := {i // 0 < w i}
  have h1 : ∑ i : I, w i = 1 := (sumPositive w hw w (fun _ h => h)).trans hw1
  have hpos : 0 < Fintype.card I := by
    by_contra! h
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp at h1
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨r, fun i => w (e i), fun i => z (e i), fun i => (e i).property,
    (e.sum_comp (fun i : I => w i)).trans h1, fun i => hz _, ?_⟩
  exact (e.sum_comp (fun i : I => w i • z i)).trans
    ((sumPositive w hw (fun i => w i • z i) (fun i hi => by simp [hi])).trans he)

/-- Approximate inside the barycentric simplex, preserving every degree
inequality in a prescribed finite test and all its active equalities. -/
theorem testedHull [IsAlgClosed k] (hx : IsNormal X.S) (hf : QFactorial X)
    (H : Divisor X) (hH : RationalDiv H) (F : Finset (Divisor X))
    (hr : ∀ A ∈ F, RationalDiv A) (hD : D ∈ convexHull ℝ (F : Set (Divisor X)))
    (S : Finset (Curve X)) (ht : ∀ C ∈ S, 0 ≤ degree C (H + D)) :
    D ∈ convexHull ℝ {A | A ∈ convexHull ℝ (F : Set (Divisor X)) ∧ RationalDiv A ∧
      ∀ C ∈ S, 0 ≤ degree C (H + A)} := by
  obtain ⟨ι, _, w, z, hw, hw1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hD
  let T : (ι → ℝ) →ₗ[ℝ] Divisor X :=
    { toFun := fun c => ∑ i, c i • z i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, mul_smul] }
  let d (C : Curve X) (c : ι → ℝ) := degree C (H + T c)
  let P := {A | A ∈ convexHull ℝ (F : Set (Divisor X)) ∧ RationalDiv A ∧
      ∀ C ∈ S, 0 ≤ degree C (H + A)}
  suffices hh : w ∈ convexHull ℝ (T ⁻¹' P) by
    obtain ⟨J, _, a, b, ha, ha1, hb, he⟩ := mem_convexHull_iff_exists_fintype.mp hh
    refine mem_convexHull_of_exists_fintype a (T ∘ b) ha ha1 hb ?_
    change ∑ j, a j • T (b j) = T w
    rw [← he, map_sum]
    simp only [map_smul]
  apply rationalHull w (Finset.univ.image w ∪ S.image (fun C => d C w))
  intro f h1 hp hq
  let v (i : ι) := f (w i)
  have pos (t : ℝ) (h : t ∈ Finset.univ.image w ∪ S.image (fun C => d C w))
      (ht : 0 ≤ t) : 0 ≤ f t := by
    rcases ht.eq_or_lt with he | hl
    · rw [← he, map_zero]
    exact (hp t h hl).le
  have hR (i : ι) : RationalDiv (z i) := hr _ (hz i)
  refine ⟨mem_convexHull_of_exists_fintype v z
    (fun i => pos _ (Finset.mem_union_left _ (Finset.mem_image_of_mem w (Finset.mem_univ i))) (hw i))
    (by unfold v; rw [← map_sum, hw1, h1]) hz rfl, ?_, ?_⟩
  · intro Q
    choose q hq' using hq
    choose b hb using fun i => hR i Q
    refine ⟨∑ i, q i * b i, ?_⟩
    change (∑ i, f (w i) • z i) Q = _
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hq', hb,
      Rat.cast_sum, Rat.cast_mul]
  intro C hC
  have hc := realCartierOfFactorial hf
  have hd (c : ι → ℝ) : d C c = degree C H + ∑ i, c i * degree C (z i) := by
    have eq : d C c = degree C H + degree C (T c) := by
      simpa using linearDegree hx C H (T c) 1 (hc _) (hc _)
    rw [eq]
    change degree C H + degree C (∑ i, c i • z i) = _
    rw [degree_sum hx _ _ _ (fun i => hc _)]
    simp only [degree_smul hx C (hc _)]
  have hn := pos (d C w) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC)) (ht C hC)
  change 0 ≤ d C v
  obtain ⟨a, ha⟩ := ratDegree hx hf hH C
  choose b hb using fun i => ratDegree hx hf (hR i) C
  rw [hd, map_add, ha, linear_rat f h1, map_sum] at hn
  rw [hd, ha]
  have hh (i : ι) : f (w i * degree C (z i)) = v i * degree C (z i) := by
    rw [hb, mul_comm (w i), linear_rat_mul, mul_comm]
  simpa only [hh] using hn

end BCHM.Session5
