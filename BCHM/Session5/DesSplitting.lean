module

public import BCHM.Session5.DesGenerated
import BCHM.Session5.Rational
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rational decomposition of a real semiample presentation with a fixed rational total. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D E : Divisor X}

private lemma integerCoefficient (h : Cartier D) (P : Prime X) : ∃ z : ℤ, D P = z := by
  obtain ⟨_, t, hi, _, he⟩ := h P.val
  exact ⟨ord P t, he P hi⟩

private lemma qCoeffFixed (h : QCartier D) (P : Prime X) (f : ℝ →ₗ[ℚ] ℝ) (hf : f 1 = 1) :
    f (D P) = D P := by
  obtain ⟨m, hm, hc⟩ := h
  obtain ⟨z, hz⟩ := integerCoefficient hc P
  rw [Finsupp.smul_apply] at hz
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne')
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, hz]
  simpa using Session5.linear_rat f hf z

private lemma integerScale (h : Cartier D) (P : Prime X) (f : ℝ →ₗ[ℚ] ℝ) (x : ℝ) :
    f (x * D P) = f x * D P := by
  obtain ⟨z, hz⟩ := integerCoefficient h P
  rw [hz, mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]

private lemma freeHull {n : ℕ} (A : Fin n → Divisor X) (c : Fin n → ℝ)
    (hd : QCartier D) (he : 0 ≤ E) (hc : ∀ i, 0 ≤ c i ∧ Generated π (A i))
    (h : D - E = ∑ i, c i • A i) :
    c ∈ convexHull ℝ {z : Fin n → ℝ |
      (∀ i, ∃ q : ℚ, 0 ≤ q ∧ z i = q) ∧ 0 ≤ D - ∑ i, z i • A i} := by
  apply Session5.rationalHull c (Finset.univ.image c ∪ E.support.image E)
  intro f hf hp hr
  constructor
  · intro i
    obtain ⟨q, hq⟩ := hr i
    refine ⟨q, Rat.cast_nonneg (K := ℝ) |>.mp ?_, hq⟩
    rw [← hq]
    rcases (hc i).1.eq_or_lt with hi | hi
    · simp [← hi]
    exact (hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem c (Finset.mem_univ i))) hi).le
  intro P
  have hpos : 0 ≤ f (E P) := by
    rcases (show 0 ≤ E P from he P).eq_or_lt with hp' | hp'
    · simp [← hp']
    exact (hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem E
      (Finsupp.mem_support_iff.mpr hp'.ne'))) hp').le
  have hp' := congrArg (fun B : Divisor X => B P) h
  simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at hp' ⊢
  rw [← sub_sub_cancel (D P) (E P), hp', map_sub, map_sum, qCoeffFixed hd P f hf] at hpos
  convert hpos using 2
  exact Finset.sum_congr rfl fun j _ => (integerScale (hc j).2.1 P f (c j)).symm

private lemma generatedRat (hd : Generated π D) {q : ℚ} (hq : 0 ≤ q)
    {m : ℕ} (hm : q.den ∣ m) : Generated π (m • ((q : ℝ) • D)) := by
  obtain ⟨r, rfl⟩ := hm
  have he : ((q.den * r : ℕ) : ℝ) * q = ((r * q.num.toNat : ℕ) : ℝ) := by
    have hp : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hn : (q.num.toNat : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
    rw [Rat.cast_def, Nat.cast_mul, Nat.cast_mul, hn]
    field_simp
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul, he, Nat.cast_smul_eq_nsmul]
  exact generatedNat hd _

private lemma barycentre {n : ℕ} {ι : Type} [Fintype ι] (A : Fin n → Divisor X)
    (w : ι → ℝ) (z : ι → Fin n → ℝ) (c : Fin n → ℝ)
    (hw : ∑ i, w i = 1) (hz : ∑ i, w i • z i = c) (h : D - E = ∑ j, c j • A j)
    (m : ℕ) : m • E = ∑ i, w i • (m • (D - ∑ j, z i j • A j)) := by
  simp only [smul_comm (w _) m, ← Finset.smul_sum]
  congr 1
  simp only [smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
  rw [Finset.sum_comm, ← sub_sub_cancel D E, h]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrFun hz j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  simp only [← mul_smul, ← Finset.sum_smul, hj]

lemma existsFreeFamily (hn : IsNormal X.S) (hd : QCartier D) (hp : 0 ≤ E)
    (hs : Semiample π (D - E)) (r : ℕ) (hr : 0 < r) :
    ∃ m : ℕ, r ∣ m ∧ ∃ (n : ℕ) (c : Fin n → ℝ) (R : Fin n → Divisor X), 0 < m ∧
      ∑ i, c i = 1 ∧ (∀ i, 0 ≤ c i ∧ 0 ≤ R i ∧ Cartier (R i) ∧ Generated π (m • D - R i)) ∧
      m • E = ∑ i, c i • R i := by
  obtain ⟨n, c, A, hc, h⟩ := generatedPresentation hn hs
  obtain ⟨ι, _, w, z, hw, hw1, hz, hsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp (freeHull A c hd hp hc h)
  choose q hq heq using fun i j => (hz i).1 j
  obtain ⟨d, hd, hD⟩ := hd
  let b := ∏ i, ∏ j, (q i j).den
  let m := r * b * d
  have hb : 0 < b :=
    Finset.prod_pos (fun i _ => Finset.prod_pos fun j _ => (q i j).den_pos)
  have hm : 0 < m := Nat.mul_pos (Nat.mul_pos hr hb) hd
  have hdiv (i : ι) (j : Fin n) : (q i j).den ∣ m := by
    have hj := Finset.dvd_prod_of_mem (fun j => (q i j).den) (Finset.mem_univ j)
    have hi := Finset.dvd_prod_of_mem (fun i => ∏ j, (q i j).den) (Finset.mem_univ i)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hj.trans hi) r) d
  have hcart : Cartier (m • D) := by
    rw [show m = r * b * d from rfl, mul_smul]
    exact cartierNat hD _
  let R := fun i => m • (D - ∑ j, z i j • A j)
  have hR (i : ι) : Generated π (m • D - R i) := by
    unfold R
    rw [← smul_sub, sub_sub_cancel, Finset.smul_sum]
    apply generatedSum
    intro j
    rw [heq i j]
    exact generatedRat (hc j).2 (hq i j) (hdiv i j)
  let e := (Fintype.equivFin ι).symm
  refine ⟨m, dvd_mul_of_dvd_left (dvd_mul_right _ _) _, _, w ∘ e, R ∘ e, hm,
    (e.sum_comp w).trans hw1, fun i => ⟨hw _, nsmul_nonneg (hz (e i)).2 m, ?_, hR _⟩,
    (barycentre A w z c hw1 hsum h m).trans (e.sum_comp (fun i => w i • R i)).symm⟩
  change Cartier (R (e i))
  simpa only [← sub_eq_add_neg, sub_sub_cancel] using
    Session1.cartier_add hcart (Session1.cartier_neg (hR (e i)).1)

end BCHM.NV
end
end
