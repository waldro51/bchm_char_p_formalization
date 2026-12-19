module

public import BCHM.Session1.LayerRank
public import BCHM.Session1.MultiGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rank of a single conormal layer to first order in the twisting
degree. A bracketed translate has the same limit after division by the
twisting degree. -/
@[expose] public noncomputable section
open Module Submodule Filter
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss
variable {k R K : Type u} [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  {A U V W Y Z : Submodule k R} {p : R →ₐ[k] K} {d : ℕ}

/-- Clearing a finite list of local functions with a denominator
that is a unit at the chosen point. -/
def Clears (p : R →ₐ[k] K) (A : Submodule k R) : Prop :=
  ∀ {s : ℕ} (x : Fin s → R), ∃ (c : ℕ) (t : R),
    t ∈ A^c ∧ p t ≠ 0 ∧ ∀ i, t*x i ∈ A^c

lemma image_translate {t : R} (ht : p t ≠ 0) (U : Submodule k R) :
    imageRank p (U.map (LinearMap.mulLeft k t)) = imageRank p U := by
  let f := LinearMap.mulLeft k (p t)
  have he : p.toLinearMap.comp (LinearMap.mulLeft k t) = f.comp p.toLinearMap := by
    ext x
    exact map_mul p t x
  unfold imageRank
  rw [← Submodule.map_comp,he,Submodule.map_comp]
  exact (Submodule.equivMapOfInjective f (fun _ _ h => mul_left_cancel₀ ht h)
    (U.map p.toLinearMap)).finrank_eq.symm

lemma Clears.shift (ha : Clears p A) (hz : Z.FG)
    (b : Fin d → R) (hb : ∀ z ∈ Z, z ∈ span R (Set.range b)) :
    ∃ c : ℕ, ∀ m ≥ c, ∃ V : Submodule k R, V ≤ A^m ∧
      V*Z ≤ A^m * span k (Set.range b) ∧ imageRank p V = imageRank p (A^(m-c)) := by
  obtain ⟨s,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hz
  have he (j : Fin s) : ∃ x : Fin d → R, ∑ i, x i * b i = g j :=
    (mem_span_range_iff_exists_fun R).mp (hb _ (by
      rw [← hg]; exact subset_span (Set.mem_range_self j)))
  choose x hx using he
  let e := Fintype.equivFin (Fin s × Fin d)
  obtain ⟨c,t,ht,ht',h⟩ := ha (fun i => x (e.symm i).1 (e.symm i).2)
  have hf (j i) : t*x j i ∈ A^c := by simpa using h (e (j,i))
  refine ⟨c,fun m hm => ⟨_,?_,?_,image_translate ht' _⟩⟩
  · rintro _ ⟨a,ha,rfl⟩
    have h' := mul_mem_mul ht ha
    rw [← pow_add,Nat.add_sub_of_le hm] at h'
    exact h'
  rw [Submodule.mul_le]
  rintro _ ⟨a,ha,rfl⟩ z hz'
  rw [← hg] at hz'
  induction hz' using span_induction with
  | zero => simp
  | add z y _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul c z _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁
  | mem z h₁ =>
    obtain ⟨j,rfl⟩ := h₁
    rw [← hx j,Finset.mul_sum]
    apply Submodule.sum_mem
    intro i _
    have h' := mul_mem_mul (hf j i) ha
    rw [← pow_add,Nat.add_sub_of_le hm] at h'
    change t*a*(x j i*b i) ∈ _
    rw [← mul_assoc,mul_right_comm t]
    exact mul_mem_mul h' (subset_span (Set.mem_range_self i))

def gap (A Z Y : Submodule k R) (m : ℕ) : ℝ :=
  (finrank k (A^m*Z : Submodule k R) : ℝ) - finrank k (A^m*Y : Submodule k R)

theorem layer_limit (ha : A.FG) (h : Clears p A) (hz : Z.FG) (hy : Y ≤ Z)
    (b : Fin d → R) (hb : ∀ i, b i ∈ Z) (hsp : ∀ z ∈ Z, z ∈ span R (Set.range b))
    (hi : ∀ m : ℕ, ∀ c : Fin d → R, ∑ i, c i*b i ∈ A^m*Y → ∀ i, p (c i) = 0)
    (hk : ∀ᶠ m : ℕ in atTop, vanish p (A^m) * Z ≤ A^m*Y)
    {v : ℝ} (hv : Tendsto (fun m : ℕ => (imageRank p (A^m) : ℝ) / m) atTop (𝓝 v)) :
    Tendsto (fun m : ℕ => gap A Z Y m / m) atTop (𝓝 (d*v)) := by
  obtain ⟨c,hc⟩ := h.shift hz b hsp
  have hs : Tendsto (fun m : ℕ => (imageRank p (A^(m-c)) : ℝ) / m) atTop (𝓝 v) := by
    simpa only [pow_one] using growth_translate
      (f := fun m => (imageRank p (A^m) : ℝ)) (n := 1) (by simpa only [pow_one] using hv) c
  have hlo := hv.const_mul (d:ℝ)
  have hhi := hlo.add ((hv.sub hs).const_mul (finrank k Z : ℝ))
  rw [sub_self,mul_zero,add_zero] at hhi
  refine hlo.squeeze' hhi ?_ ?_
  · filter_upwards with m
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold gap
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast lower p (ha.pow m) hz hy b hb (hi m)
  filter_upwards [eventually_ge_atTop c,hk] with m hm hmk
  obtain ⟨V,hv',hV,hr⟩ := hc m hm
  have hu := upper p (ha.pow m) hz hy b hb hmk hv' hV
  have := Module.Finite.of_fg ((ha.pow m).map p.toLinearMap)
  have he : imageRank p V ≤ imageRank p (A^m) :=
    Submodule.finrank_mono (Submodule.map_mono hv')
  rw [← hr,← sub_div,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold gap
  rw [sub_le_iff_le_add',← add_assoc,← Nat.cast_sub he]
  exact_mod_cast hu

end BCHM.Session1.Loss
end
