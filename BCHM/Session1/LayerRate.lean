module

public import BCHM.Session1.LayerAffine
public import BCHM.Session1.BrunnGrowth
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalized rank limits for systems and their fixed twists. -/
@[expose] public noncomputable section
open Module Filter
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss
variable {k R F : Type u} [Field k] [CommRing R] [Field F] [Algebra k R] [Algebra k F]
  {n : ℕ} {v : ℝ}

def Rate (n : ℕ) (A : Submodule k R) (v : ℝ) : Prop :=
  Tendsto (fun m : ℕ => (finrank k (A^m : Submodule k R) : ℝ) / (m:ℝ)^n) atTop (𝓝 v)

theorem Rate.pow {A : Submodule k R} (h : Rate n A v) {d : ℕ} (hd : 0 < d) :
    Rate n (A^d) (v * (d:ℝ)^n) := by
  unfold Rate at *
  refine (growth_multiple hd h).congr fun m => ?_
  rw [Nat.mul_comm,pow_mul]

theorem rate_map (f : R →ₐ[k] F) (hf : Function.Injective f) (A : Submodule k R) :
    Rate n (A.map f.toLinearMap) v ↔ Rate n A v := by
  have he (m : ℕ) : finrank k ((A.map f.toLinearMap)^m : Submodule k F) =
      finrank k (A^m : Submodule k R) := by
    rw [← Submodule.map_pow]
    exact (Submodule.equivMapOfInjective f.toLinearMap hf _).finrank_eq.symm
  unfold Rate
  simp_rw [he]

theorem rate_bounded {A : Submodule k F} (ha : A.FG)
    {a : ℕ → ℝ} {L : ℝ} (h : Tendsto (fun m : ℕ => a m / (m:ℝ)^n) atTop (𝓝 L))
    (hle : ∀ᶠ m : ℕ in atTop, (finrank k (A^m : Submodule k F) : ℝ) ≤ a m) :
    ∃ v : ℝ, Rate n A v := by
  obtain ⟨P,hP⟩ := hilbert_submodule ha (fun m => A^m) (fun _ => le_rfl)
    (fun m => by rw [pow_succ'])
  have ht : Rate P.natDegree A (P.leadingCoeff:ℝ) := by
    refine (polynomial_limit P).congr' ?_
    filter_upwards [hP] with m hm
    rw [hm,Rat.cast_natCast]
  rcases lt_trichotomy P.natDegree n with hlt|he|hgt
  · exact ⟨0,Multi.lower_degree ht hlt⟩
  · exact ⟨_,he ▸ ht⟩
  have h₀ : (P.leadingCoeff:ℝ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto ht (Multi.lower_degree h hgt)
    filter_upwards [hle] with m hm
    exact div_le_div_of_nonneg_right hm (by positivity)
  have h₁ : 0 ≤ (P.leadingCoeff:ℝ) := ge_of_tendsto ht (Eventually.of_forall fun _ => by positivity)
  have hp : P = 0 := by
    by_contra hp
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (by exact_mod_cast le_antisymm h₀ h₁)
  rw [hp,Polynomial.natDegree_zero] at hgt
  omega

theorem rate_subspace (f : R →ₐ[k] F) (hf : Function.Injective f)
    {A B : Submodule k R} (hb : B.FG) (hl : A ≤ B) (h : Rate n B v) :
    ∃ u : ℝ, Rate n A u := by
  have he (m : ℕ) : A^m ≤ B^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,pow_succ]; exact mul_mono ih hl
  obtain ⟨u,hu⟩ := rate_bounded ((finite_of_le hb hl).map f.toLinearMap)
    ((rate_map f hf _).mpr h) (by
      filter_upwards with m
      have := Module.Finite.of_fg ((hb.map f.toLinearMap).pow m)
      apply Nat.cast_le.mpr
      rw [← Submodule.map_pow,← Submodule.map_pow]
      have := Module.Finite.of_fg ((hb.pow m).map f.toLinearMap)
      exact Submodule.finrank_mono (Submodule.map_mono (he m)))
  exact ⟨u,(rate_map f hf A).mp hu⟩

lemma growth_forward {a : ℕ → ℝ}
    (h : Tendsto (fun m : ℕ => a m / (m:ℝ)^n) atTop (𝓝 v)) (c : ℕ) :
    Tendsto (fun m : ℕ => a (m+c) / (m:ℝ)^n) atTop (𝓝 v) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (c:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at ht
  have h' := (h.comp (tendsto_add_atTop_nat c)).mul (ht.pow n)
  rw [one_pow,mul_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Function.comp_apply,Nat.cast_add]
  have hpos : (0:ℝ) < m := by positivity
  rw [show (1:ℝ) + c/m = (m+c)/m by rw [add_div,div_self hpos.ne'],div_pow]
  field_simp

lemma Rate.twist {A B : Submodule k F} (h : Rate n A v)
    (ha : A.FG) (hc : Degree.Clears A) (hb : B.FG) (hb' : 1 ∈ B) :
    Tendsto (fun m : ℕ => (finrank k (A^m*B : Submodule k F) : ℝ) / (m:ℝ)^n) atTop (𝓝 v) := by
  obtain ⟨s,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hb
  obtain ⟨c,t,ht,hc'⟩ := hc g
  have hc'' (z : F) (hz : z ∈ B) : t*z ∈ A^c := by
    rw [← hg] at hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hc' i
  unfold Rate at h
  refine h.squeeze' (growth_forward h c) ?_ ?_
  · filter_upwards with m
    have := Module.Finite.of_fg ((ha.pow m).mul hb)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (Submodule.finrank_mono fun x hx => by
      simpa using Submodule.mul_mem_mul hx hb')
  filter_upwards with m
  have := Module.Finite.of_fg (ha.pow (m+c))
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Nat.cast_le.mpr (Degree.rank_mul_injection ht ?_)
  intro x hx
  rw [pow_add]
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro z hz y hy
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hz (hc'' _ hy)
  intro z y hz hy
  rw [mul_add]
  exact add_mem hz hy

end BCHM.Session1.Loss
end
