module

public import BCHM.Session1.LayerPolynomial
public import BCHM.Session1.LayerPower
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Uniform affine dependence of the loss on the degree of the twist. -/
@[expose] public noncomputable section
open Module Polynomial Filter IsLocalRing
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss

lemma real_leading_limit (P : Polynomial ℝ) :
    Tendsto (fun j : ℕ => P.eval (j : ℝ) / (j:ℝ)^P.natDegree) atTop (𝓝 P.leadingCoeff) := by
  let c (i : ℕ) (j : ℕ) := P.coeff i * (j : ℝ)^i
  have h (i : ℕ) : Tendsto (fun j : ℕ => c i j / (j : ℝ)^i) atTop (𝓝 (P.coeff i)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    exact (mul_div_cancel_right₀ _ (pow_ne_zero i (Nat.cast_ne_zero.mpr hj.ne'))).symm
  have he (i : ℕ) (hi : i ∈ Finset.range P.natDegree) :=
    Multi.lower_degree (h i) (Finset.mem_range.mp hi)
  have hh := (tendsto_finsetSum _ he).add (h P.natDegree)
  rw [Finset.sum_const_zero,zero_add,coeff_natDegree] at hh
  refine hh.congr' ?_
  filter_upwards with m
  simp only [eval_eq_sum_range,Finset.sum_range_succ,add_div,Finset.sum_div,c]

lemma affine_of_limit (P : Polynomial ℝ) {v : ℝ}
    (h : Tendsto (fun j : ℕ => P.eval (j:ℝ) / j) atTop (𝓝 v)) :
    ∃ c : ℝ, ∀ t : ℝ, P.eval t = c + t*v := by
  let Q := P - Polynomial.X * C v
  have hz : Tendsto (fun j : ℕ => Q.eval (j:ℝ) / (j:ℝ)^1) atTop (𝓝 0) := by
    have hh := h.sub (tendsto_const_nhds (x := v))
    rw [sub_self] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    rw [pow_one,show Q = P - Polynomial.X * C v from rfl,eval_sub,eval_mul,eval_X,
      eval_C,sub_div,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hj.ne')]
  have hd : Q.natDegree = 0 := by
    by_contra hd
    have hq : Q ≠ 0 := fun hq => hd (by simp [hq])
    have ht : Tendsto (fun j : ℕ => Q.eval (j:ℝ) / (j:ℝ)^Q.natDegree) atTop (𝓝 0) := by
      rcases (Nat.one_le_iff_ne_zero.mpr hd).eq_or_lt with he|he
      · rwa [← he]
      exact Multi.lower_degree hz he
    exact (leadingCoeff_ne_zero.mpr hq) (tendsto_nhds_unique (real_leading_limit Q) ht)
  refine ⟨Q.coeff 0,fun t => ?_⟩
  have hh := congrArg (Polynomial.eval t) (eq_C_of_natDegree_eq_zero hd)
  rw [eval_C,show Q = P - Polynomial.X * C v from rfl,eval_sub,eval_mul,eval_X,eval_C] at hh
  exact sub_eq_iff_eq_add.mp hh

variable {k R K F : Type u} [Field k] [CommRing R] [Field K] [Field F]
  [Algebra k R] [Algebra k K] [Algebra k F]
  {A B V W : Submodule k R} {p : R →ₐ[k] K}

lemma two_systems_local (f : R →ₐ[k] F) (hf : Function.Injective f)
    (ha : A.FG) (hb : B.FG) :
    ∃ L : ℕ, ∀ m ≥ L, ∃ P : Polynomial ℝ, ∀ j ≥ L,
      P.eval (j:ℝ) = (finrank k (A^j*B^m : Submodule k R) : ℝ) := by
  obtain ⟨L,hL⟩ := two_systems (ha.map f.toLinearMap) (hb.map f.toLinearMap)
  refine ⟨L,fun m hm => ?_⟩
  obtain ⟨P,hP⟩ := hL m hm
  refine ⟨P,fun j hj => ?_⟩
  rw [hP j hj,← Submodule.map_pow,← Submodule.map_pow,← Submodule.map_mul]
  exact congrArg Nat.cast (Submodule.equivMapOfInjective f.toLinearMap hf _).finrank_eq.symm

theorem uniform_affine [IsLocalRing R] [IsNoetherianRing R]
    (f : R →ₐ[k] F) (hf : Function.Injective f)
    (ha : A.FG) (h : Clears p A) (hw : W.FG) (hv : V ≤ W)
    (hw' : 1 ∈ W) (hi : Ideal.span (↑V : Set R) = maximalIdeal R)
    (hr : ∀ x ∈ maximalIdeal R, p x = 0)
    (hk : ∀ᶠ j : ℕ in atTop, vanish p (A^j) * W ≤ A^j*V)
    {v : ℝ} (hl : Tendsto (fun j : ℕ => (imageRank p (A^j) : ℝ) / j) atTop (𝓝 v)) :
    ∃ L : ℕ, ∀ m ≥ L, ∃ c : ℝ, ∀ j ≥ L,
      gap A (W^m) (V^m) j = c + (j:ℝ) * (colength R m * v) := by
  obtain ⟨a,ha'⟩ := two_systems_local f hf ha hw
  obtain ⟨b,hb'⟩ := two_systems_local f hf ha (finite_of_le hw hv)
  refine ⟨max a b,fun m hm => ?_⟩
  obtain ⟨P,hP⟩ := ha' m ((le_max_left ..).trans hm)
  obtain ⟨Q,hQ⟩ := hb' m ((le_max_right ..).trans hm)
  have he (j : ℕ) (hj : max a b ≤ j) :
      (P-Q).eval (j:ℝ) = gap A (W^m) (V^m) j := by
    rw [eval_sub,hP j ((le_max_left ..).trans hj),hQ j ((le_max_right ..).trans hj)]
    rfl
  have ht := power_limit ha h hw hv hw' hi hr hk hl m 0
  rw [Nat.add_zero,pow_zero,mul_one] at ht
  have hg : Tendsto (fun j : ℕ => (P-Q).eval (j:ℝ) / j) atTop (𝓝 (colength R m * v)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (max a b)] with j hj
    rw [he j hj]
  obtain ⟨c,hc⟩ := affine_of_limit _ hg
  exact ⟨c,fun j hj => (he j hj).symm.trans (hc _)⟩

end BCHM.Session1.Loss
end
