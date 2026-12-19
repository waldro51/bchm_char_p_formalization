module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rational approximation on a face, preserving all rational affine relations. -/
@[expose] public noncomputable section
open Filter
open scoped Topology Classical
namespace BCHM.Session5

theorem linear_rat_mul (f : ℝ →ₗ[ℚ] ℝ) (q : ℚ) (a : ℝ) :
    f (q * a) = q * f a := by
  simpa only [Rat.smul_def] using f.map_smul q a

theorem linear_rat (f : ℝ →ₗ[ℚ] ℝ) (hf : f 1 = 1) (q : ℚ) :
    f q = (q : ℝ) := by simpa [hf] using linear_rat_mul f q 1

private theorem separating (a : ℝ) (h : ¬ ∃ q : ℚ, a = q) :
    ∃ d : ℝ →ₗ[ℚ] ℝ, d 1 = 0 ∧ d a = 1 := by
  let V := Submodule.span ℚ ({1} : Set ℝ)
  have ha : a ∉ V := by
    intro ha
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp ha
    exact h ⟨q, by simpa [Rat.smul_def] using hq.symm⟩
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ
    (show V.mkQ a ≠ 0 from fun h => ha (Submodule.Quotient.mk_eq_zero _ |>.mp h))
  have h1 : V.mkQ (1 : ℝ) = 0 :=
    (Submodule.Quotient.mk_eq_zero V).mpr (Submodule.subset_span (Set.mem_singleton _))
  refine ⟨(Algebra.linearMap ℚ ℝ).comp (g.comp V.mkQ), ?_, ?_⟩
  · simp only [LinearMap.comp_apply, h1, map_zero]
  · simp only [LinearMap.comp_apply, hg, Algebra.linearMap_apply, map_one]

/-- At each step vary just one irrational coordinate in both directions by
postcomposing with a rational-linear map fixing 1. Previously rationalized
coordinates stay fixed, and all the designated strict inequalities persist. -/
theorem rationalHull {ι : Type*} [Fintype ι] (x : ι → ℝ) (S : Finset ℝ) (P : Set (ι → ℝ))
    (h : ∀ f : ℝ →ₗ[ℚ] ℝ, f 1 = 1 → (∀ a ∈ S, 0 < a → 0 < f a) →
      (∀ i, ∃ q : ℚ, f (x i) = q) → (fun i => f (x i)) ∈ P) :
    x ∈ convexHull ℝ P := by
  suffices aux : ∀ (s : Finset ι) (f : ℝ →ₗ[ℚ] ℝ), f 1 = 1 →
      (∀ a ∈ S, 0 < a → 0 < f a) → (∀ i, i ∉ s → ∃ q : ℚ, f (x i) = q) →
      (fun i => f (x i)) ∈ convexHull ℝ P from
    aux Finset.univ LinearMap.id rfl (fun _ _ ha => ha) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf hs hr
    exact subset_convexHull ℝ P (h f hf hs fun i => hr i (Finset.notMem_empty _))
  | @insert i s hi ih =>
    intro f hf hs hr
    let a := f (x i)
    by_cases ha : ∃ q : ℚ, a = q
    · refine ih f hf hs fun j hj => ?_
      by_cases hji : j = i
      · subst j; exact ha
      · exact hr j (by simp [hji, hj])
    obtain ⟨d, hd, hda⟩ := separating a ha
    let g (r : ℝ) := f + (r-a) • (d.comp f)
    have hg (r b : ℝ) : g r b = f b + (r-a) * d (f b) := rfl
    let good : Set ℝ := {r | ∀ b ∈ S, 0 < b → 0 < g r b}
    have hopen : good ∈ 𝓝 a := by
      change ∀ᶠ r in 𝓝 a, ∀ b ∈ S, 0 < b → 0 < g r b
      rw [eventually_all_finset]
      intro b hb
      by_cases hpos : 0 < b
      · have hc : Continuous (fun r => g r b) := by
          simp only [hg]
          exact continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
        have hp : 0 < g a b := by simpa [hg] using hs b hb hpos
        exact (hc.continuousAt.eventually (lt_mem_nhds hp)).mono (fun _ h' _ => h')
      · exact Eventually.of_forall (fun _ h' => (hpos h').elim)
    have hmem (q : ℚ) (hq : (q : ℝ) ∈ good) :
        (fun j => g q (x j)) ∈ convexHull ℝ P := by
      refine ih (g q) (by simp [hg, hf, hd]) hq ?_
      intro j hj
      by_cases he : j = i
      · subst j
        exact ⟨q, by rw [hg]; change a + _ * d a = _; rw [hda, mul_one, add_sub_cancel]⟩
      obtain ⟨p, hp⟩ := hr j (by simp [hj, he])
      have hdq : d p = 0 := by simpa [hd] using linear_rat_mul d p 1
      exact ⟨p, by simp [hg, hp, hdq]⟩
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hopen
    obtain ⟨p, hlp, hpa⟩ := exists_rat_btwn hl
    obtain ⟨q, haq, hqu⟩ := exists_rat_btwn hu
    have hpq := hpa.trans haq
    have hw : 0 < (q : ℝ) - p := sub_pos.mpr hpq
    have hc := convex_convexHull ℝ P (hmem p (hsub ⟨hlp, hpa.trans hu⟩))
      (hmem q (hsub ⟨hl.trans haq, hqu⟩))
      (div_nonneg (sub_nonneg.mpr haq.le) hw.le)
      (div_nonneg (sub_nonneg.mpr hpa.le) hw.le)
      (by rw [← add_div, sub_add_sub_cancel, div_self hw.ne'])
    convert hc using 1
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg]
    field_simp
    ring

end BCHM.Session5
