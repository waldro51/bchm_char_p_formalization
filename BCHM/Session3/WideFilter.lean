module
public import BCHM.Valuations
public import BCHM.Session3.GStepsLate
import Mathlib.Tactic.Linarith

/-! Selecting a late prime using a filter approaching the cluster.
This needs no countability assumption on the function field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {J : Prime X} {Θ : Divisor X}

theorem late_along (F : Filter ℕ) [F.NeBot] (hx : Regular X) (hj : SmoothPrime J)
    (ht : Θ J < 1) (v : ℕ → X.F → ℝ) (l : ℕ → ℝ)
    (hd : ∀ i, Divisorial X (v i)) (hs : ∀ i, Scores J Θ (v i) 1 (l i))
    (hm : ∀ᶠ i in F, ¬Proportional (v i) (primeWeight J Θ))
    (hc : Tendsto v F (𝓝 (primeWeight J Θ))) (N : ℕ) :
    ∀ᶠ i in F, 0 < l i ∧ ∃ j, Value (v i) J.divisor j ∧ (N:ℝ)*l i < j := by
  let u := primeWeight J Θ
  let r := (1 - Θ J)⁻¹
  have hr : 0 < r := inv_pos.mpr (sub_pos.mpr ht)
  have hu (f) : u f = r * (ord J f : ℝ) := by
    exact div_eq_inv_mul _ _
  have hcv (i) : Centered X (v i) := by
    obtain ⟨_, _, _, h, _⟩ := hs i
    exact h.choose_spec.2.1
  have hcu : Centered X u :=
    ⟨prime_weight hx.normal (sub_pos.mpr ht), J.val, center_of_prime_order hx.normal J hr hu⟩
  have hcont (D : Divisor X) : ∃ e : ℕ → ℝ, (∀ i, Value (v i) D (e i)) ∧
      Tendsto e F (𝓝 (r * D J)) := by
    obtain ⟨e, he, hd⟩ := RCartier.continuous_value hx.normal D (hx.realCartier D)
    refine ⟨e ∘ v, fun i => hd _ (hcv i), ?_⟩
    rw [← value_of_prime_order hx.normal J hr hu (hd _ hcu)]
    apply (he u hcu).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨hc, Eventually.of_forall hcv⟩
  obtain ⟨t, ht', htt⟩ := hcont Θ
  obtain ⟨j, hj', htj⟩ := hcont J.divisor
  have h1 : J.divisor J = 1 := by simp [Prime.divisor]
  rw [h1,mul_one] at htj
  have hl (i) : 1 + t i - j i = l i := by
    obtain ⟨a,b,d,ha,hb,hjv,hq,hl⟩ := hs i
    rw [Value.unique (hcv i).1 hx.normal (ht' i) hb,
      Value.unique (hcv i).1 hx.normal (hj' i) hjv]
    linarith
  have hlt : Tendsto l F (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := (1:ℝ))).add htt).sub htj).congr hl
    have h0 : 1 + r * Θ J - r = 0 := by
      have h1 := inv_mul_cancel₀ (sub_pos.mpr ht).ne'
      change r * (1 - Θ J) = 1 at h1
      linarith
    rwa [h0] at h
  have hbound : Tendsto (fun i => j i - N * l i) F (𝓝 r) := by
    simpa using htj.sub (hlt.const_mul (N:ℝ))
  filter_upwards [hm, htj.eventually (Ioi_mem_nhds hr), hbound.eventually (Ioi_mem_nhds hr)]
    with i hmi hji hbi
  refine ⟨?_, j i, hj' i, sub_pos.mp hbi⟩
  obtain ⟨a,b,d,ha,hb,hjv,_,hl'⟩ := hs i
  rw [hl', sub_pos]
  exact strict_smooth_score hx hj ht ha hjv
    ((Value.unique (hcv i).1 hx.normal (hj' i) hjv) ▸ hji) hmi

end BCHM.Graphs
end
