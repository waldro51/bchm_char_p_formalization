module

public import BCHM.Session1.LayerCurve
import BCHM.Session1.HilbertBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Computing the leading coefficient of a free system on a projective
curve via its coefficient field. The extension degree is the full degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter Module
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Loss
open Degree
attribute [local instance] Variety.scalars
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {Y U : Variety k} {ρ : Y.S ⟶ U.S} {G : Divisor Y}
  {A : Submodule k K} {v : ℝ}

lemma curve_rate (ha : A.FG) (hd : Algebra.trdeg k K ≤ 1) :
    ∃ v : ℝ, Rate 1 A v := by
  obtain ⟨r,c,b,hr⟩ := Series.finrank_powers_le (D := 1) ha (by simpa using hd)
  have ht : Tendsto (fun m : ℕ => (r:ℝ)*(m*c+b+1 : ℝ) / (m:ℝ)^1)
      atTop (𝓝 ((r:ℝ)*c)) := by
    have h := (tendsto_const_nhds (x := (c:ℝ))).add
      ((tendsto_const_nhds (x := (b:ℝ)+1)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h
    refine (h.const_mul (r:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := by positivity
    field_simp
    ring
  refine rate_bounded ha ht ?_
  filter_upwards with m
  have h := hr m
  rw [pow_one] at h
  exact_mod_cast h

theorem curve_slope [Algebra K Y.F] [IsScalarTower k K Y.F] [Module.Finite K Y.F]
    (hy : IsNormal Y.S) (hpy : IsHProjective Y.toSpec)
    (hu : IsIso U.toSpec) (hρ : ProjectiveOver ρ) (dy : topologicalKrullDim Y.S = 1)
    {J : (Fin 1 → Divisor Y) → ℝ} (hj : Normalized ρ J) (ha : A.FG)
    (hA : Degree.Clears A) (ht : Rate 1 A v)
    {c : Y.F} (hc : c ≠ 0) (hg : Free G (liftSpace c A)) :
    J (fun _ => G) = (finrank K Y.F : ℝ) * v := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hy hρ
  have h : IntegralAmple ρ H := ⟨hH.1,ampleOfCartier hH⟩
  obtain ⟨l,hl,B,hb⟩ := ample_generating hy hu hρ h.1 h.2
  let F := l • H
  have hf : IntegralAmple ρ F := h.multiple hl
  let d := finrank K Y.F
  let L := (d : ℝ)*v
  obtain ⟨u,hu',hu0,_⟩ := hb.generates (genericPoint Y.S)
  obtain ⟨b,hbnd⟩ := sandwich hc ha hb.fg hA hb.clears hu' hu0
  have hl' (p : ℕ) (hp : 0 < p) :
      Tendsto (fun m : ℕ => (d : ℝ) * finrank k (A^(m*p) : Submodule k K) / (m : ℝ)^1)
        atTop (𝓝 (L * (p : ℝ)^1)) := by
    simp only [L,mul_assoc,mul_div_assoc]
    exact (growth_multiple hp ht).const_mul _
  have hs (p : ℕ) (hp : 0 < p) :
      L * (p : ℝ)^1 ≤ J (fun _ => p • G + F) ∧
        J (fun _ => p • G + F) ≤ L * ((p+b : ℕ) : ℝ)^1 := by
    have hh := (hg.pow hp).add_ample hy hu hf
    have hi := ((hg.pow hp).mul hb).growth hy hpy hu hρ
      (volume_spec hy hu hρ (n := 1) (by simpa using dy) hh).2
    rw [hj.diagonal _ hh,Nat.factorial_one,Nat.cast_one,one_mul]
    constructor
    · apply le_of_tendsto_of_tendsto (hl' p hp) hi
      filter_upwards [hbnd p] with m hm
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hm.1
    · apply le_of_tendsto_of_tendsto hi (hl' (p+b) (by omega))
      filter_upwards [hbnd p] with m hm
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hm.2
  have hr := hj.linear.ray (realCartier hg.cartier) (realCartier hf.1)
  have hL : Tendsto (fun p : ℕ => L * (p:ℝ)^1 / (p:ℝ)^1) atTop (𝓝 L) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    rw [mul_div_cancel_right₀ _ (by positivity)]
  refine le_antisymm (le_of_tendsto_of_tendsto hr (growth_forward hL b) ?_)
    (le_of_tendsto_of_tendsto hL hr ?_)
  · filter_upwards [eventually_gt_atTop 0] with p hp
    exact div_le_div_of_nonneg_right (hs p hp).2 (by positivity)
  filter_upwards [eventually_gt_atTop 0] with p hp
  exact div_le_div_of_nonneg_right (hs p hp).1 (by positivity)

end BCHM.Session1.Loss
end
