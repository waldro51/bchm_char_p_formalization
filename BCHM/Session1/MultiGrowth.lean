module

public import BCHM.Session1.MultiSystem
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Comparing powers of a generating system with all sections, up to a
constant translation in degree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {H : Divisor X}
  {π : X.S ⟶ U.S} {A : Submodule k X.F}

lemma growth_translate {f : ℕ → ℝ} {n : ℕ} {L : ℝ}
    (h : Tendsto (fun m : ℕ => f m / (m : ℝ)^n) atTop (𝓝 L)) (c : ℕ) :
    Tendsto (fun m : ℕ => f (m-c) / (m : ℝ)^n) atTop (𝓝 L) := by
  have hr : Tendsto (fun m : ℕ => ((m-c : ℕ) : ℝ) / m) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (c : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop c] with m hm
    rw [Nat.cast_sub hm.le,sub_div,div_self (Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]
  have ht := (h.comp (tendsto_sub_atTop_nat c)).mul (hr.pow n)
  rw [one_pow,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop c] with m hm
  have h' : ((m-c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Function.comp_apply,div_pow]
  field_simp

lemma growth_multiple {f : ℕ → ℝ} {n d : ℕ} {L : ℝ} (hd : 0 < d)
    (h : Tendsto (fun m : ℕ => f m / (m : ℝ)^n) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ => f (m*d) / (m : ℝ)^n) atTop (𝓝 (L * (d : ℝ)^n)) := by
  have hm : Tendsto (fun m : ℕ => m*d) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right _ hd) tendsto_id
  refine ((h.comp hm).mul_const ((d : ℝ)^n)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm'
  simp only [Function.comp_apply,Nat.cast_mul,mul_pow]
  field_simp

namespace Generating

lemma powers_sub (h : Generating H A) (m : ℕ) : A ^ m ≤ sections H m := by
  induction m with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    exact Submodule.subset_span (show IsSection H ⊤ 0 1 from Or.inr (by simp [ord]))
  | succ n ih =>
    rw [pow_succ]
    exact (Submodule.smul_mono ih h.sub).trans (sections_mul H n 1)

lemma shift (h : Generating H A) (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) :
    ∃ c : ℕ, ∀ᶠ m : ℕ in atTop,
      Module.finrank k (sections H (m-c)) ≤ Module.finrank k (A ^ m : Submodule k X.F) := by
  obtain ⟨M,hM⟩ := linear_system_generation hx hp h.fg h.sub h.generates
  obtain ⟨l,y,hy⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (sections_finite hx hu hπ H M)
  obtain ⟨c,w,hw,hwy⟩ := h.clears y
  have he (d : ℕ) : ∀ t ∈ sections H (d+M), w*t ∈ A^(d+c) := by
    induction d with
    | zero =>
      rw [zero_add,zero_add,← hy]
      intro t ht
      induction ht using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        exact hwy i
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul a b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hb
    | succ d ih =>
      rw [Nat.succ_add,Nat.succ_add,pow_succ']
      intro t ht
      refine Submodule.mul_induction_on (hM _ (Nat.le_add_left M d) ht) ?_ ?_
      · intro a ha b hb
        rw [mul_left_comm]
        exact Submodule.mul_mem_mul ha (ih b hb)
      · intro a b ha hb
        rw [mul_add]
        exact add_mem ha hb
  obtain ⟨u,hu,hu',_⟩ := h.generates (genericPoint X.S)
  let v := u^M*w
  have hv : v ≠ 0 := mul_ne_zero (pow_ne_zero _ hu') hw
  refine ⟨c,?_⟩
  filter_upwards [eventually_ge_atTop (c+M)] with m hm
  have ht (t : sections H (m-c)) : v*t.val ∈ A^m := by
    have ht : t.val ∈ sections H (m-c-M+M) := by rw [show m-c-M+M = m-c by omega]; exact t.property
    have hh := Submodule.mul_mem_mul (Submodule.pow_mem_pow A hu M) (he _ _ ht)
    rw [← pow_add,show M + (m-c-M+c) = m by omega,← mul_assoc] at hh
    exact hh
  have : Module.Finite k ↥(A^m : Submodule k X.F) := Module.Finite.of_fg (h.fg.pow m)
  let f := LinearMap.codRestrict (A^m : Submodule k X.F)
    ((LinearMap.mulLeft k v).comp (sections H (m-c)).subtype) ht
  exact LinearMap.finrank_le_finrank_of_injective (f := f) (fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hv (congrArg Subtype.val h)))

theorem growth (h : Generating H A) (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) {n : ℕ} {L : ℝ}
    (hl : Tendsto (fun m : ℕ => (Module.finrank k (sections H m) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 L)) :
    Tendsto (fun m : ℕ => (Module.finrank k (A^m : Submodule k X.F) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 L) := by
  obtain ⟨c,hc⟩ := h.shift hx hp hu hπ
  refine (growth_translate hl c).squeeze' hl ?_ ?_
  · filter_upwards [hc] with m hm
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
  · filter_upwards with m
    have := Module.Finite.of_fg (sections_finite hx hu hπ H m)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono (h.powers_sub m)))
      (by positivity)

end Generating
end BCHM.Session1
end
