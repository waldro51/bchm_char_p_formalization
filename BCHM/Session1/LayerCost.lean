module

public import BCHM.Session1.BrunnIndex
public import BCHM.Numerical
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A homogeneous volume function on the cone of divisors with imposed
vanishing. The midpoint inequality extends from integral weights by continuity. -/
@[expose] public noncomputable section
open AlgebraicGeometry Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Loss
open Brunn
variable {k : Type u} [Field k] {X : Variety k} {r d : ℕ}
  {E : Fin r → Divisor X} {I : (Fin (d+1) → Divisor X) → ℝ}
  {a b t : ℝ} {C : Curve X}

def mix (E : Fin r → Divisor X) (x : Fin r → ℝ) := ∑ i, x i • E i

lemma mix_add (E : Fin r → Divisor X) (x y : Fin r → ℝ) :
    mix E (x+y) = mix E x + mix E y := by
  simp only [mix,Pi.add_apply,add_smul,Finset.sum_add_distrib]

lemma mix_scale (E : Fin r → Divisor X) (x : Fin r → ℝ) (u : ℝ) :
    mix E (u • x) = u • mix E x := by
  simp only [mix,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

lemma mix_real (hE : ∀ i, RCartier (E i)) (x : Fin r → ℝ) : RCartier (mix E x) :=
  realSum _ _ fun i => realSmul (hE i) _

def weights (x : Fin r → ℕ) : Fin r → ℝ := fun i => (x i : ℝ)

lemma weights_add (x y : Fin r → ℕ) : weights (x+y) = weights x + weights y := by
  ext i
  simp [weights]

lemma mix_weights (E : Fin r → Divisor X) (x : Fin r → ℕ) :
    mix E (weights x) = ∑ i, x i • E i := by simp only [mix,weights,Nat.cast_smul_eq_nsmul]

def cost (I : (Fin (d+1) → Divisor X) → ℝ) (C : Curve X) (a b : ℝ)
    (D : Divisor X) (s : ℝ) :=
  diag I D / ((d+1).factorial:ℝ) - s^d * (a * degree C D + s*b)

variable [IsAlgClosed k]

lemma cost_scale (hx : IsNormal X.S) (hi : Degree.LinearSlots I)
    {D : Divisor X} (hD : RCartier D) (u : ℝ) :
    cost I C a b (u • D) (u*t) = u^(d+1) * cost I C a b D t := by
  unfold cost diag
  rw [hi.smul (fun _ => D) (fun _ => hD) u,degree_smul hx C hD,mul_pow,pow_succ]
  ring

lemma cost_limit (hx : IsNormal X.S) (hi : Degree.LinearSlots I)
    (hE : ∀ i, RCartier (E i)) {x : Fin r → ℝ} (y : ℕ → Fin r → ℕ) (s : ℕ → ℕ)
    (hy : ∀ i, Tendsto (fun m => (y m i:ℝ)/m) atTop (𝓝 (x i)))
    (hs : Tendsto (fun m => (s m:ℝ)/m) atTop (𝓝 t)) :
    Tendsto (fun m => cost I C a b (mix E (weights (y m))) (s m) / (m:ℝ)^(d+1))
      atTop (𝓝 (cost I C a b (mix E x) t)) := by
  let z := fun m : ℕ => (m:ℝ)⁻¹ • weights (y m)
  have hz (i) : Tendsto (fun m => z m i) atTop (𝓝 (x i)) := by
    simpa only [z,Pi.smul_apply,weights,smul_eq_mul,div_eq_inv_mul] using hy i
  have hh : Tendsto (fun m => diag I (mix E (z m))) atTop (𝓝 (diag I (mix E x))) := by
    simpa only [diag,mix,zero_add] using Top.sum_tendsto hi realZero E hE x z hz
  have hdeg : Tendsto (fun m => degree C (mix E (z m))) atTop (𝓝 (degree C (mix E x))) := by
    have he (w : Fin r → ℝ) : degree C (mix E w) = ∑ i, w i * degree C (E i) := by
      unfold mix
      rw [degree_sum hx C _ _ (fun i => realSmul (hE i) _)]
      exact Finset.sum_congr rfl fun i _ => degree_smul hx C (hE i) _
    simp_rw [he]
    exact tendsto_finsetSum _ fun i _ => (hz i).mul_const _
  have hc := (hh.div_const ((d+1).factorial:ℝ)).sub ((hs.pow d).mul
    ((hdeg.const_mul a).add (hs.mul_const b)))
  refine hc.congr fun m => ?_
  change cost I C a b (mix E (z m)) ((s m:ℝ)/m) = _
  unfold z
  rw [mix_scale,div_eq_inv_mul,cost_scale hx hi (mix_real hE _),inv_pow,← div_eq_inv_mul]

def IntegralBound (E : Fin r → Divisor X) (c : Fin r → ℕ)
    (I : (Fin (d+1) → Divisor X) → ℝ) (C : Curve X) (a b : ℝ) : Prop :=
  ∀ (x y : Fin r → ℕ) (s t : ℕ), 0 < s → 0 < t →
    (∀ i, s*c i < x i) → (∀ i, t*c i < y i) →
    4^(d+1) * cost I C a b (mix E (weights x)) s * cost I C a b (mix E (weights y)) t ≤
      cost I C a b (mix E (weights (x+y))) (s+t : ℕ) ^ 2

private lemma approx_weights {x : Fin r → ℝ} {s : ℝ} {c : Fin r → ℕ}
    (hs : 0 < s) (h : ∀ i, s*c i < x i) :
    ∃ (y : ℕ → Fin r → ℕ) (u : ℕ → ℕ),
      (∀ i, Tendsto (fun m => (y m i:ℝ)/m) atTop (𝓝 (x i))) ∧
      Tendsto (fun m => (u m:ℝ)/m) atTop (𝓝 s) ∧
      ∀ᶠ m in atTop, 0 < u m ∧ ∀ i, u m*c i < y m i := by
  let y := fun (m : ℕ) i => ⌈x i * m⌉₊
  let u := fun (m : ℕ) => ⌈s * m⌉₊
  have ht {w : ℝ} (hw : 0 ≤ w) : Tendsto (fun m : ℕ => (⌈w*m⌉₊:ℝ)/m) atTop (𝓝 w) :=
    (tendsto_nat_ceil_mul_div_atTop hw).comp tendsto_natCast_atTop_atTop
  have hy (i) := ht (show 0 ≤ x i from le_trans (by positivity) (h i).le)
  have hu := ht hs.le
  refine ⟨y,u,hy,hu,?_⟩
  have hh (i) := (hu.mul_const (c i:ℝ)).eventually_lt (hy i) (h i)
  filter_upwards [eventually_all.mpr hh,hu.eventually (lt_mem_nhds hs),
    eventually_gt_atTop 0] with m hm hu' hm'
  have hpos : (0:ℝ) < m := by positivity
  change 0 < (u m:ℝ) / m at hu'
  refine ⟨by exact_mod_cast (div_pos_iff_of_pos_right hpos).mp hu',fun i => ?_⟩
  have h' : (u m:ℝ) / m * c i < (y m i:ℝ) / m := hm i
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hpos] at h'
  exact_mod_cast h'

theorem IntegralBound.real {c : Fin r → ℕ} (h : IntegralBound E c I C a b)
    (hx : IsNormal X.S) (hi : Degree.LinearSlots I) (hE : ∀ i, RCartier (E i))
    {x y : Fin r → ℝ} {s : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h₁ : ∀ i, s*c i < x i) (h₂ : ∀ i, t*c i < y i) :
    4^(d+1) * cost I C a b (mix E x) s * cost I C a b (mix E y) t ≤
      cost I C a b (mix E x + mix E y) (s+t) ^ 2 := by
  obtain ⟨X₁,S,hX₁,hS,hS'⟩ := approx_weights hs h₁
  obtain ⟨X₂,T,hX₂,hT,hT'⟩ := approx_weights ht h₂
  have hx' (i) : Tendsto (fun m => ((X₁ m i + X₂ m i : ℕ):ℝ)/m) atTop (𝓝 ((x+y) i)) := by
    simpa only [Pi.add_apply,Nat.cast_add,add_div] using (hX₁ i).add (hX₂ i)
  have hy' : Tendsto (fun m => ((S m + T m : ℕ):ℝ)/m) atTop (𝓝 (s+t)) := by
    simpa only [Nat.cast_add,add_div] using hS.add hT
  rw [← mix_add]
  apply le_of_tendsto_of_tendsto (((cost_limit (C := C) (a := a) (b := b) hx hi hE X₁ S hX₁ hS).const_mul ((4:ℝ)^(d+1))).mul
    (cost_limit (C := C) (a := a) (b := b) hx hi hE X₂ T hX₂ hT)) ((cost_limit (C := C) (a := a) (b := b) hx hi hE (X₁+X₂) (S+T) hx' hy').pow 2)
  filter_upwards [hS',hT'] with m hm hm'
  rw [← mul_div_assoc ((4:ℝ)^(d+1)),div_mul_div_comm,div_pow,sq ((m:ℝ)^(d+1))]
  exact div_le_div_of_nonneg_right (h _ _ _ _ hm.1 hm'.1 hm.2 hm'.2) (by positivity)

end BCHM.Session1.Loss
end
