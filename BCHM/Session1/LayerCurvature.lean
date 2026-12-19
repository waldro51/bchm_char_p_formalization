module

public import BCHM.Session1.BrunnIndex
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Detection of a first-order linear functional by varying the direction
in a two-variable midpoint inequality. -/
@[expose] public noncomputable section
open Filter
open scoped Topology
namespace BCHM.Session1.Loss

private lemma binomial_second (d : ℕ) :
    ∃ (c : ℝ) (f : ℝ → ℝ), Tendsto f (𝓝 0) (𝓝 c) ∧
      ∀ t : ℝ, (1+t)^d = 1+t*d+t^2*f t := by
  induction d with
  | zero => exact ⟨0,fun _ => 0,tendsto_const_nhds,by simp⟩
  | succ d ih =>
    obtain ⟨c,f,hf,he⟩ := ih
    refine ⟨c+d,fun t => f t + d + t * f t,?_,fun t => ?_⟩
    · simpa using (hf.add_const (d:ℝ)).add (tendsto_id.mul hf)
    rw [pow_succ,he,Nat.cast_succ]
    ring

def perturbed (d : ℕ) (F : ℝ → ℝ) (a b c x s : ℝ) :=
  F x - s^d * (a + x*b + s*c)

private lemma expansion {d : ℕ} {F f g : ℝ → ℝ} {v l : ℝ}
    (hf : Tendsto f (𝓝 0) (𝓝 0)) (he : ∀ t : ℝ, F t = v + t^2 * f t)
    (hg : Tendsto g (𝓝 0) (𝓝 l)) (he' : ∀ t : ℝ, (1+t)^d = 1+t*d+t^2*g t)
    (a b c x s : ℝ) :
    ∃ r : ℝ → ℝ, Tendsto r (𝓝 0) (𝓝 (-(s^d) * (l*(a+s*c)+d*(x*b+s*c)))) ∧
      ∀ t, perturbed d F a b c (t*x) (s*(1+t)) = v - s^d*(a+s*c)
        + t * (-(s^d) * (d*(a+s*c)+(x*b+s*c))) + t^2 * r t := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hx := hf.comp (show Tendsto (fun t => t*x) (𝓝 0) (𝓝 0) by simpa using ht.mul_const x)
  let r := fun t => x^2 * f (t*x) - s^d * (g t*(a+s*c)+d*(x*b+s*c) + t*g t*(x*b+s*c))
  refine ⟨r,?_,fun t => ?_⟩
  · have h := (hx.const_mul (x^2)).sub (((((hg.mul_const (a+s*c)).add_const
      ((d:ℝ)*(x*b+s*c))).add ((ht.mul hg).mul_const (x*b+s*c)))).const_mul (s^d))
    simpa only [r,Function.comp_def,zero_mul,mul_zero,add_zero,zero_sub,neg_mul] using h
  unfold perturbed r
  rw [he,mul_pow s,he']
  ring

theorem detect {d : ℕ} (hd : 0 < d) {F f : ℝ → ℝ} {v a b c : ℝ} (hv : 0 < v)
    (hf : Tendsto f (𝓝 0) (𝓝 0)) (he : ∀ t : ℝ, F t = v + t^2 * f t)
    (h : ∀ x : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝 0,
      perturbed d F a b c (t*x) (s*(1+t)) * perturbed d F a b c (-t*x) (s*(1+ -t)) ≤
        perturbed d F a b c 0 s ^ 2) : b = 0 := by
  obtain ⟨l,g,hg,he'⟩ := binomial_second d
  have hneg (x : ℝ) : 0 ≤ l*a+d*(x*b) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hs := ht.pow d
    rw [zero_pow hd.ne'] at hs
    have ha := (ht.mul_const c).const_add a
    have hb := (ht.mul_const c).const_add (x*b)
    have h₁ := (((hs.mul ha).const_sub v).const_mul 2).mul
      (((ha.const_mul l).add (hb.const_mul (d:ℝ))).neg)
    have h₂ := hs.mul (((ha.const_mul (d:ℝ)).add hb).pow 2)
    have hh : 2*v * (-(l*a+d*(x*b))) ≤ 0 := by
      simp only [zero_mul,add_zero,sub_zero] at h₁ h₂
      apply le_of_tendsto_of_tendsto h₁ h₂
      filter_upwards [self_mem_nhdsWithin,h x] with s hs hs'
      have hs0 : 0 < s := hs
      obtain ⟨r,hr,hr'⟩ := expansion hf he hg he' a b c x s
      have hcurv := Brunn.curvature (a := v - s^d*(a+s*c))
        (b := -(s^d) * (d*(a+s*c)+(x*b+s*c))) r hr (by
          filter_upwards [hs'] with t ht
          rw [← hr',← hr']
          simpa only [perturbed,he 0,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using ht)
      apply le_of_mul_le_mul_left _ (pow_pos hs0 d)
      convert hcurv using 1 <;> ring
    exact neg_nonpos.mp (nonpos_of_mul_nonpos_right hh (by positivity))
  by_contra hb
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hh := hneg (((-1-l*a)/d)/b)
  rw [div_mul_cancel₀ _ hb,mul_div_cancel₀ _ hd'] at hh
  linarith

end BCHM.Session1.Loss
end
