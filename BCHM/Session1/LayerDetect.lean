module

public import BCHM.Session1.LayerPath
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passing from a midpoint inequality with imposed vanishing to the
strict equality case of the index inequality on one curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Loss
open Brunn
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
  {D H : Divisor X} {r n : ℕ} {E : Fin r → Divisor X}
  {I : (Fin (n+2) → Divisor X) → ℝ} {C : Curve X}
  {c : Fin r → ℕ} {a b : ℝ} {u v : Fin r → ℝ}

private lemma path_positive (hu : ∀ i, 0 < u i) (v : Fin r → ℝ) (c : Fin r → ℕ) (x : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝 0,
      0 < s*(1+t) ∧ ∀ i, (s*(1+t)) * c i < (u + (t*x) • v) i := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s * c i < u i := by
    refine eventually_all.mpr fun i => ?_
    exact (ht.mul_const (c i:ℝ)).eventually (gt_mem_nhds (by simpa using hu i))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs0
  have h := (ht.const_add 1).const_mul s
  rw [add_zero,mul_one] at h
  refine (h.eventually (lt_mem_nhds (show 0 < s from hs0))).and (eventually_all.mpr ?_)
  intro i
  have h' := ((ht.mul_const x).mul_const (v i)).const_add (u i)
  simp only [zero_mul,add_zero] at h'
  exact (h.mul_const (c i:ℝ)).eventually_lt h' (hs i)

theorem IntegralBound.detect_degree (h : IntegralBound E c I C a b) (ha : 0 < a)
    (hx : IsNormal X.S) (hi : Form I) (hE : ∀ i, RCartier (E i))
    (hu : ∀ i, 0 < u i) (he : mix E u = H) (he' : mix E v = D)
    (hp : 0 < diag I H) (ho : diag (fix I D) H = 0)
    (hq : diag (fix (fix I D) D) H = 0) :
    degree C D = 0 := by
  have hh : RCartier H := he ▸ mix_real hE u
  have hd : RCartier D := he' ▸ mix_real hE v
  obtain ⟨f,hf,hf'⟩ := hi.second hh hd
  rw [hq,mul_zero] at hf
  simp only [ho,mul_zero,add_zero] at hf'
  let N := ((n+2).factorial:ℝ)
  let F := fun y : ℝ => diag I (H+y • D) / N
  have hv : 0 < diag I H / N := div_pos hp (by unfold N; positivity)
  have hF (t : ℝ) : F t = diag I H / N + t^2 * (f t / N) := by
    unfold F
    rw [hf',add_div,mul_div_assoc]
  have hft := hf.div_const N
  rw [zero_div] at hft
  have hcost (t s : ℝ) :
      perturbed (n+1) F (a * degree C H) (a * degree C D) b t s =
        cost I C a b (H+t • D) s := by
    unfold perturbed cost F N
    rw [linearDegree hx C _ _ t hh hd,mul_add a,mul_left_comm a t]
  apply (mul_eq_zero.mp (detect (a := a * degree C H) (b := a * degree C D) (c := b)
    (Nat.succ_pos n) hv hft hF ?_)).resolve_left ha.ne'
  intro x
  filter_upwards [path_positive hu v c x] with s hs
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  filter_upwards [hs,hn.eventually hs] with t ht ht'
  have hmid := h.real hx hi.linear hE ht.1 ht'.1 ht.2 ht'.2
  have hsum : H+(t*x) • D+(H+ (-t*x) • D) = (2:ℝ) • H := by
    rw [neg_mul,neg_smul,add_add_add_comm,add_neg_cancel,add_zero,two_smul]
  rw [mix_add,mix_add,mix_scale,mix_scale,he,he',hsum,
    show s*(1+t)+s*(1+ -t) = 2*s by ring,cost_scale hx hi.linear hh,
    mul_pow,← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_assoc] at hmid
  rw [hcost,hcost,hcost,zero_smul,add_zero]
  exact le_of_mul_le_mul_left hmid (by positivity)

end BCHM.Session1.Loss
end
