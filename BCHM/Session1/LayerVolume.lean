module

public import BCHM.Session1.LayerRate
public import BCHM.Session1.LayerSamuel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The loss in the leading term on imposing linearly many orders of
vanishing along a curve. -/
@[expose] public noncomputable section
open Module Filter IsLocalRing
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss
variable {k R F K : Type u} [Field k] [CommRing R] [Field F] [Field K]
  [Algebra k R] [Algebra k F] [Algebra k K]
  {n s : ℕ} {v w b u a : ℝ} {A B W V : Submodule k R}

lemma Rate.twist_local (h : Rate n A v)
    (f : R →ₐ[k] F) (hf : Function.Injective f) (ha : A.FG)
    (hc : Degree.Clears (A.map f.toLinearMap)) (hb : B.FG) (hb' : 1 ∈ B) (hs : 0 < s) :
    Tendsto (fun m : ℕ => (finrank k (B*A^(m*s) : Submodule k R) : ℝ) / (m:ℝ)^n)
      atTop (𝓝 (v*(s:ℝ)^n)) := by
  have ht := ((rate_map f hf _).mpr h).twist (ha.map f.toLinearMap) hc (hb.map f.toLinearMap)
    ⟨1,hb',map_one f⟩
  refine (growth_multiple hs ht).congr fun m => ?_
  rw [mul_comm B,← Submodule.map_pow,← Submodule.map_mul,
    (Submodule.equivMapOfInjective f.toLinearMap hf _).finrank_eq]

lemma loss_slope [IsLocalRing R]
    (hu : Tendsto (fun m : ℕ => (colength R m : ℝ) / (m:ℝ)^n) atTop (𝓝 u))
    (hs : 0 < s) (L : ℕ) (v : ℝ) :
    Tendsto (fun m : ℕ => ((m:ℝ)-L) * (colength R (m*s) * v) / (m:ℝ)^(n+1))
      atTop (𝓝 (u * (s:ℝ)^n * v)) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (L:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at ht
  have hh := ht.mul ((growth_multiple hs hu).mul_const v)
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [pow_succ]
  have hm' : (0:ℝ) < m := by positivity
  field_simp
  <;> ring

theorem volume_loss [IsLocalRing R] [IsNoetherianRing R]
    (f : R →ₐ[k] F) (hf : Function.Injective f) (p : R →ₐ[k] K)
    (ha : A.FG) (ha' : 1 ∈ A) (h : Clears p A) (hw : W.FG) (hv : V ≤ W)
    (hw' : 1 ∈ W) (hi : Ideal.span (↑V : Set R) = maximalIdeal R)
    (hr : ∀ x ∈ maximalIdeal R, p x = 0)
    (hk : ∀ᶠ j : ℕ in atTop, vanish p (A^j) * W ≤ A^j*V)
    (hW : Degree.Clears (W.map f.toLinearMap)) (hV : Degree.Clears (V.map f.toLinearMap))
    (hl : Rate 1 (A.map p.toLinearMap) v)
    (hu : Tendsto (fun m : ℕ => (colength R m : ℝ) / (m:ℝ)^n) atTop (𝓝 u))
    (rw' : Rate (n+1) W w) (rv : Rate (n+1) V b)
    (hs : 0 < s) (r : Rate (n+1) (A*W^s) a) :
    Rate (n+1) (A*V^s) (a - ((w-b)*(s:ℝ)^(n+1) + u*(s:ℝ)^n*v)) := by
  have ht : Tendsto (fun m : ℕ => (imageRank p (A^m) : ℝ) / m) atTop (𝓝 v) := by
    unfold Rate at hl
    refine hl.congr fun m => ?_
    rw [imageRank,Submodule.map_pow,pow_one]
  obtain ⟨L,hL⟩ := uniform_affine f hf ha h hw hv hw' hi hr hk ht
  have haL : 1 ∈ A^L := by simpa using A.pow_mem_pow ha' L
  have tw := rw'.twist_local f hf hw hW (ha.pow L) haL hs
  have tv := rv.twist_local f hf (finite_of_le hw hv) hV (ha.pow L) haL hs
  have hfinal := (Tendsto.sub r ((tw.sub tv).add (loss_slope hu hs L v)))
  rw [← sub_mul] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop L] with m hm
  obtain ⟨c,hc⟩ := hL (m*s) (hm.trans (Nat.le_mul_of_pos_right _ hs))
  have he : gap A (W^(m*s)) (V^(m*s)) m =
      gap A (W^(m*s)) (V^(m*s)) L + ((m:ℝ)-L) * (colength R (m*s) * v) := by
    rw [hc m hm,hc L le_rfl]
    ring
  unfold gap at he
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm s m,← sub_div,← add_div,← he]
  ring

end BCHM.Session1.Loss
end
