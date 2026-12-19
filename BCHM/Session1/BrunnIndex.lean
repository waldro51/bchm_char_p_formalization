module

public import BCHM.Session1.BrunnReal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The index inequality, via the midpoint inequality on a line in the ample cone. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Brunn
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {n : ℕ}
  {I : (Fin (n+2) → Divisor X) → ℝ} {H D : Divisor X}

private lemma neg_tendsto : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg

lemma curvature {a b c : ℝ} (f : ℝ → ℝ) (hf : Tendsto f (𝓝 0) (𝓝 c))
    (h : ∀ᶠ t : ℝ in 𝓝 0, (a+t*b+t^2*f t) * (a+(-t)*b+(-t)^2*f (-t)) ≤ a^2) :
    2*a*c ≤ b^2 := by
  let g := fun t : ℝ => a * (f t + f (-t)) + t*b*(f (-t)-f t) + t^2*f t*f (-t)
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hn : Tendsto (fun t : ℝ => f (-t)) (𝓝 0) (𝓝 c) := hf.comp neg_tendsto
  have hg : Tendsto g (𝓝 0) (𝓝 (2*a*c)) := by
    have hz := (((hf.add hn).const_mul a).add ((ht.mul_const b).mul (hn.sub hf))).add
      (((ht.pow 2).mul hf).mul hn)
    convert hz using 2
    ring
  apply le_of_tendsto (hg.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h] with t hl hne
  have hpos : 0 < t^2 := sq_pos_of_ne_zero hne
  apply le_of_mul_le_mul_left _ hpos
  unfold g
  linarith only [hl]

theorem ProductBound.index (hp : ProductBound k X.F (n+2))
    (hx : IsNormal X.S) (hx' : IsHProjective X.toSpec) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (dx : topologicalKrullDim X.S = n+2)
    (hi : Degree.Normalized π I) (hh : IntegralAmple π H) (hd : RCartier D) :
    2 * diag I H * ((((n:ℝ)+2)*(n+1)/2) * diag (fix (fix I D) D) H) ≤
      (((n:ℝ)+2) * diag (fix I D) H)^2 := by
  have hm : Form I := ⟨hi.linear,hi.symmetric⟩
  obtain ⟨f,hf,he⟩ := hm.second (realCartier hh.1) hd
  apply curvature f hf
  have hv := perturb hx hu hh hd
  filter_upwards [hv,neg_tendsto.eventually hv] with t ht ht'
  rw [← he,← he]
  have h := hp.real hx hx' hu hπ dx hi ht ht'
  have heq : H+t • D + (H+ -t • D) = (2:ℝ) • H := by
    rw [neg_smul,add_add_add_comm,add_neg_cancel,add_zero,two_smul]
  have he' : diag I ((2:ℝ) • H) = (2:ℝ)^(n+2) * diag I H :=
    hi.linear.smul _ (fun _ => realCartier hh.1) _
  rw [heq,he',mul_pow,← pow_mul,Nat.mul_comm, pow_mul,show (2:ℝ)^2 = 4 by norm_num,
    mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem ProductBound.nonpositive (hp : ProductBound k X.F (n+2))
    (hx : IsNormal X.S) (hx' : IsHProjective X.toSpec) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (dx : topologicalKrullDim X.S = n+2)
    (hi : Degree.Normalized π I) (hh : IntegralAmple π H) (hd : RCartier D)
    (ho : diag (fix I D) H = 0) : diag (fix (fix I D) D) H ≤ 0 := by
  have hv : 0 < diag I H := by
    unfold diag
    rw [hi.diagonal _ hh]
    exact mul_pos (by positivity) (volume_spec hx hu hπ dx hh).1
  have h := hp.index hx hx' hu hπ dx hi hh hd
  rw [ho,mul_zero,zero_pow (by decide : 2 ≠ 0)] at h
  by_contra! h'
  exact (not_lt.mpr h) (by positivity)

end BCHM.Session1.Brunn
end
