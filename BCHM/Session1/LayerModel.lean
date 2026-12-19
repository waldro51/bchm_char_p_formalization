module

public import BCHM.Session1.LayerPick
public import BCHM.Session1.LayerDetect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! From growth of a multigraded system and its restriction to a curve,
derive the midpoint inequality with a prescribed vanishing order. -/
@[expose] public noncomputable section
open AlgebraicGeometry Filter IsLocalRing
open scoped Pointwise Classical Topology
universe u
namespace BCHM.Session1.Loss
open Brunn
variable {k R F K : Type u} [Field k] [CommRing R] [Field F] [Field K]
  [Algebra k R] [Algebra k F] [Algebra k K] {r d : ℕ} {X : Variety k}
  {E : Fin r → Divisor X} {I : (Fin (d+1) → Divisor X) → ℝ} {C : Curve X}
  {A : Fin r → Submodule k R} {p : R →ₐ[k] K} {f : R →ₐ[k] F}
  {q a b : ℝ} {c : Fin r → ℕ}

/-- Each positive multidegree provides sections, normalized by a local frame. -/
structure Model (p : R →ₐ[k] K) (f : R →ₐ[k] F) (A : Fin r → Submodule k R)
    (E : Fin r → Divisor X) (I : (Fin (d+1) → Divisor X) → ℝ) (C : Curve X) (q : ℝ) : Prop where
  fg : ∀ i, (A i).FG
  one : ∀ i, 1 ∈ A i
  real : ∀ i, RCartier (E i)
  localizes : ∀ x, (∀ i, 0 < x i) → Clears p (grid A x)
  fraction : ∀ x, (∀ i, 0 < x i) → Degree.Clears ((grid A x).map f.toLinearMap)
  ambient : ∀ x, (∀ i, 0 < x i) → Rate (d+1) (grid A x)
    (diag I (mix E (weights x)) / ((d+1).factorial:ℝ))
  restricted : ∀ x, (∀ i, 0 < x i) → Rate 1 ((grid A x).map p.toLinearMap)
    (q * degree C (mix E (weights x)))

def layer (p : R →ₐ[k] K) (A : Fin r → Submodule k R) (c x : Fin r → ℕ) (s : ℕ) :=
  grid A (fun i => x i - s*c i) * vanish p (grid A c)^s

lemma layer_mul (p : R →ₐ[k] K) (A : Fin r → Submodule k R) {x y : Fin r → ℕ}
    {s t : ℕ} (hx : ∀ i, s*c i < x i) (hy : ∀ i, t*c i < y i) :
    layer p A c x s * layer p A c y t = layer p A c (x+y) (s+t) := by
  unfold layer
  rw [mul_mul_mul_comm,← grid_add,← pow_add]
  congr 2
  ext i
  simp only [Pi.add_apply,add_mul]
  have := hx i
  have := hy i
  omega

lemma bound_of_rates (hf : Function.Injective f) (h : ProductBound k F (d+1))
    (p : R →ₐ[k] K) (A : Fin r → Submodule k R)
    (hr : ∀ x s, 0 < s → (∀ i, s*c i < x i) →
      (layer p A c x s).FG ∧ Degree.Clears ((layer p A c x s).map f.toLinearMap) ∧
      Rate (d+1) (layer p A c x s) (cost I C a b (mix E (weights x)) s)) :
    IntegralBound E c I C a b := by
  intro x y s t hs ht hx hy
  obtain ⟨h₁,_,h₁'⟩ := hr x s hs hx
  obtain ⟨h₂,_,h₂'⟩ := hr y t ht hy
  obtain ⟨_,h₃,h₃'⟩ := hr (x+y) (s+t) (by omega) (fun i => by
    rw [Pi.add_apply,add_mul]; exact Nat.add_lt_add (hx i) (hy i))
  rw [← layer_mul p A hx hy] at h₃ h₃'
  rw [Submodule.map_mul] at h₃
  refine h.limit (h₁.map _) (h₂.map _) h₃ ((rate_map f hf _).mpr h₁')
    ((rate_map f hf _).mpr h₂') ?_
  rw [← Submodule.map_mul]
  exact (rate_map f hf _).mpr h₃'

lemma clears_product (U V : Submodule k F) (hu : 1 ∈ U) (hv : Degree.Clears V) {s : ℕ}
    (hv' : V ≠ ⊥) (hs : 0 < s) : Degree.Clears (U*V^s) := by
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  refine clears_shift hv (pow_ne_zero l hy') (fun x hx => ?_)
  rw [pow_succ]
  simpa only [one_mul] using Submodule.mul_mem_mul hu
    (Submodule.mul_mem_mul (V.pow_mem_pow hy l) hx)

variable [IsLocalRing R] [IsNoetherianRing R] [IsAlgClosed k]

theorem Model.bound (hm : Model p f A E I C q)
    (hx : IsNormal X.S) (hf : Function.Injective f) (hr : ∀ x ∈ maximalIdeal R, p x = 0)
    (hd : ringKrullDim R = d) (hd' : 0 < d) (hq : 0 < q) (h : ProductBound k F (d+1)) :
    ∃ (c : Fin r → ℕ) (a b : ℝ), 0 < a ∧ IntegralBound E c I C a b := by
  have hne : ringKrullDim R ≠ 0 := hd ▸ (by positivity : (d : WithBot ℕ∞) ≠ 0)
  obtain ⟨c,hc,hc',hV,hk⟩ := pick f hf hne p hr A hm.fg hm.one
    (hm.localizes _ (fun _ => Nat.zero_lt_one)) (hm.fraction _ (fun _ => Nat.zero_lt_one))
  let W := grid A c
  let V := vanish p W
  have hV' : V.map f.toLinearMap ≠ ⊥ := by
    intro hz
    have hz' := Submodule.map_injective_of_injective (f := f.toLinearMap) hf
      (hz.trans (Submodule.map_bot _).symm)
    apply max_ne_bot hne
    rw [← hc']
    exact Submodule.span_eq_bot.mpr (fun z hz => (Submodule.mem_bot k).mp
      (hz' ▸ (show z ∈ V from hz)))
  have hw := grid_fg hm.fg c
  have hv : V ≤ W := inf_le_left
  obtain ⟨b,hb⟩ := rate_subspace f hf hw hv (hm.ambient c hc)
  obtain ⟨u,hu,hu'⟩ := colength_growth R hd
  let G := mix E (weights c)
  let w := diag I G / ((d+1).factorial:ℝ)
  refine ⟨c,u*q,w-b-u*q*degree C G,mul_pos hu hq,bound_of_rates hf h p A ?_⟩
  intro x s hs hxs
  let y := fun i => x i - s*c i
  have hy : ∀ i, 0 < y i := fun i => Nat.sub_pos_of_lt (hxs i)
  have he : x = y + (fun i => s*c i) :=
    funext fun i => (Nat.sub_add_cancel (hxs i).le).symm
  have hW : grid A x = grid A y * W^s := by
    rw [he,grid_add,grid_scale]
  have hG : mix E (weights x) = mix E (weights y) + (s:ℝ) • G := by
    rw [he,weights_add,mix_add,show weights (fun i => s*c i) = (s:ℝ) • weights c by
      ext i; simp [weights],mix_scale]
  refine ⟨(grid_fg hm.fg y).mul ((finite_of_le hw hv).pow s),?_,?_⟩
  · unfold layer
    rw [Submodule.map_mul,Submodule.map_pow]
    exact clears_product ((grid A y).map f.toLinearMap) (V.map f.toLinearMap) ⟨1,grid_one hm.one y,map_one f⟩ hV hV' hs
  have ht := hm.ambient x (fun i => (Nat.zero_le _).trans_lt (hxs i))
  rw [hW] at ht
  have hk' : ∀ᶠ j : ℕ in atTop, vanish p (grid A y ^ j) * W ≤ grid A y ^ j * V := by
    filter_upwards with j
    rw [← grid_scale]
    exact hk _
  have hl := volume_loss f hf p (grid_fg hm.fg y) (grid_one hm.one y)
    (hm.localizes y hy) hw hv (grid_one hm.one c) hc' hr hk' (hm.fraction c hc) hV
    (hm.restricted y hy) hu' (hm.ambient c hc) hb hs ht
  unfold cost
  rw [show degree C (mix E (weights x)) = degree C (mix E (weights y)) + s*degree C G by
    rw [hG,linearDegree hx C _ _ _ (mix_real hm.real _) (mix_real hm.real _)]]
  convert hl using 1
  · rfl
  unfold w G
  rw [pow_succ]
  ring

end BCHM.Session1.Loss
end
