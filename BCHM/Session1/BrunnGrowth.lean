module

public import BCHM.Session1.Volume
public import BCHM.Session1.DegreeBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A bounded extra factor in the product of spaces costs only a fixed
shift of the grading. Thus the discrete rank inequality gives log
concavity of normalized section growth. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter Module
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Brunn
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- A fixed finite-dimensional space suffices to thicken all products. -/
def ProductBound (k F : Type u) [Field k] [CommRing F] [Algebra k F] (n : ℕ) : Prop :=
  ∃ T : Submodule k F, T.FG ∧ ∀ A B : Submodule k F, A.FG → B.FG →
    4^n * finrank k A * finrank k B ≤ finrank k ↥(A*B*T : Submodule k F)^2

theorem ProductBound.rank (h : ProductBound k F n) {A B : Submodule k F}
    (ha : A.FG) (hb : B.FG) (hab : Degree.Clears (A*B)) :
    ∃ b : ℕ, ∀ m ≥ b, 4^n * finrank k ↥(A^(m-b) : Submodule k F) *
      finrank k ↥(B^(m-b) : Submodule k F) ≤ finrank k ↥((A*B)^m : Submodule k F)^2 := by
  obtain ⟨T,ht,h⟩ := h
  obtain ⟨s,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp ht
  obtain ⟨b,w,hw,hg'⟩ := hab g
  have hT (y) (hy : y ∈ T) : w*y ∈ (A*B)^b := by
    rw [← hg] at hy
    induction hy using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact hg' j
  refine ⟨b,fun m hm => (h _ _ (ha.pow (m-b)) (hb.pow (m-b))).trans ?_⟩
  have := Module.Finite.of_fg ((ha.mul hb).pow m)
  refine Nat.pow_le_pow_left (Degree.rank_mul_injection hw ?_) 2
  intro z hz
  rw [← mul_pow] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    rw [mul_left_comm]
    have hh := Submodule.mul_mem_mul hx (hT _ hy)
    rw [← pow_add,Nat.sub_add_cancel hm] at hh
    exact hh
  · intro x y hx hy
    rw [mul_add]
    exact add_mem hx hy

theorem ProductBound.limit (h : ProductBound k F n) {A B : Submodule k F}
    (ha : A.FG) (hb : B.FG) (hab : Degree.Clears (A*B)) {a b c : ℝ}
    (fa : Tendsto (fun m : ℕ => (finrank k (A^m : Submodule k F) : ℝ) / (m : ℝ)^n) atTop (𝓝 a))
    (fb : Tendsto (fun m : ℕ => (finrank k (B^m : Submodule k F) : ℝ) / (m : ℝ)^n) atTop (𝓝 b))
    (fc : Tendsto (fun m : ℕ => (finrank k ((A*B)^m : Submodule k F) : ℝ) / (m : ℝ)^n) atTop (𝓝 c)) :
    4^n * a * b ≤ c^2 := by
  obtain ⟨d,hd⟩ := h.rank ha hb hab
  apply le_of_tendsto_of_tendsto (((growth_translate fa d).const_mul ((4 : ℝ)^n)).mul
    (growth_translate fb d)) (fc.pow 2)
  filter_upwards [eventually_ge_atTop d] with m hm
  rw [← mul_div_assoc ((4 : ℝ)^n),div_mul_div_comm,div_pow,sq ((m : ℝ)^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hd m hm

attribute [local instance] Variety.scalars
variable {X U : Variety k} {π : X.S ⟶ U.S} {D H : Divisor X}

theorem ProductBound.volume (h : ProductBound k X.F n) (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (hd : topologicalKrullDim X.S = n) (hD : IntegralAmple π D) (hH : IntegralAmple π H) :
    4^n * volume n D * volume n H ≤ volume n (D+H)^2 := by
  obtain ⟨p,hp',A,ha⟩ := ample_generating hx hu hπ hD.1 hD.2
  obtain ⟨q,hq,B,hb⟩ := ample_generating hx hu hπ hH.1 hH.2
  have hr := Nat.mul_pos hp' hq
  have ga := ha.pow hq
  have gb := hb.pow hp'
  rw [smul_smul,mul_comm q p] at ga
  rw [smul_smul] at gb
  have gc := ga.mul gb
  rw [← smul_add] at gc
  have hh := h.limit ga.fg gb.fg gc.clears
    (ga.growth hx hp hu hπ (volume_spec hx hu hπ hd (hD.multiple hr)).2)
    (gb.growth hx hp hu hπ (volume_spec hx hu hπ hd (hH.multiple hr)).2)
    (gc.growth hx hp hu hπ (volume_spec hx hu hπ hd ((hD.add hH).multiple hr)).2)
  rw [volume_scale hx hu hπ hd hD hr,volume_scale hx hu hπ hd hH hr,
    volume_scale hx hu hπ hd (hD.add hH) hr,mul_pow] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (((p*q : ℕ) : ℝ)^n)^2)
  exact (by convert hh using 1; ring)

end BCHM.Session1.Brunn
end
