module

public import BCHM.Session1.DegreeFree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Comparison of volumes on a generically finite cover. No separability or
positivity of the pullback in the ample cone is required. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Pointwise Topology
universe u
namespace BCHM.Session1.Degree
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {D H : Divisor X} {G : Divisor Y}
  {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

open Module
variable {ρ : Y.S ⟶ U.S} {n : ℕ}

private lemma shift_limit (n b : ℕ) :
    Tendsto (fun p : ℕ => ((p+b : ℕ) : ℝ)^n / (p : ℝ)^n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (b : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at ht
  have hh := ht.pow n
  rw [one_pow] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [← div_pow,Nat.cast_add,add_div,div_self (Nat.cast_ne_zero.mpr hp.ne' : (p : ℝ) ≠ 0)]

theorem volume_limit [Algebra X.F Y.F] [IsScalarTower k X.F Y.F] [Module.Finite X.F Y.F]
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hpx : IsHProjective X.toSpec) (hpy : IsHProjective Y.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ)
    (dx : topologicalKrullDim X.S = n) (dy : topologicalKrullDim Y.S = n)
    (hd : IntegralAmple π D) {A : Submodule k X.F} (ha : Generating D A)
    {c : Y.F} (hc : c ≠ 0) (hg : Free G (liftSpace c A))
    {F : Divisor Y} (hf : IntegralAmple ρ F) {B : Submodule k Y.F} (hb : Generating F B) :
    Tendsto (fun p : ℕ => volume n (p • G + F) / (p : ℝ)^n) atTop
      (𝓝 ((finrank X.F Y.F : ℝ) * volume n D)) := by
  let d := finrank X.F Y.F
  let L := (d : ℝ) * volume n D
  obtain ⟨u,hu',hu0,_⟩ := hb.generates (genericPoint Y.S)
  obtain ⟨b,hbnd⟩ := sandwich hc ha.fg hb.fg ha.clears hb.clears hu' hu0
  have ht := ha.growth hx hpx hu hπ (volume_spec hx hu hπ dx hd).2
  have hl (p : ℕ) (hp : 0 < p) :
      Tendsto (fun m : ℕ => (d : ℝ) * finrank k (A^(m*p) : Submodule k X.F) / (m : ℝ)^n)
        atTop (𝓝 (L * (p : ℝ)^n)) := by
    simp only [L,mul_assoc,mul_div_assoc]
    exact (growth_multiple hp ht).const_mul _
  have hs (p : ℕ) (hp : 0 < p) :
      L * (p : ℝ)^n ≤ volume n (p • G + F) ∧
        volume n (p • G + F) ≤ L * ((p+b : ℕ) : ℝ)^n := by
    have hh := (hg.pow hp).add_ample hy hu hf
    have hi := ((hg.pow hp).mul hb).growth hy hpy hu hρ (volume_spec hy hu hρ dy hh).2
    constructor
    · apply le_of_tendsto_of_tendsto (hl p hp) hi
      filter_upwards [hbnd p] with m hm
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hm.1
    · apply le_of_tendsto_of_tendsto hi (hl (p+b) (by omega))
      filter_upwards [hbnd p] with m hm
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hm.2
  have hv := (shift_limit n b).const_mul L
  rw [mul_one] at hv
  refine (tendsto_const_nhds (x := L)).squeeze' hv ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with p hp
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ)^n)).mpr (hs p hp).1
  · filter_upwards [eventually_gt_atTop 0] with p hp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hs p hp).2 (by positivity)

end BCHM.Session1.Degree
end
