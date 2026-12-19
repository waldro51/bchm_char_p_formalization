module

public import BCHM.Session2.WallPoly
import BCHM.Session2.PencilTranscendence
import Mathlib.Tactic.Abel
import BCHM.Comparison
import BCHM.Session2.BundlePositive
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.Joint
import BCHM.Session2.LocalOrders
import BCHM.Session2.PencilTerm
import BCHM.Session2.LatticeDivisor
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Polynomial expansion of a wall section on the chart at a positive interior label. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}

namespace Coordinates
variable (L : Coordinates G T ν) {n : ℤ}

theorem upper [IsAlgClosed k] (hc : Retained C) (hg : G.Valid) (n : ℤ)
    (f : X.F) (h : ∀ P : Prime X, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f:ℝ) + (n • C.P) P)
    (he : 0 ≤ ord (R.E o.castSucc) (p.pull f)) (hn : 0 ≤ ord (R.E o.succ) (p.pull f)) :
    L.Within n (p.pull f) := by
  by_cases hf : f = 0
  · rw [hf,map_zero]
    exact L.withinZero ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
  obtain ⟨l,m,hv⟩ := clear hf h
  let v := f * (C.t^l * C.u^m)
  have hp : p.pull v = p.pull f * mon C p l m := by simp [v,mon]
  have hq (a : Fin (r+1)) (ha : 0 ≤ ord (R.E a) (p.pull f)) :
      (((F.v a).1*l+(F.v a).2*m:ℕ):ℤ) ≤ ord (R.E a) (p.pull v) := by
    rw [hp,← ofLabel T.start,ord,ord,Scheme.ord_mul ((map_ne_zero _).mpr hf) (mon_ne C p l m)]
    exact le_add_of_nonneg_left ha
  obtain ⟨c,hc'⟩ := T.expand G (InitialForm.wtReg hv) _ (hq _ he)
  have hin := L.withinTerm hc hg hv (hq _ hn) hc'
  obtain ⟨M,w,_,hw,hw'⟩ := hc'
  have hdiv : p.pull f = p.pull v / mon C p l m := by rw [hp,mul_div_cancel_right₀ _ (mon_ne C p l m)]
  rw [hdiv,show v = _ from hw',map_sum,Finset.sum_div]
  refine L.withinSum _ fun i => ?_
  rw [map_sum,Finset.sum_div]
  refine L.withinSum _ fun j => ?_
  rw [map_mul,map_mul,map_pow,map_pow,mul_assoc,mul_div_assoc]
  exact hin i j (hw i j).1 (hw i j).2

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
