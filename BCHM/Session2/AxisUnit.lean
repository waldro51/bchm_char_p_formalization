module

public import BCHM.Session2.AxisSame
import BCHM.Session2.BundlePositive
import BCHM.Session2.Lattice
import BCHM.Session2.Sections
import BCHM.Session2.LocalOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Generation at a point is detected on any axis through that point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open PencilReturn Lattice
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {P : Prime X}
  {u v w t : X.F} {D : Divisor X} {n : ℕ}


theorem sameGeneration (hx : IsNormal X.S) (h : P.val ⤳ x)
    (hz : D P = 0) (hs : Same P u v)
    (hu : Local (n • D) x u) (hv : GeneratesAt D n v x) : GeneratesAt D n u x := by
  have he : LocalEquation (n • D) x v⁻¹ := by
    obtain ⟨hv,V,hV,hg⟩ := hv
    refine ⟨V,hV,inv_ne_zero hv,fun Q hQ => ?_⟩
    rw [ord,Scheme.ord_inv,Int.cast_neg,Finsupp.smul_apply,nsmul_eq_mul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hg Q hQ)
  obtain ⟨a,ha⟩ := (localEqn hx he).mp hu
  have hs' : a-1 ∈ (atPrime h).asIdeal :=
    (memDiff hx h (eqn_ne he) (equationOrder he h (by simp [hz])) ha
      (by rw [map_one,inv_mul_cancel₀ hv.1])).mpr hs
  have hunit : IsUnit a := by
    by_contra hn
    have hm : a ∈ IsLocalRing.maximalIdeal _ := hn
    have hw := (IsLocalRing.maximalIdeal (X.S.presheaf.stalk x)).sub_mem hm
      (IsLocalRing.le_maximalIdeal (atPrime h).isPrime.ne_top hs')
    rw [sub_sub_cancel] at hw
    exact (show ¬ IsUnit (1:X.S.presheaf.stalk x) from hw) isUnit_one
  have hu' : u ≠ 0 := by
    intro e
    exact (hunit.map (evalAt (x := x))).ne_zero (by rw [ha,e,mul_zero])
  apply (Bundle.generator_iff hu' hu).mpr
  have hg : LocalEquation (-(n • D)) x v := by
    obtain ⟨hv,V,hV,hg⟩ := hv
    refine ⟨V,hV,hv,fun Q hQ => ?_⟩
    rw [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul]
    exact neg_eq_of_add_eq_zero_right (by rw [add_comm];exact hg Q hQ)
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hunit
  apply (localEqn hx hg).mpr
  refine ⟨b,?_⟩
  have hh := congrArg (evalAt (x := x)) hb
  rw [map_mul,ha,map_one] at hh
  rw [← inv_eq_of_mul_eq_one_right hh,mul_inv_rev,inv_inv,mul_comm]

theorem liftedAgreement (hx : IsNormal X.S) (h : P.val ⤳ x)
    (hz : D P = 0) (he : LocalEquation D x t)
    (a : X.S.presheaf.stalk x) (ha : evalAt a = t*u) (hs : Same P u v)
    {y : X.S} (hy : y ⤳ x) (hp : P.val ⤳ y)
    (b : X.S.presheaf.stalk y) (hb : evalAt b = t*v) :
    X.S.presheaf.stalkSpecializes hy a - b ∈ IsLocalRing.maximalIdeal _ := by
  have h' := (memDiff hx hp (eqn_ne he) (equationOrder he h hz)
    ((specializeVal hy a).trans ha) hb).mpr hs
  exact IsLocalRing.le_maximalIdeal (atPrime hp).isPrime.ne_top h'

end BCHM.Comparison.Axis
end
