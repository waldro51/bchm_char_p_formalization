module
public import BCHM.Session2.AdjunctionAffine
public import BCHM.Session2.TraceParameters
public import BCHM.Session2.TraceSheaf
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sections over an affine chart form a finite module. Its stalk
at a prime achieves the prescribed order for integral coefficients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] {X : Variety k} (hx : IsNormal X.S)
  {U : X.S.Opens} [Nonempty U] {D : Divisor X}
include hx

def chart (U : X.S.Opens) [Nonempty U] (D : Divisor X) : Submodule Γ(X.S,U) X.F where
  carrier := {z | On D U z}
  zero_mem' := fun _ _ => .inl rfl
  add_mem' := by
    intro a b ha hb x h
    have hn : Local D x (-b) := by simpa [Local,ord] using hb x h
    simpa only [sub_neg_eq_add] using localSub hx (ha x h) hn
  smul_mem' := by
    intro a b hb x h
    change Local D x (X.S.germToFunctionField U a * b)
    simpa using localMul (onSection a x h) (hb x h)

theorem clearAt (hu : IsAffineOpen U) {x : X.S} (h : x ∈ U) (z : X.F) (hz : Local D x z) :
    ∃ a : Γ(X.S,U), x ∈ X.S.basicOpen a ∧ a • z ∈ chart hx U D := by
  obtain ⟨V,hv,hV⟩ := onNear hz
  obtain ⟨t,ht,hxt⟩ := hu.exists_basicOpen_le (V := V) ⟨x,hv⟩ h
  have ht0 : t ≠ 0 := fun ht' => ((X.S.mem_basicOpen _ _ h).mp hxt).ne_zero (by rw [ht',map_zero])
  obtain ⟨N,hN⟩ := clearInput hx (q := 1) one_pos t ht0 (D := D) (b := z)
    (fun y hy => hV y (ht hy))
  refine ⟨t^N, (X.S.mem_basicOpen _ _ h).mpr ?_,?_⟩
  · rw [map_pow]
    exact ((X.S.mem_basicOpen _ _ h).mp hxt).pow N
  change On D U (X.S.germToFunctionField U (t^N) * z)
  rw [map_pow]
  simpa only [pow_one] using hN

theorem chartNonzero (hu : IsAffineOpen U) (D : Divisor X) :
    ∃ z ∈ chart hx U D, z ≠ 0 := by
  have hg : genericPoint X.S ∈ U := ((genericPoint_spec X.S).mem_open_set_iff U.isOpen).mpr
    (by simpa using ‹Nonempty U›)
  have hm : Local D (genericPoint X.S) 1 := by
    refine .inr (fun R hR => ?_)
    have hh : Order.coheight R.val ≤ 0 := (Order.coheight_anti
      (Scheme.le_iff_specializes.mpr hR)).trans_eq (Order.coheight_top _)
    rw [R.property] at hh
    exact (not_le.mpr zero_lt_one hh).elim
  obtain ⟨a,ha,h⟩ := clearAt hx hu hg _ hm
  refine ⟨_,h,?_⟩
  change X.S.germToFunctionField U a * 1 ≠ 0
  rw [mul_one,← X.S.algebraMap_germ_eq_germToFunctionField hg]
  exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen _ _ hg).mp ha).ne_zero

theorem chartFinite (hu : IsAffineOpen U) (D : Divisor X) :
    Module.Finite Γ(X.S,U) (chart hx U D) := by
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  obtain ⟨t,ht,ht0⟩ := chartNonzero hx hu (-D)
  let φ := Algebra.linearMap Γ(X.S,U) X.F
  let f := (LinearMap.mul Γ(X.S,U) X.F t).comp (chart hx U D).subtype
  have hf (z) : f z ∈ LinearMap.range φ := by
    exact onRegular hx (U := U) (b := t*z.val) (fun y hy => by
      simpa using localMul (ht y hy) (z.property y hy))
  let g := f.codRestrict (LinearMap.range φ) hf
  exact Module.Finite.of_injective g (fun u v h => Subtype.ext
    (mul_left_cancel₀ ht0 (show t*u.val=t*v.val from congrArg Subtype.val h)))

theorem chartOrder (hu : IsAffineOpen U) (hD : IntegralDiv D) (R : Prime X) (hr : R.val ∈ U) :
    ∃ z ∈ chart hx U D, z ≠ 0 ∧ (ord R z : ℝ) + D R = 0 := by
  have := primeStalkDVR hx R
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk R.val)
  obtain ⟨m,hm⟩ := hD R
  let t := Graphs.germ X R.val π ^ (-m)
  have ht : t ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hπ.ne_zero)
  have htr : ord R t = -m := Scheme.ord_zpow_algebraMap_irreducible hπ _
  have hloc : Local D R.val t := by
    refine .inr fun Q hQ => ?_
    obtain rfl : Q = R := Comparison.samePrime hQ
    simp [htr,hm]
  obtain ⟨a,ha,h⟩ := clearAt hx hu hr _ hloc
  have h0 : X.S.germToFunctionField U a ≠ 0 := by
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hr]
    exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen _ _ hr).mp ha).ne_zero
  refine ⟨_,h,mul_ne_zero h0 ht,?_⟩
  change (Scheme.ord (X.S.germToFunctionField U a * t) R.val : ℝ) + D R = 0
  rw [Scheme.ord_mul h0 ht,show Scheme.ord (X.S.germToFunctionField U a) R.val = 0 from
    Scheme.ord_eq_zero_of_mem_basicOpen ⟨R.val,hr⟩ ha,
    zero_add,← show ord R t = Scheme.ord t R.val from rfl,htr,hm]
  simp

theorem chartTest (hu : IsAffineOpen U) (hD : IntegralDiv D) (H : Divisor X)
    (t : X.F) (ht : t ≠ 0) (hm : ∀ z ∈ chart hx U D, t*z ∈ chart hx U H) :
    t ∈ chart hx U (H-D) := by
  apply onOfOrd
  intro R hr
  obtain ⟨z,hz,hz0,hz'⟩ := chartOrder hx hu hD R hr
  have h := (hm z hz R.val hr).resolve_left (mul_ne_zero ht hz0) R (specializes_refl _)
  unfold ord at *
  rw [Scheme.ord_mul ht hz0,Int.cast_add] at h
  rw [Finsupp.sub_apply]
  linarith only [h,hz']

end BCHM.Adjunction.Duality
end
