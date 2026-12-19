module

public import BCHM.Session2.AxisStalk
public import BCHM.Session2.ResolutionPencilPatch
import BCHM.Session2.Lattice
import BCHM.Session2.Sections
import BCHM.Session2.LocalOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Congruences of sections in a local equation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open PencilReturn Lattice
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {P : Prime X}
  {u v w t : X.F} {D : Divisor X} {n : ℕ}

abbrev evalAt {x : X.S} := algebraMap (X.S.presheaf.stalk x) X.S.functionField

theorem memAt (hx : IsNormal X.S) (h : P.val ⤳ x)
    (a : X.S.presheaf.stalk x) :
    a ∈ (atPrime h).asIdeal ↔ evalAt a = 0 ∨ 1 ≤ ord P (evalAt a) := by
  let b := X.S.presheaf.stalkSpecializes h a
  change b ∈ IsLocalRing.maximalIdeal _ ↔ _
  have := primeDVR hx P
  rw [← show evalAt b = evalAt a from specializeVal h a]
  by_cases hb : b = 0
  · simp [hb]
  have hne : evalAt b ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective (X.S.presheaf.stalk P.val) X.S.functionField)).mpr hb
  simp only [hne,false_or]
  exact Scheme.mem_maximalIdeal_iff_one_le_ord hb

theorem equationOrder (he : LocalEquation D x t) (h : P.val ⤳ x) (hz : D P = 0) :
    ord P t = 0 := by
  obtain ⟨V,hV,_,he⟩ := he
  exact_mod_cast (he P (h.mem_open V.isOpen hV)).symm.trans hz

theorem memDiff (hx : IsNormal X.S) (h : P.val ⤳ x)
    (ht : t ≠ 0) (ho : ord P t = 0)
    {a b : X.S.presheaf.stalk x} (ha : evalAt a = t*u) (hb : evalAt b = t*v) :
    a-b ∈ (atPrime h).asIdeal ↔ Same P u v := by
  rw [memAt hx h,map_sub,ha,hb,← mul_sub]
  by_cases e : u = v
  · simp [Same,e]
  rw [ord,Scheme.ord_mul ht (sub_ne_zero.mpr e),show X.S.ord t P.val = 0 from ho,zero_add]
  simp [Same,e,ht,ord,sub_eq_zero]

theorem sameSymm (hx : IsNormal X.S) (h : Same P u v) : Same P v u :=
  Same.compare (Or.inl rfl) h hx

theorem sameTrans (hx : IsNormal X.S) (h : Same P u v) (h' : Same P v w) : Same P u w :=
  h.compare (sameSymm hx h') hx

theorem samePower (hx : IsNormal X.S) (h : Same P u v) (hu : Reg P.val u)
    (m : ℕ) : Same P (u^m) (v^m) := by
  have := primeDVR hx P
  have hv : Reg P.val (u-v) := by
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    rcases h with h|h
    · simp [h]
    exact zero_le_one.trans h
  obtain ⟨a,ha⟩ := hu
  obtain ⟨c,hc⟩ := hv
  let b := a-c
  have hb : evalAt b = v := by simp [evalAt,b,ha,hc]
  let I := (atPrime (specializes_refl P.val)).asIdeal
  have hq : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b := by
    apply Ideal.Quotient.eq.mpr
    refine (memDiff hx (specializes_refl P.val) one_ne_zero (by simp [ord]) ?_ ?_).mpr h
    · simpa using ha
    · simpa using hb
  have hq' : Ideal.Quotient.mk I (a^m) = Ideal.Quotient.mk I (b^m) := by
    rw [map_pow,map_pow,hq]
  refine (memDiff hx (specializes_refl P.val) one_ne_zero (by simp [ord]) ?_ ?_).mp
    (Ideal.Quotient.eq.mp hq')
  · simpa [evalAt] using congrArg (·^m) ha
  · rw [map_pow,hb,one_mul]

theorem regAt (hx : IsNormal X.S) (h : P.val ⤳ x)
    (hu : Local D x u) (hz : D P = 0) : Reg P.val u := by
  have := primeDVR hx P
  apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
  rcases hu with he|hu
  · simp [he]
  have he := hu P h
  rw [hz,add_zero] at he
  exact_mod_cast he

end BCHM.Comparison.Axis
end
