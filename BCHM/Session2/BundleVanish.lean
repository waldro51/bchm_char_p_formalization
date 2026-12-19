module

public import BCHM.Session2.BundleEnd
import BCHM.Session2.PencilTerm
import BCHM.Session2.Lattice
public import BCHM.Session2.Primitive
import BCHM.Session2.LocalOrders
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the complement of the opposite chart a regular polynomial
reduces to its constant term. Use a local Cartier multiple so that a
positive-degree term has a power divisible by the local coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel
open Lattice PencilExpansion Primitive
variable {k : Type u} [Field k] {S Y : Variety k} {N : Divisor S}

theorem powerVanish (hn : IsNormal Y.S) {y : Y.S} {a b v : Y.F}
    (ha : Reg y a) (hb : Reg y b) (hb' : ¬Reg y b⁻¹)
    {d j : ℕ} (hd : 0 < d) (hj : 0 < j) (he : v ^ d = a * b^j) :
    v ∈ van y := by
  have hu : Reg y (v^d) := he.symm ▸ (ringAt y).mul_mem ha ((ringAt y).pow_mem hb _)
  have hr : Reg y v := regOfLocal hn (localRoot hd (by simpa using localOfReg hu))
  obtain ⟨u,hu⟩ := hr
  refine ⟨u,?_,hu⟩
  change u ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  intro h
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp h
  let w := algebraMap _ Y.S.functionField r
  have hw : v*w = 1 := by unfold w; rw [← hu,← map_mul,hr,map_one]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hi : b⁻¹ = a * b^l * w^d := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc,mul_left_comm,← pow_succ',← he,← mul_pow,hw,one_pow]
  apply hb'
  rw [hi]
  exact (ringAt y).mul_mem ((ringAt y).mul_mem ha ((ringAt y).pow_mem hb _))
    ((ringAt y).pow_mem (show w ∈ ringAt y from ⟨r,rfl⟩) d)

namespace Prebundle
variable (B : Prebundle N) (σ : Bool)

theorem adjusted (hn : IsNormal S.S) {x : S.S} {d : ℕ} {w : S.F} {V : S.S.Opens}
    (hd : 0 < d) (hw : w ≠ 0) (hx : x ∈ V)
    (he : ∀ P : Prime S, P.val ∈ V → (ord P w : ℝ) = -(sign σ : ℝ) * d * N P)
    {j : ℕ} {c : S.F} (hc : Local ((sign σ * (j : ℤ)) • N) x c) :
    Reg x (c^d * (w^j)⁻¹) := by
  by_cases h0 : c = 0
  · subst c
    rw [zero_pow hd.ne',zero_mul]
    exact (ringAt x).zero_mem
  apply regOfLocal hn
  refine .inr fun P hp => ?_
  have h := hc.resolve_left h0 P hp
  rw [ord,Scheme.ord_mul (pow_ne_zero _ h0) (inv_ne_zero (pow_ne_zero _ hw)),Scheme.ord_pow,
    Scheme.ord_inv,Scheme.ord_pow,Int.cast_add,Int.cast_neg,Int.cast_mul,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,Finsupp.zero_apply,add_zero]
  rw [← show ord P w = Scheme.ord w P.val from rfl,he P (hp.mem_open V.isOpen hx)]
  simp only [Finsupp.smul_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,ord] at h
  convert mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h using 1
  ring

theorem termVanish (hn : IsNormal S.S) {y : B.T.S} (hy : y ∉ B.chart (!σ))
    {j : ℕ} (hj : 0 < j) {c : S.F}
    (hc : Local ((sign σ * (j : ℤ)) • N) (B.π y) c) :
    B.ι c * B.t σ ^ j ∈ van y := by
  obtain ⟨d,w,V,hd,hw,hv,he,h⟩ := B.coords σ (B.π y)
  have ha := restrictAt (x := y) (B.pull _) (adjusted σ hn hd hw hv he hc)
  apply powerVanish B.normal ha ((h y hv).1.mp (B.covers σ hy))
    (fun hr => hy ((h y hv).2.mpr hr)) hd hj
  rw [map_mul,map_inv₀,map_pow,map_pow,mul_pow,mul_pow,
    ← pow_mul,← pow_mul,mul_comm j d,mul_assoc,inv_mul_cancel_left₀]
  exact pow_ne_zero _ ((map_ne_zero B.ι).mpr hw)

end Prebundle
end BCHM.Comparison.BundleModel
end
