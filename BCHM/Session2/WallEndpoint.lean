module

import BCHM.Session2.WallPolar

public import BCHM.Session2.WallMonomialLift
import BCHM.Session2.BundlePositive
import BCHM.Session2.Joint
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Sections
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local inverse sections in the two charts of the bundle. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint.Coordinates
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p i} {ν : Normalization (R.E i.castSucc) Y}
  (A : Coordinates G T ν) {x : A.U.T.S} {l : ℕ} {s : G.G.F}

theorem pullInverse (hs : GeneratesAt G.H l s (A.U.π x)) :
    Local (-(l • A.H)) x (A.U.ι s)⁻¹ := by
  have h : Local (-(l • G.H)) (A.U.π x) s⁻¹ := by
    obtain ⟨_,V,hv,he⟩ := hs
    refine .inr fun P hP => ?_
    have h := he P (hP.mem_open V.isOpen hv)
    rw [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,Scheme.ord_inv,Int.cast_neg]
    unfold ord at h
    linarith
  have hr : Restriction A.U.π (-(l • G.H)) (-(l • A.H)) := by
    simpa using restrictionSub (restrictionNat A.pol 0) (restrictionNat A.pol l)
  simpa using A.U.pullLocal G.normal hr h

theorem nearZero (hs : GeneratesAt G.H l s (A.U.π x)) (hx : x ∈ A.U.U₀) (n : ℕ) :
    Local (-(l • (A.H+n • A.U.Zᵢ.divisor))) x (A.U.ι s)⁻¹ := by
  refine .inr fun P hP => ?_
  have hz : A.U.Zᵢ ≠ P := by
    rintro rfl
    have h : x ∈ A.U.Zᵢ.locus := specializes_iff_mem_closure.mp hP
    rw [A.U.axes.2] at h
    exact h hx
  have h := (A.pullInverse hs).resolve_left (inv_ne_zero ((map_ne_zero _).mpr hs.1)) P hP
  simpa [Prime.divisor,hz] using h

theorem chiInverse (pos : 0 ≤ slope D.ρ (F.v i.castSucc)) (hg : G.Valid) (hx : x ∉ A.U.U₀) :
    Local (weight C (F.v i.castSucc) • A.H - C.h • A.U.Zᵢ.divisor) x A.χ⁻¹ := by
  let v := F.v i.castSucc
  let w := weight C v
  obtain ⟨N,hn,hζ⟩ := A.U.divisor
  have hz := hg.2.2.2.2.2.1
  have h : Local (w • G.H - C.h • twist G F i) (A.U.π x) (G.z^v.1)⁻¹ := by
    refine .inr fun Q _ => ?_
    have he := hz.2 Q
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,zsmul_eq_mul] at he
    have hw : (w:ℝ) = (C.h:ℝ)*v.2+(C.l:ℝ)*v.1 := by
      exact weight_real C v pos
    rw [ord,Scheme.ord_inv,Scheme.ord_pow]
    simp only [twist,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
    push_cast
    unfold ord at he
    rw [hw,← he]
    unfold v
    exact le_of_eq (by ring)
  have ha := A.U.pullLocal G.normal
    (restrictionSub (restrictionNat A.pol w) (restrictionNat hn C.h)) (y := x) h
  have hb : Local (C.h • N - C.h • A.U.Zᵢ.divisor) x (A.U.ζ^C.h)⁻¹ := by
    refine .inr fun Q hQ => ?_
    have he : A.U.Z₀ ≠ Q := by
      rintro rfl
      have h' : x ∈ A.U.Z₀.locus := specializes_iff_mem_closure.mp hQ
      rw [A.U.axes.1] at h'
      have hc : x ∈ A.U.U₀ ⊔ A.U.Uᵢ := by rw [A.U.cover]; exact trivial
      exact h' (hc.resolve_left hx)
    have hζ' := hζ.2 Q
    rw [Finsupp.add_apply,Finsupp.sub_apply,show A.U.Z₀.divisor Q = 0 by
      simp [Prime.divisor,he]] at hζ'
    rw [ord,Scheme.ord_inv,Scheme.ord_pow]
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
    push_cast
    unfold ord at hζ'
    rw [← hζ']
    exact le_of_eq (by ring)
  rw [map_inv₀,map_pow] at ha
  rw [χ,mul_inv_rev]
  convert localMul ha hb using 1
  unfold w v
  abel

theorem nearInfinity (pos : 0 ≤ slope D.ρ (F.v i.castSucc)) (hg : G.Valid) (hs : GeneratesAt G.H l s (A.U.π x))
    (hx : x ∉ A.U.U₀) (n : ℕ) :
    Local (-(l • (A.H+(n*C.h) • A.U.Zᵢ.divisor))) x
      ((A.U.ι s)^(1+n*weight C (F.v i.castSucc))*A.χ^(n*l))⁻¹ := by
  have h := localMul (localPow (A.pullInverse hs) (1+n*weight C (F.v i.castSucc)))
    (localPow (A.chiInverse pos hg hx) (n*l))
  rw [inv_pow,inv_pow,← mul_inv] at h
  convert h using 1
  ext P
  simp only [Finsupp.neg_apply,Finsupp.smul_apply,Finsupp.add_apply,Finsupp.sub_apply,nsmul_eq_mul]
  push_cast
  ring

end BCHM.Comparison.WallChart.Joint.Coordinates
end
