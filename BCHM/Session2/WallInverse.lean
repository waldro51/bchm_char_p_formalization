module

public import BCHM.Session2.WallScale
import BCHM.Session2.PencilTranscendence
import Mathlib.Tactic.Abel
public import BCHM.Session2.WallPolar
import BCHM.Session2.Primitive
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

/-! Inverting the leading generator near the infinity section. -/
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

def leading (m : ℕ) (s : G.G.F) : L.U.T.F :=
  (L.U.ι s)^weight C (F.v o.castSucc) *
    (L.U.ζ^C.h * L.U.ι G.z ^ (F.v o.castSucc).1)^m

theorem leading_ne (m : ℕ) {s : G.G.F} (hs : s ≠ 0) (hg : G.Valid) :
    L.leading m s ≠ 0 := by
  obtain ⟨N,_,ht⟩ := L.U.divisor
  exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hs)) (pow_ne_zero _
    (mul_ne_zero (pow_ne_zero _ ht.1)
      (pow_ne_zero _ ((map_ne_zero _).mpr hg.2.2.2.2.2.1.1))))

theorem leading_mul (m e n : ℕ) (s t : G.G.F) :
    L.leading (n*m+e) (s^n*t) = L.leading m s ^ n * L.leading e t := by
  rw [leading,leading,leading,map_mul,map_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,pow_add,
    ← pow_mul,Nat.mul_comm n m]
  ring

theorem vanish (pos : 0 ≤ slope D.ρ (F.v o.castSucc)) (hg : G.Valid) {x : L.U.T.S} (hx : x ∉ L.U.U₀)
    {m : ℕ} (hm : 0 < m) {s : G.G.F} (hs : GeneratesAt G.H m s (L.U.π x)) :
    (L.leading m s)⁻¹ ∈ van x := by
  let v := F.v o.castSucc
  let c := s ^ weight C v * G.z ^ (v.1*m)
  have hz := hg.2.2.2.2.2.1
  have hc₀ := mul_ne_zero (pow_ne_zero (weight C v) hs.1) (pow_ne_zero (v.1*m) hz.1)
  have hc : Local (-((C.h*m) • twist G F o)) (L.U.π x) c⁻¹ := by
    obtain ⟨hs,V,hV,he⟩ := hs
    refine .inr fun Q hQ => ?_
    have h₁ := he Q (hQ.mem_open V.isOpen hV)
    have h₂ := hz.2 Q
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,zsmul_eq_mul] at h₂
    have hh : (weight C v:ℝ) = (C.h:ℝ)*v.2+(C.l:ℝ)*v.1 := by
      exact weight_real C v pos
    unfold c
    rw [ord,Scheme.ord_inv,Scheme.ord_mul (pow_ne_zero _ hs) (pow_ne_zero _ hz.1),
      Scheme.ord_pow,Scheme.ord_pow]
    simp only [twist,Finsupp.neg_apply,Finsupp.smul_apply,Finsupp.sub_apply,nsmul_eq_mul]
    push_cast
    unfold ord at h₁ h₂
    rw [hh,← h₂]
    unfold v at *
    apply le_of_eq
    linear_combination ((C.h:ℝ)*(F.v o.castSucc).2+(C.l:ℝ)*(F.v o.castSucc).1)*h₁
  obtain ⟨N,hn,hζ⟩ := L.U.divisor
  have hu : Restriction L.U.π (-((C.h*m) • twist G F o)) (-((C.h*m) • N)) := by
    simpa using restrictionSub (restrictionNat hn 0) (restrictionNat hn (C.h*m))
  have hb := L.U.pullLocal G.normal hu (y := x) hc
  have he : (L.leading m s)⁻¹ = L.U.ι c⁻¹ * (L.U.ζ^(C.h*m))⁻¹ := by
    simp only [leading,c,v,map_inv₀,map_pow,map_mul,mul_inv,mul_pow,← pow_mul]
    ring
  have hZ : L.U.Zᵢ.val ⤳ x := specializes_iff_mem_closure.mpr
    (show x ∈ L.U.Zᵢ.locus by rw [L.U.axes.2];exact hx)
  have h₀ : x ∈ L.U.Uᵢ := by
    have h : x ∈ L.U.U₀ ⊔ L.U.Uᵢ := by rw [L.U.cover];trivial
    exact Or.resolve_left h hx
  have hb' (Q : Prime L.U.T) (hQ : Q.val ⤳ x) :
      ((C.h*m:ℕ):ℝ)*L.U.Zᵢ.divisor Q ≤ (ord Q (L.leading m s)⁻¹ : ℝ) := by
    have ht := hb.resolve_left ((map_ne_zero _).mpr (inv_ne_zero hc₀)) Q hQ
    have hne : L.U.Z₀ ≠ Q := by
      intro e
      have hmem : x ∈ L.U.Z₀.locus := by rw [e];exact specializes_iff_mem_closure.mp hQ
      rw [L.U.axes.1] at hmem
      exact hmem h₀
    have hq := hζ.2 Q
    rw [Finsupp.add_apply,Finsupp.sub_apply,
      show L.U.Z₀.divisor Q = 0 by simp [Prime.divisor,hne]] at hq
    rw [he,ord,Scheme.ord_mul ((map_ne_zero _).mpr (inv_ne_zero hc₀))
      (inv_ne_zero (pow_ne_zero _ hζ.1)),Scheme.ord_inv,Scheme.ord_pow]
    simp only [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,ord] at ht hq
    push_cast at *
    rw [← hq]
    linarith
  apply vanOfPrime L.U.normal hZ
  · apply regOfLocal L.U.normal
    refine .inr fun Q hQ => ?_
    rw [Finsupp.zero_apply,add_zero]
    exact le_trans (mul_nonneg (Nat.cast_nonneg _) (by
      simp [Prime.divisor,Finsupp.single_apply];split <;> simp)) (hb' Q hQ)
  apply (atPrime L.U.normal (inv_ne_zero (L.leading_ne m hs.1 hg))).mpr
  have h := hb' _ hZ
  rw [show L.U.Zᵢ.divisor L.U.Zᵢ = 1 by simp [Prime.divisor],mul_one] at h
  have hpos := Nat.mul_pos C.positive hm
  exact_mod_cast le_trans (show (1:ℝ) ≤ (C.h*m:ℕ) by exact_mod_cast hpos) h

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
