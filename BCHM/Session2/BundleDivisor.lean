module

import BCHM.Session1.FrameRelations
public import BCHM.Session2.BundleSection
import BCHM.Session2.PencilFrame
import BCHM.Session2.Joint
import BCHM.Session2.TraceParameters
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Primitive
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Compute the divisor of the transcendental coordinate. Its orders on
the two horizontal sections are one and minus one. On their complement
a local Cartier equation gives the remaining orders. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel
open Primitive
variable {k : Type u} [Field k] {S : Variety k} {N : Divisor S}
  {B : Prebundle N} {σ : Bool} {H : Divisor B.T}

theorem Axis.off (A : Axis B σ) (hn : IsNormal S.S)
    (P : Prime B.T) (hp : A.P ≠ P) : P.val ∈ B.chart (!σ) := by
  by_contra h
  exact hp (samePrime (specializes_iff_mem_closure.mpr (show P.val ∈ A.P.locus by
    rw [A.locus hn]
    exact h)))

theorem Axis.vertical (A : Axis B σ) (hr : Restriction B.π N H) : H A.P = 0 := by
  obtain ⟨d,hd,_,_,h⟩ := hr
  obtain ⟨a,b,_,hb,_,he⟩ := h A.P
  rw [restrictUnique hb (B.pull a),A.scalar,Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_pos.mpr hd).ne'

theorem away (hn : IsNormal S.S) (hr : Restriction B.π N H) (P : Prime B.T)
    (h₀ : P.val ∈ B.U₀) (hᵢ : P.val ∈ B.Uᵢ) : (ord P B.ζ : ℝ) = H P := by
  obtain ⟨d,w,V,hd,hw,hv,he,h⟩ := B.coords true (B.π P.val)
  have hh : ∀ Q : Prime S, Q.val ⤳ B.π P.val → (ord Q w : ℝ) = -(d:ℝ) * N Q := by
    intro Q hQ
    simpa [sign] using he Q (hQ.mem_open V.isOpen hv)
  have hw' : B.ι w ≠ 0 := (map_ne_zero _).mpr hw
  have hζ : B.ζ ≠ 0 := by simpa [Prebundle.t,sign] using B.nz true
  have h₁ := restrictionOrder hn B.π P _ hw'
    (show Local (d • N) (B.π P.val) w from .inr fun Q hQ => by
      simp [hh Q hQ,nsmul_eq_mul]) (B.pull w) (restrictionNat hr d)
  have h₂ := restrictionOrder hn B.π P _ (inv_ne_zero hw')
    (show Local (-(d • N)) (B.π P.val) w⁻¹ from .inr fun Q hQ => by
      rw [ord,Scheme.ord_inv,Int.cast_neg,← show ord Q w = Scheme.ord w Q.val from rfl]
      simp [hh Q hQ,nsmul_eq_mul])
    (Session1.restrict_inv (B.pull w) hw')
    (show Restriction B.π (-(d • N)) (-(d • H)) by
      simpa using restrictionSub (restrictionNat hr 0) (restrictionNat hr d))
  have hz := nonnegative ((h _ hv).1.mp h₀) (P := P) (specializes_refl _)
  have hi := nonnegative ((h _ hv).2.mp hᵢ) (P := P) (specializes_refl _)
  have h0 : (ord P (B.ι w * B.ζ ^ d) : ℝ) = 0 := by
    rw [ord,Scheme.ord_inv] at hi
    have e : ord P (B.ι w * B.t true ^ d) = 0 := le_antisymm (neg_nonneg.mp hi) hz
    simp only [Prebundle.t,sign,ite_true,zpow_one] at e
    exact_mod_cast e
  rw [ord,Scheme.ord_mul hw' (pow_ne_zero _ hζ),Scheme.ord_pow] at h0
  simp only [ord,Scheme.ord_inv,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,
    Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast] at h₁ h₂ h0 ⊢
  apply mul_left_cancel₀ (Nat.cast_pos.mpr hd : (0:ℝ) < d).ne'
  linarith only [h₁,h₂,h0]

theorem divisor (hn : IsNormal S.S) (hc : QCartier N) (A : Axis B true) (I : Axis B false) :
    ∃ H, Restriction B.π N H ∧ Principal (A.P.divisor - I.P.divisor + H) B.ζ := by
  obtain ⟨H,hr⟩ := PencilExpansion.restrictDominant B.π B.ι B.pull hn hc
  have hζ : B.ζ ≠ 0 := by simpa [Prebundle.t,sign] using B.nz true
  have hne : A.P ≠ I.P := fun e => A.outside (show A.P.val ∈ B.Uᵢ by rw [e]; exact I.inside)
  refine ⟨H,hr,hζ,fun P => ?_⟩
  by_cases ha : A.P = P
  · subst P
    have h : ord A.P B.ζ = 1 := by simpa [Prebundle.t,sign] using A.orderOne hn
    simp [h,Prime.divisor,hne.symm,A.vertical hr]
  by_cases hi : I.P = P
  · subst P
    have h : -ord I.P B.ζ = 1 := by
      simpa [Prebundle.t,sign,ord,Scheme.ord_inv] using I.orderOne hn
    rw [show ord I.P B.ζ = -1 by omega]
    simp [Prime.divisor,hne,I.vertical hr]
  simp [Prime.divisor,ha,hi,away hn hr P (I.off hn P hi) (A.off hn P ha)]

theorem finish (hn : IsNormal S.S) (hc : QCartier N) (R : Prebundle N) :
    Nonempty (Bundle N) := by
  obtain ⟨P,hp,ho,he⟩ := R.endPrime true
  obtain ⟨Q,hq,hu,hf⟩ := R.endPrime false
  let A : Axis R true := ⟨P,hp,ho,he⟩
  let I : Axis R false := ⟨Q,hq,hu,hf⟩
  exact ⟨⟨R.T,R.normal,R.π,R.projective,R.dominant,R.ι,R.pull,R.ζ,R.trans,R.rational,
    R.U₀,R.Uᵢ,R.cover,R.plus,R.minus,P,Q,⟨A.locus hn,I.locus hn⟩,
    A.sectionMap hn,I.sectionMap hn,divisor hn hc A I⟩⟩

end BCHM.Comparison.BundleModel
end
