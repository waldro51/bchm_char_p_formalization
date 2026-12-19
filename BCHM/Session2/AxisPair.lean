module

public import BCHM.Session2.AxisUnit
import BCHM.Session2.Lattice
import BCHM.Session2.Sections
import BCHM.Session2.LocalOrders
import BCHM.Session3.GStepsSupport

/-! Join two local descriptions along consecutive components. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open PencilReturn Lattice
variable {k : Type u} [Field k] {X : Variety k} {x : X.S} {P : Prime X}
  {u v w t : X.F} {D : Divisor X} {n : ℕ}


variable {Q : Prime X} {p : ℕ} [CharP k p]

def Agrees (P Q : Prime X) (D : Divisor X) (b : X.F) : Prop :=
  ∀ y : X.S, P.val ⤳ y → Q.val ⤳ y →
    (∀ z : X.S, z ⤳ y → P.val ⤳ z → Q.val ⤳ z → z = y) →
      y ∉ support D ∧ Reg y b

theorem regularNear (hx : IsNormal X.S) (he : LocalEquation D x t)
    {y : X.S} (hy : y ⤳ x) (hs : y ∉ support D) (hv : Reg y v) : Reg y (t*v) := by
  have ht : Reg y t := by
    apply regOfLocal hx
    refine .inr fun R hR => ?_
    obtain ⟨V,hV,_,he⟩ := he
    have hz : D R = 0 := by_contra fun hz =>
      hs (Set.mem_iUnion₂.mpr ⟨R,Finsupp.mem_support_iff.mpr hz,hR.mem_closure⟩)
    rw [Finsupp.zero_apply,add_zero,← he R ((hR.trans hy).mem_open V.isOpen hV),hz]
  obtain ⟨r,hr⟩ := ht
  obtain ⟨s,hs⟩ := hv
  exact ⟨r*s,by rw [map_mul,hr,hs]⟩

theorem joinOnce (hp : p.Prime) (hx : IsNormal X.S) (h : P.val ⤳ x) (h' : Q.val ⤳ x)
    (hz : D P = 0) (hz' : D Q = 0) (hd : Cartier D)
    (hc : Agrees P Q D v) (hu : Local D x u) (hw : Local D x w)
    (hs : Same P u v) (hs' : Same Q w v) :
    ∃ (e : ℕ) (f : X.F), 0 < e ∧ Local (e • D) x f ∧ Same P f (v^e) ∧ Same Q f (v^e) := by
  obtain ⟨t,ht⟩ := eqnAt hd x
  obtain ⟨a,ha⟩ := (localEqn hx ht).mp hu
  obtain ⟨b,hb⟩ := (localEqn hx ht).mp hw
  have hh (y : X.S) (hy : y ⤳ x) (hp : P.val ⤳ y) (hq : Q.val ⤳ y)
      (hm : ∀ z : X.S, z ⤳ y → P.val ⤳ z → Q.val ⤳ z → z = y) :
      a-b ∈ (atPrime hy).asIdeal := by
    obtain ⟨ho,hr⟩ := hc y hp hq hm
    obtain ⟨c,hc⟩ := regularNear hx ht hy ho hr
    have h₁ := liftedAgreement hx h hz ht a ha hs hy hp c hc
    have h₂ := liftedAgreement hx h' hz' ht b hb hs' hy hq c hc
    change X.S.presheaf.stalkSpecializes hy (a-b) ∈ IsLocalRing.maximalIdeal _
    rw [map_sub]
    simpa using (IsLocalRing.maximalIdeal (X.S.presheaf.stalk y)).sub_mem h₁ h₂
  obtain ⟨l,c,hc,hc'⟩ := glue hp h h' a b hh
  let e := p^l
  let f := evalAt c / t^e
  have hf : evalAt c = t^e*f := by
    unfold f
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (eqn_ne ht))]
  have he := eqnPow ht e
  refine ⟨e,f,pow_pos hp.pos _,(localEqn hx he).mpr ⟨c,hf⟩,?_,?_⟩
  · apply sameTrans hx _ (samePower hx hs (regAt hx h hu hz) e)
    exact (memDiff hx h (eqn_ne he) (equationOrder he h (by simp [hz])) hf
      (show evalAt (a^e) = t^e*u^e by rw [map_pow,show evalAt a = _ from ha,mul_pow])).mp hc
  apply sameTrans hx _ (samePower hx hs' (regAt hx h' hw hz') e)
  exact (memDiff hx h' (eqn_ne he) (equationOrder he h' (by simp [hz'])) hf
    (show evalAt (b^e) = t^e*w^e by rw [map_pow,show evalAt b = _ from hb,mul_pow])).mp hc'

end BCHM.Comparison.Axis
end
