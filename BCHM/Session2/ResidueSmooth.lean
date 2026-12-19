module

public import BCHM.Session2.ResiduePower
import BCHM.Session2.AdjunctionEstimate
import BCHM.Session1.BBRegularFrame
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the smooth locus of the pair, a local equation of the rounded
ambient divisor restricts with order at least the rounded restricted
order. This suffices to lift with the canonical residue frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.ResiduePower
open Lattice
variable {k : Type u} [Field k] {X Y : Variety k} {L : Prime X}
    {ν : Normalization L Y} {D F : Divisor X} {G : Divisor Y} {n : ℕ}

theorem atGeneric (ν : Normalization L Y) (y : Y.S) : L.val ⤳ ν.ι y := by
  rw [← ν.generic]
  exact ν.ι.base.hom.map_specializes (genericPoint_specializes y)

theorem orderZero {t : X.F} {y : Y.S} (hd : D L = 0)
    (ht : LocalEquation D (ν.ι y) t) : ord L t = 0 := by
  obtain ⟨U,hu,_,h⟩ := ht
  exact_mod_cast (h L ((atGeneric ν y).mem_open U.isOpen hu)).symm.trans hd

theorem equationRestriction (hx : IsNormal X.S) {t : X.F} {y : Y.S} (hd : D L = 0)
    (ht : LocalEquation D (ν.ι y) t) :
    ∃ b, RestrictsFunction ν.ι t b ∧ b ≠ 0 ∧ RestrictsFunction ν.ι t⁻¹ b⁻¹ := by
  have := primeDVR hx L
  have he := orderZero hd ht
  obtain ⟨b,hb⟩ := restrictOfReg ν (show Reg L.val t from
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr he.ge)
  exact ⟨b,hb,restrictInvOfOrdZero hx (eqn_ne ht) he hb⟩

theorem negative (hx : IsNormal X.S) (hf : F L = 0)
    (hg : Restriction ν.ι F G) (j : ℕ) : Restriction ν.ι (-(j • F)) (-(j • G)) := by
  obtain ⟨d,hd,h1,h2,h⟩ := hg
  have eq {Z : Variety k} (A : Divisor Z) : d • -(j • A) = j • -(d • A) := by
    rw [smul_neg,smul_neg,smul_comm]
  have hc {Z : Variety k} {A : Divisor Z} (ha : Cartier (d • A)) :
      Cartier (d • -(j • A)) := by
    rw [eq]
    simpa only [neg_one_zsmul] using cartierNat (cartierInt ha (-1)) j
  refine ⟨d,hd,hc h1,hc h2,fun P => ?_⟩
  obtain ⟨t,b,ht,hb,hb0,he⟩ := h P
  have h0 := orderZero (D := d • F) (by simp [hf]) ht
  have hi := (restrictInvOfOrdZero hx (eqn_ne ht) h0 hb).2
  refine ⟨t⁻¹^j,b⁻¹^j,?_,restrictPow hi j,pow_ne_zero _ (inv_ne_zero hb0),?_⟩
  · rw [eq]
    apply eqnPow
    obtain ⟨U,hu,ht,h⟩ := ht
    exact ⟨U,hu,inv_ne_zero ht,fun Q hq => by rw [Finsupp.neg_apply,h Q hq]; simp [ord]⟩
  · rw [Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,Scheme.ord_pow,
      Scheme.ord_inv,Int.cast_mul,Int.cast_natCast,Int.cast_neg]
    unfold ord at he
    rw [← he]; ring

theorem roundOrder (hx : IsNormal X.S) (hf : F L = 0)
    (hg : Restriction ν.ι F G) (j : ℕ) {y : Y.S} {t : X.F} {b : Y.F}
    (ht : LocalEquation (RoundUp (j • F)) (ν.ι y) t) (hb : RestrictsFunction ν.ι t b)
    (hb0 : b ≠ 0) (P : Prime Y) (hp : P.val ⤳ y) :
    RoundUp (j • G) P ≤ (ord P b : ℝ) := by
  have hl : Local (-(j • F)) (ν.ι P.val) t := by
    obtain ⟨U,hu,_,h⟩ := ht
    refine .inr fun Q hq => ?_
    have he := h Q ((hq.trans (ν.ι.base.hom.map_specializes hp)).mem_open U.isOpen hu)
    rw [← he,Finsupp.neg_apply,← sub_eq_add_neg,sub_nonneg,RoundUp,Finsupp.mapRange_apply]
    exact Int.le_ceil _
  have h := restrictionOrder hx ν.ι P _ hb0 hl hb (negative hx hf hg j)
  rw [Finsupp.neg_apply,← sub_eq_add_neg,sub_nonneg] at h
  rw [RoundUp,Finsupp.mapRange_apply,Int.cast_le,Int.ceil_le]
  exact h

theorem smooth [IsAlgClosed k] (hx : IsNormal X.S) (hν : IsClosedImmersion ν.ι)
    (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (hf : F L = 0) (hg : Restriction ν.ι F G) (j : ℕ) (y : Y.S)
    (hs : SNCAt L.divisor (ν.ι y)) (f : Y.F) (h : Local (R.K+RoundUp (j • G)) y f) :
    f ∈ LocalImage ν (K.K+L.divisor+RoundUp (j • F)) (ν.ι y) := by
  obtain ⟨t,b,ht,hr',hb,ho⟩ := Adjunction.smoothEquation hx ν hν K R hr y hs
  obtain ⟨a,ha⟩ := BB.equationAtRegular hx hs.1 (RoundUp (j • F))
    (fun Q => ⟨⌈(j • F) Q⌉,by simp [RoundUp]⟩)
  have h0 : (K.K+L.divisor+RoundUp (j • F)) L = 0 := by
    simp [hr.1,Prime.divisor,RoundUp,hf]
  obtain ⟨c,hc,hc0,_⟩ := equationRestriction hx (by simp [RoundUp,hf]) ha
  have he := eqnAdd ht ha
  have hi := (restrictInvOfOrdZero hx (eqn_ne he) (orderZero h0 he) (restrictMul hr' hc)).2
  have hreg : Reg y ((b*c)*f) := by
    apply regOfLocal ν.normal
    by_cases h0 : f = 0
    · exact .inl (by rw [h0,mul_zero])
    refine .inr fun P hp => ?_
    have hl := h.resolve_left h0 P hp
    rw [Finsupp.add_apply] at hl
    rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_mul (mul_ne_zero hb hc0) h0,
      Scheme.ord_mul hb hc0,Int.cast_add,Int.cast_add]
    change 0 ≤ (ord P b : ℝ) + ord P c + ord P f
    linarith only [hl,ho P hp,roundOrder hx hf hg j ha hc hc0 P hp]
  obtain ⟨u,hu,hu'⟩ := liftRegular hν hreg
  have hu'' := restrictMul hi hu'
  rw [inv_mul_cancel_left₀ (mul_ne_zero hb hc0)] at hu''
  exact ⟨_,by simpa using localMul (invertLocal he) (localOfReg hu),hu''⟩

end BCHM.Comparison.ResiduePower
end
