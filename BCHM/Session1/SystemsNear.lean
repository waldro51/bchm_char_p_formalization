module

public import BCHM.Session1.SystemsHorizontalMap
public import BCHM.Session1.SystemsBranch
public import BCHM.Session3.OpenDiscrepancy
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsPrimitive
import BCHM.Session3.FlipOpen
import BCHM.Session1.SystemsMeeting
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring


/-! A principal equation on the generic fibre extends over the generic
point of a base divisor with a single prime in its inverse image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Bounded.Marked

variable {k : Type u} [Field k] {U V X Y Z T : Variety k}
    {f : X.S ⟶ Z.S} {g : Y.S ⟶ V.S} {i : U.S ⟶ X.S} {j : V.S ⟶ Z.S}
    {q : U.S ⟶ V.S} {a : Modification T U} {b : Modification T Y}
    {D : Prime V} {S : Prime Y}

theorem verticalPoint (hg : Contraction g) (hD : g ⁻¹' D.locus = S.locus) :
    g S.val = D.val ∧ ¬ Horizontal g S := by
  have he : g S.val = D.val := by
    obtain ⟨x,hx⟩ := hg.2.2.1 D.val
    have h : x ∈ S.locus := by
      rw [← hD,Set.mem_preimage,hx]
      exact subset_closure (Set.mem_singleton _)
    have hs : S.val ∈ S.locus := subset_closure (Set.mem_singleton _)
    rw [← hD] at hs
    have h₁ : D.val ⤳ g S.val := specializes_iff_mem_closure.mpr hs
    have h₂ : S.val ⤳ x := specializes_iff_mem_closure.mpr h
    exact hx ▸ ((h₂.map g.continuous).antisymm (hx.symm ▸ h₁)).eq
  refine ⟨he,fun h => ?_⟩
  have hc := D.property
  rw [← he,show g S.val = genericPoint V.S from h,
    show Order.coheight (genericPoint V.S) = 0 from Order.coheight_top _] at hc
  exact zero_ne_one hc

private theorem sameOver (hD : g ⁻¹' D.locus = S.locus) (Q : Prime Y)
    (hh : D.val ∈ closure ({g Q.val} : Set V.S)) :
    Horizontal g Q ∨ Q = S := by
  have h : D.val ≤ g Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hh)
  by_cases he : D.val = g Q.val
  · right
    have hm : Q.val ∈ S.locus := by
      rw [← hD,Set.mem_preimage,← he]
      exact subset_closure (Set.mem_singleton _)
    exact Meeting.primeEq hm
  have hlt : D.val < g Q.val := ⟨h,fun hh => he
    ((Scheme.le_iff_specializes.mp hh).antisymm (Scheme.le_iff_specializes.mp h)).eq⟩
  left
  have hc := Order.coheight_strictAnti hlt
    ((Order.coheight_anti hlt.le).trans_lt (by simp [D.property]))
  rw [D.property] at hc
  have hm := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hc)
  have hη := (genericPoint_spec V.S).specializes (show g Q.val ∈ Set.univ from trivial)
  exact (Scheme.le_iff_specializes.mp (hm (Scheme.le_iff_specializes.mpr hη))).antisymm hη |>.eq

def NearTwist (g : Y.S ⟶ V.S) (D : Prime V) (B : Divisor Y) : Prop :=
  ∃ (W : V.S.Opens) (A : Divisor Y), D.val ∈ W ∧ A ∈ rationalTwists g ∧
    ∀ Q : Prime Y, g Q.val ∈ W → B Q = A Q

theorem nearOfHorizontal {F : Divisor Y} (hD : g ⁻¹' D.locus = S.locus)
    (hS : QRel g S.divisor 0) (hF : RationalDiv F)
    (h : ∃ A ∈ rationalTwists g, ∀ Q, Horizontal g Q → F Q = A Q) :
    NearTwist g D F := by
  obtain ⟨A,hA,h⟩ := h
  have hS' : S.divisor ∈ rationalTwists g := by
    change S.divisor-0 ∈ rationalTwists g at hS
    rwa [sub_zero] at hS
  obtain ⟨r,hr⟩ := hF S
  have hq : QCartier A := by
    obtain ⟨n,hn,hc,_⟩ := hA
    exact ⟨n,hn,hc⟩
  obtain ⟨s,hs⟩ := rationalOfQCartier hq S
  let B := A + ((r-s : ℚ) : ℝ) • S.divisor
  have hB : B ∈ rationalTwists g := (rationalTwists g).add_mem hA (rationalScale hS')
  have he (Q : Prime Y) (hh : D.val ∈ closure ({g Q.val} : Set V.S)) : F Q = B Q := by
    by_cases he : S = Q
    · subst Q
      simp [B,Prime.divisor,hr,hs]
    have hor := (sameOver hD Q hh).resolve_right (Ne.symm he)
    simp [B,Prime.divisor,he,h Q hor]
  let W : V.S.Opens := ⟨⋂ Q ∈ (F-B).support, (closure ({g Q.val} : Set V.S))ᶜ,
    (Finset.finite_toSet _).isOpen_biInter (fun _ _ => isClosed_closure.isOpen_compl)⟩
  refine ⟨W,B,Set.mem_iInter₂.mpr fun Q hQ hq => Finsupp.mem_support_iff.mp hQ ?_,hB,
    fun Q hQ => ?_⟩
  · rw [Finsupp.sub_apply,he Q hq,sub_self]
  by_contra hn
  exact Set.mem_iInter₂.mp hQ Q (Finsupp.mem_support_iff.mpr
    (by rw [Finsupp.sub_apply];exact sub_ne_zero.mpr hn)) (subset_closure (Set.mem_singleton _))


section Transfer
open Session3.Open
variable (H : HorizontalMap f g)
    (hc : ∀ Q, ∃ E : Prime T, i (a.f E.val) = (H.lift Q).val ∧ b.f E.val = Q.val.val)
    [IsOpenImmersion i] (hu : IsNormal U.S) (hy : IsNormal Y.S)
    (ht : IsNormal T.S) (hg : Contraction g)

include hc ht hy hu hg in
theorem horizontalTwist {F : Divisor X} (hf : F ∈ rationalTwists f) :
    ∃ A ∈ rationalTwists g,
      ∀ Q : {Q : Prime Y // Horizontal g Q}, A Q.val = F (H.lift Q) := by
  have := dominant i
  obtain ⟨n,hn,_,ι,W,z,hcov,hz,_⟩ := hf
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show genericPoint Z.S ∈ iSup W by rw [hcov]; trivial)
  let t := dominantFunctionFieldMap i (z j)
  let t' := b.pull.symm (a.pull t)
  have ht' : t' ≠ 0 := (map_ne_zero_iff _ b.pull.symm.injective).mpr
    ((map_ne_zero_iff _ a.pull.injective).mpr ((map_ne_zero _).mpr (hz j).1))
  obtain ⟨L,hL,_⟩ := principalExists t' ht'
  have hr : L ∈ rationalTwists g := by
    rw [← sub_zero L]
    exact Computing.relPrincipal hg hy ⟨t',by rwa [sub_zero]⟩
  refine ⟨_,rationalScale (s := (n : ℚ)⁻¹) hr,fun Q => ?_⟩
  obtain ⟨E,hE,hQ⟩ := hc Q
  let R : Prime U := ⟨a.f E.val,by
    rw [← coheight_eq_of_isOpenImmersion i,hE,(H.lift Q).property]⟩
  have hp : (H.lift Q).val ∈ f ⁻¹ᵁ W j := by
    change f (H.lift Q).val ∈ W j
    rwa [show f (H.lift Q).val = _ from H.preserves Q]
  have he := (hz j).2 _ hp
  have he' : ord R t = ord (H.lift Q) (z j) := by
    rw [ord,ord,← hE]
    exact ord_dominantFunctionFieldMap_of_isOpenImmersion i (z j) R.val
  rw [Finsupp.smul_apply,smul_eq_mul,Rat.cast_inv,Rat.cast_natCast,hL.2,
    ← b.ord_pull hy ht E Q.val hQ]
  unfold t'
  rw [b.pull.apply_symm_apply,a.ord_pull hu ht E R rfl,he',← he,Finsupp.smul_apply,
    nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity : (n : ℝ) ≠ 0)]

include hc ht hy hu hg in
theorem horizontalFrame [IsAlgClosed k] (hi : i ≫ X.toSpec = U.toSpec)
    {K : Divisor X} {J : Divisor Y} (hk : IsCanonical K) (hj : IsCanonical J) :
    ∃ A ∈ rationalTwists g,
      ∀ Q : {Q : Prime Y // Horizontal g Q}, A Q.val = J Q.val - K (H.lift Q) := by
  obtain ⟨L,⟨hL,hp⟩,_⟩ := canonicalLift a hu ht _ (canonical i hi hk)
  obtain ⟨M,⟨hM,hp'⟩,_⟩ := canonicalLift b hy ht J hj
  obtain ⟨s,hs⟩ := canonicalFrames ht M L hM hL
  obtain ⟨t,rfl⟩ := b.pull.surjective s
  obtain ⟨A,hA,_⟩ := principalExists t ((map_ne_zero_iff _ b.pull.injective).mp hs.1)
  refine ⟨A,?_,fun Q => ?_⟩
  · rw [← sub_zero A]
    exact Computing.relPrincipal hg hy ⟨t,by rwa [sub_zero]⟩
  obtain ⟨E,hE,hQ⟩ := hc Q
  let R : Prime U := ⟨a.f E.val,by
    rw [← coheight_eq_of_isOpenImmersion i,hE,(H.lift Q).property]⟩
  have he : prime i R = H.lift Q := Subtype.ext hE
  rw [hA.2,← b.ord_pull hy ht E Q.val hQ,← hs.2 E,Finsupp.sub_apply,
    hp' Q.val E hQ,hp R E rfl,coeff,he]

end Transfer


theorem nearMark [IsAlgClosed k] [IsOpenImmersion i]
    (H : HorizontalMap f g)
    (hc : ∀ Q, ∃ E : Prime T, i (a.f E.val) = (H.lift Q).val ∧ b.f E.val = Q.val.val)
    (hu : IsNormal U.S) (hy : IsNormal Y.S) (ht : IsNormal T.S) (hg : Contraction g)
    (hi : i ≫ X.toSpec = U.toSpec) (hD : g ⁻¹' D.locus = S.locus)
    (hS : QRel g S.divisor 0)
    {K B R : Divisor X} {J : Divisor Y} (hk : IsCanonical K) (hj : IsCanonical J)
    (hB : RationalDiv B) (hR : RationalDiv R) {r : ℚ}
    (hr : QRel f R ((r : ℝ) • (-(K+B)))) :
    NearTwist g D (H.strict R - (r : ℝ) • (-(J+(S.divisor+H.strict B)))) := by
  obtain ⟨L,hL,he⟩ := horizontalTwist H hc hu hy ht hg
    (F := R-(r : ℝ) • (-(K+B))) hr
  obtain ⟨M,hM,hm⟩ := horizontalFrame H hc hu hy ht hg hi hk hj
  apply nearOfHorizontal hD hS
  · intro Q
    obtain ⟨u,hu⟩ := H.rational hR Q
    obtain ⟨v,hv⟩ := H.rational hB Q
    obtain ⟨t,ht⟩ := integralCanonical hj Q
    have hs : ∃ s : ℚ, S.divisor Q = (s : ℝ) := by
      by_cases h : S = Q
      · exact ⟨1,by simp [Prime.divisor,h]⟩
      exact ⟨0,by simp [Prime.divisor,h]⟩
    obtain ⟨s,hs⟩ := hs
    exact ⟨u-r*(-(t+(s+v))),by simp [Finsupp.smul_apply,hu,hv,ht,hs]; ring⟩
  refine ⟨L+(r : ℝ) • M,(rationalTwists g).add_mem hL (rationalScale hM),fun Q hQ => ?_⟩
  have hn : S ≠ Q := fun he => (verticalPoint hg hD).2 (he.symm ▸ hQ)
  have hx : L Q = (R-(r : ℝ) • (-(K+B))) (H.lift ⟨Q,hQ⟩) := he ⟨Q,hQ⟩
  have hx' : M Q = J Q - K (H.lift ⟨Q,hQ⟩) := hm ⟨Q,hQ⟩
  simp [H.active _ Q hQ,Prime.divisor,hn,Finsupp.smul_apply,hx,hx']
  ring

end BCHM.Bounded.Marked
end
