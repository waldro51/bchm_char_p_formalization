module

import BCHM.Session1.SystemsTwists
public import BCHM.Session2.CutPoint
import BCHM.Session2.Denominator
import BCHM.Session2.InitialForm
import BCHM.Session2.LocalOrders
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.ChartBase
import BCHM.Session2.Retained
import BCHM.Session3.GStepsSupport
import BCHM.Session4.DirRepresentative
import BCHM.Session5.AmpleSums
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! The two weights on a normalized cut. Their principal relation uses
the residue of the same ambient rational function on both models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Cuts
open Session1
variable {k : Type u} [Field k] {X Y T W : Variety k} {D : TwoFloors X W}
  {L : Prime X} {C : Crossing D}

theorem ample {π : X.S ⟶ W.S} (hx : IsNormal X.S) (ν : Normalization L Y)
    {H : Divisor X} {B : Divisor Y} (hq : QCartier H) (ha : Ample π H)
    (hz : H L = 0) (hb : Restriction ν.ι H B) : Ample (ν.ι ≫ π) B := by
  obtain ⟨m,hm,ht⟩ := Session5.ampleMultiple (Bounded.rationalOfQCartier hq) ha
  obtain ⟨n,hn,hc,hc',h⟩ := restrictionNat hb m
  have hr : RestrictsCartier ν.ι (n • m • H) (n • m • B) := by
    refine ⟨hc,hc',1,1,?_,one_ne_zero,fun Q => ?_⟩
    · refine ⟨⟨(support H)ᶜ,(Graphs.support_closed _).isOpen_compl⟩,?_,
        one_ne_zero,fun Q hQ => ?_⟩
      · rw [ν.generic]
        exact Refinement.primeOutside hz
      · have he : H Q = 0 := Classical.byContradiction fun hh => hQ (Graphs.support_of_coeff hh)
        simp [he,ord]
    · obtain ⟨t,s,ht',hu,hu',hord⟩ := h Q
      exact ⟨t,s,ht',by simpa using hu,hu',by simpa [nsmul_eq_mul] using hord⟩
  have := ν.finite
  have ht' := Directed.ample_finite_cartier hx ν.normal (Session5.natAmpleCartier ht hn) hr
  refine ⟨0,fun _ => ((n*m : ℕ) : ℝ)⁻¹,fun _ => n • m • B,fun _ => ⟨by positivity,ht'⟩,?_⟩
  rw [Fin.sum_univ_one,← mul_smul,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity : ((n*m : ℕ) : ℝ) ≠ 0)]

theorem principal {H : Divisor X} {B : Divisor Y} {f : X.F} {b : Y.F}
    (hx : IsNormal X.S) (ν : Normalization L Y)
    (ht : Principal H f) (hz : H L = 0) (h : RestrictsFunction ν.ι f b)
    (hr : Restriction ν.ι H B) : Principal B b := by
  have ho : ord L f = 0 := by exact_mod_cast (ht.2 L).symm.trans hz
  obtain ⟨hb,hi⟩ := restrictInvOfOrdZero hx ht.1 ho h
  refine ⟨hb,fun P => ?_⟩
  have h₁ := restrictionOrder hx ν.ι P b hb (negativeLocal ht _) h
    (show Restriction ν.ι (-H) (-B) by
      simpa using restrictionSub (restrictionNat hr 0) hr)
  have h₂ := restrictionOrder hx ν.ι P _ (inv_ne_zero hb) (principalLocal ht _) hi hr
  simp only [Finsupp.neg_apply,ord,Scheme.ord_inv,Int.cast_neg] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem zRegular (C : Crossing D) : Reg C.x C.z := by
  apply regOfLocal D.dlt.1.2.1.1
  refine .inr fun P hp => ?_
  have ha (J : Divisor X) (h : C.x ∉ support J) : J P = 0 := by
    by_contra hn
    exact h (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hn,
      specializes_iff_mem_closure.mp hp⟩)
  rw [Finsupp.zero_apply,add_zero,← C.divz.2 P]
  simp [ha C.P C.avoids.1,ha C.Q C.avoids.2]

theorem relation (R : Side C L) (hr : R.Valid) {E : Prime R.T} (ν : Normalization E T)
    (he : R.H E = 0) (he' : R.Q E = 0) {H Q : Divisor T}
    (hh : Restriction ν.ι R.H H) (hq : Restriction ν.ι R.Q Q) {b : T.F}
    (h : ∃ c : R.U.F, RestrictsFunction R.ν.ι C.z c ∧ RestrictsFunction ν.ι (R.field c) b) :
    Principal (C.h • Q + C.l • H) b := by
  obtain ⟨v,hv,hp⟩ := hr.2.2.2.1
  obtain ⟨c,hc,hb⟩ := h
  rw [← restrictUnique hv hc] at hb
  apply principal R.normal ν hp (by simp [he,he']) hb
  simpa only [neg_smul,sub_neg_eq_add] using
    restrictionSub (restrictionNat hq C.h) (Denominator.signed hh (-C.l))

structure Measured (ht : Retained C) (G : Cut C) : Prop where
  centre : G.π (genericPoint G.G.S) = D.f.f C.x
  map : G.res = (atMap G.π _ centre).comp (back ht).toRingHom
  index : QCartier G.H
  ample : Ample G.π G.H
  shift : QCartier G.Q
  reduces : G.reduces C.z G.z
  principal : Principal (C.h • G.Q + C.l • G.H) G.z

def MarkedSide (R : Side C L) (E : Prime R.T) : Prop :=
  Plt R.K (R.Λ + E.divisor) ∧ R.H E = 0 ∧ R.Q E = 0 ∧
    R.π E.val = D.f.f C.x ∧ ∀ y ∈ E.locus, Order.coheight y ≤ 2 → y ∉ R.I.support

theorem avoid (R : Side C L) (E : Prime R.T) (h : MarkedSide R E)
    (ν : Normalization E T) (hd : topologicalKrullDim R.T.S = topologicalKrullDim T.S + 1)
    (y : T.S) (hy : Order.coheight y ≤ 1) : ν.ι y ∉ R.I.support := by
  have := ν.finite
  apply h.2.2.2.2
  · exact specializes_iff_mem_closure.mp (ν.generic ▸ (genericPoint_specializes y).map ν.ι.continuous)
  rcases hy.eq_or_lt with he|hlt
  · exact Retention.finiteImage ⟨Resolution.finiteProjective (X := R.T) _,ν.overK⟩
      ν.finite hd ⟨y,he⟩
  have he : y = genericPoint T.S := by
    by_contra hn
    have hlt' : y < genericPoint T.S := lt_iff_le_not_ge.mpr
      ⟨Scheme.le_iff_specializes.mpr (genericPoint_specializes y),fun hy =>
        hn ((Scheme.le_iff_specializes.mp hy).antisymm (genericPoint_specializes y)).eq⟩
    have hh := Order.coheight_add_one_le hlt'
    have h0 : Order.coheight (genericPoint T.S) = 0 := Order.coheight_top _
    rw [h0,zero_add] at hh
    exact hlt.not_ge hh
  rw [he,ν.generic,E.property]
  norm_num

structure Witness (R : Side C L) (G : Cut C) (H : Divisor G.G) where
  valid : R.Valid
  E : Prime R.T
  ν : Normalization E G.G
  avoids : R.H E = 0
  unit : E.val ∉ R.I.support
  restriction : Restriction ν.ι R.H H
  compatible : ∀ (a : X.F) (b : G.G.F), G.reduces a b →
    ∃ c : R.U.F, RestrictsFunction R.ν.ι a c ∧ RestrictsFunction ν.ι (R.field c) b

variable {i j : ℤ} {f : X.F}

theorem make (ht : Retained C) (R : Side C L) (hr : R.Valid)
    (hl : (D.S.divisor + D.A.divisor + D.B) L ≠ 0) (E : Prime R.T)
    (he : MarkedSide R E) (ho : OtherDivisor R i j f E.divisor) :
    ∃ G : Cut C, Measured ht G ∧ G.OnSide R i j f ∧ Nonempty (Witness R G G.H) ∧
      ∃ ν : Normalization E G.G, ν.ι ≫ R.π = G.π ∧
        ∀ y : G.G.S, Order.coheight y ≤ 1 → ν.ι y ∉ R.I.support := by
  obtain ⟨N,_⟩ := reducedPrime E
  let ν := N.comparison
  let π := ν.ι ≫ R.π
  have := ν.finite
  have hp : ProjectiveOver π :=
    ⟨IsProjectiveMorphism.comp (Resolution.finiteProjective (X := R.T) ν.ι) R.projective.1,
      by rw [Category.assoc,R.projective.2,ν.overK]⟩
  have hη : π (genericPoint N.T.S) = D.f.f C.x := (congrArg R.π ν.generic).trans he.2.2.2.1
  have hs : Function.Surjective (atMap π _ hη) := by
    apply (atMap_onto _ _ _).mpr
    rw [show π = _ ≫ R.π from rfl,Scheme.Hom.stalkMap_comp]
    have hh : Function.Surjective (R.π.stalkMap (ν.ι (genericPoint N.T.S))) := by
      rw [ν.generic]
      exact ontoFloor R ht he.2.2.2.1 hl
    exact (onto ν).comp hh
  let res : X.S.presheaf.stalk C.x →+* N.T.F := (atMap π _ hη).comp (back ht).toRingHom
  have honto : Function.Surjective res := hs.comp (back ht).surjective
  have hk := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective res honto)
  obtain ⟨H,hh,hh',_⟩ := restrictionExists R.normal ν hr.1 he.2.1
  obtain ⟨Q,hq,hq',_⟩ := restrictionExists R.normal ν hr.2.2.1 he.2.2.1
  obtain ⟨z,hz⟩ := zRegular C
  let G : Cut C := ⟨N.T,π,hp,ν.normal,H,Q,res z,res,honto,hk⟩
  have hc (a : X.F) (b : G.G.F) (h : G.reduces a b) :
      ∃ c : R.U.F, RestrictsFunction R.ν.ι a c ∧ RestrictsFunction ν.ι (R.field c) b := by
    obtain ⟨u,rfl,rfl⟩ := h
    exact evaluate R ht he.2.2.2.1 ν u
  have hred : G.reduces C.z G.z := ⟨z,hz,rfl⟩
  refine ⟨G,⟨hη,rfl,hh',ample R.normal ν hr.1 hr.2.1 he.2.1 hh,hq',hred,
    relation R hr ν he.2.1 he.2.2.1 hh hq (hc _ _ hred)⟩,⟨E,ν,rfl,ho,he.1,
    avoid R E he ν (Retention.normalizedDimension N),hh,hq,hc⟩,
    ⟨⟨hr,E,ν,he.2.1,he.2.2.2.2 _ (subset_closure (Set.mem_singleton _))
      (by rw [E.property];norm_num),hh,hc⟩⟩,ν,rfl,avoid R E he ν (Retention.normalizedDimension N)⟩

end BCHM.Comparison.Cuts
end
