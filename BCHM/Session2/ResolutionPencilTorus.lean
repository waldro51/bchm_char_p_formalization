module

import BCHM.Session3.AmpleModels
import BCHM.Session2.Subboundary
import BCHM.Session2.Lattice
public import BCHM.Session2.ResolutionPencilDlt
public import BCHM.Session2.ResolutionPencilAmple
public import BCHM.Session2.ResolutionPencilAffine
import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session2.ResolutionLocal
import BCHM.Session3.LocalFlips
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.ExDltComparison
import BCHM.Session4.DirRestart
import BCHM.Session4.Lines
import BCHM.Session5.MovContractions
public import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Over the torus the two strict transforms of the axes disappear.
All remaining terms in the adjoint can therefore be evaluated on the
small ample model directly in the original function field. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
open Session1 Session3 Session4
variable {k : Type u} [Field k] {X Y W Z : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}

theorem mu_eq (B : Pencil J) :
    B.f.pull (B.s.pull (D.f.pull.symm J.μ)) = B.r.pull J.μ := by
  rw [Modification.pull_comp B.s B.f (composeModification B.r D.f) B.comm,
    ← Modification.pull_comp D.f B.r _ rfl,D.f.pull.apply_symm_apply]

theorem mu_nonzero (J : PencilWeights C) : D.f.pull.symm J.μ ≠ 0 := by
  apply (map_ne_zero _).mpr
  exact div_ne_zero (mul_ne_zero (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1))
    (pow_ne_zero _ C.divt.1)

theorem e_in_torus (hb : B.Properties) : B.f.f B.E.val ∈ B.torus := by
  obtain ⟨_,hs,_,_,_,_,_,S,T,hS,hT,_,_,hμ,_⟩ := hb
  let L : Prime B.V := ⟨_,hs B.E⟩
  let z := B.s.pull (D.f.pull.symm J.μ)
  have hse : S ≠ B.E := by
    intro he
    have hc := D.S.property
    rw [← hS,he,B.exceptional,C.codim] at hc
    exact (by decide : (2 : WithTop ℕ) ≠ 1) hc
  have hte : T ≠ B.E := by
    intro he
    have hc := D.A.property
    rw [← hT,he,B.exceptional,C.codim] at hc
    exact (by decide : (2 : WithTop ℕ) ≠ 1) hc
  have ho : ord L z = 0 := by
    rw [← B.f.ord_pull B.gw.1 B.gx.1 B.E L rfl]
    unfold z
    rw [mu_eq]
    exact Int.cast_eq_zero (α := ℝ) |>.mp (by rw [← hμ.2];simp [Prime.divisor,hse,hte])
  have aux (s : B.V.F) (hs : ord L s = 0) : Reg L.val s := by
    apply regOfLocal B.gw.1
    refine .inr fun Q hQ => ?_
    have he : Q = L := by
      by_contra hn
      have hlt := Order.coheight_add_one_le (show L.val < Q.val from
        lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hQ,fun h' =>
          hn (Subtype.ext (hQ.antisymm (Scheme.le_iff_specializes.mp h')).eq)⟩)
      rw [L.property,Q.property] at hlt
      norm_num at hlt
    simp [he,hs]
  exact ⟨aux z ho,aux z⁻¹ (by rw [ord,Scheme.ord_inv];simpa [ord] using ho)⟩

structure Torus (B : Pencil J) where
  V : Variety k
  j : V.S ⟶ B.V.S
  hj : IsOpenImmersion j
  hbase : j ≫ B.V.toSpec = V.toSpec
  range : Set.range j = B.torus
  normalV : IsNormal V.S
  affine : IsAffine V.S
  Z : Variety k
  a : Modification Z V
  normal : IsNormal Z.S
  small : Small a
  M : Divisor Z
  integral : IntegralDiv M
  ample : Ample a.f M
  F : Prime Z
  floor : B.f.f B.E.val = j (a.f F.val)
  coeff : ∀ (P : Prime B.Y) (Q : Prime Z), B.f.f P.val = j (a.f Q.val) → B.P P = M Q

theorem torusModel [IsAlgClosed k] (hb : B.Properties) (h : LocalFG B.f.f B.P B.torus) :
    Nonempty (Torus B) := by
  have := D.affine
  let O : B.V.S.Opens := ⟨B.torus,(FiniteCover.regOpen _).inter (FiniteCover.regOpen _)⟩
  have hO : IsAffineOpen O := torusAffine B.s (mu_nonzero J) B.gw
  have h' : (O : Set B.V.S).Nonempty := ⟨_,e_in_torus hb⟩
  let V := Open.openPart B.V O h'
  let j : V.S ⟶ B.V.S := O.ι
  have hv : IsNormal V.S := Open.normalOpenPart B.V B.gw.1 _
  have : IsAffine V.S := hO
  have hr : Set.range j = B.torus := O.range_ι
  obtain ⟨Y,a,M,hy,hs,hA,hI,hc⟩ := affineModel B.f B.gw.1 hb.2.1 B.P hb.2.2.2.2.1 h
    j hv hr.le
  obtain ⟨x,hx⟩ : B.f.f B.E.val ∈ Set.range j := hr.symm ▸ e_in_torus hb
  let P : Prime V := ⟨x,by rw [← coheight_eq_of_isOpenImmersion j,hx];exact hb.2.1 B.E⟩
  obtain ⟨Q,hQ⟩ := (a.primeOver hv P).exists
  exact ⟨⟨V,j,inferInstance,rfl,hr,hv,inferInstance,Y,a,hy,hs,M,hI,hA,Q,
    by rw [hQ];exact hx.symm,hc⟩⟩

namespace Torus
variable (R : Torus B)
attribute [local instance] hj affine

def field : B.Y.F ≃+* R.Z.F := by
  have := Open.dominant R.j
  exact B.f.pull.symm.trans ((functionFieldEquiv_openImmersion R.j).trans R.a.pull)

def Match (A : Divisor B.Y) (M : Divisor R.Z) : Prop :=
  ∀ (P : Prime B.Y) (Q : Prime R.Z), B.f.f P.val = R.j (R.a.f Q.val) → A P = M Q

theorem ord_eq (P : Prime B.Y) (Q : Prime R.Z) (he : B.f.f P.val = R.j (R.a.f Q.val))
    (s : B.Y.F) : ord Q (R.field s) = ord P s := by
  have := Open.dominant R.j
  let V : Prime R.V := ⟨_,R.small Q⟩
  let L := Open.prime R.j V
  change ord Q (R.a.pull (dominantFunctionFieldMap R.j (B.f.pull.symm s))) = _
  rw [R.a.ord_pull R.normalV R.normal Q V rfl,← B.f.pull.apply_symm_apply s,
    B.f.ord_pull B.gw.1 B.gx.1 P L he,B.f.pull.symm_apply_apply]
  exact ord_dominantFunctionFieldMap_of_isOpenImmersion R.j (B.f.pull.symm s) V.val

theorem tracePrincipal {A : Divisor B.Y} {M : Divisor R.Z} (hm : R.Match A M)
    (h : QPrincipal A) : QPrincipal M := by
  obtain ⟨n,s,hn,hs⟩ := h
  refine ⟨n,R.field s,hn,(map_ne_zero _).mpr hs.1,fun Q => ?_⟩
  obtain ⟨P,hP⟩ := (B.f.primeOver B.gw.1 (Open.prime R.j ⟨_,R.small Q⟩)).exists
  rw [R.ord_eq P Q hP,← hs.2,Finsupp.nsmul_apply,Finsupp.nsmul_apply,hm P Q hP]

theorem axes {S T : Prime B.Y} (hst : S ≠ T)
    (hμ : Principal (J.l • T.divisor - J.m • S.divisor) (B.r.pull J.μ))
    (P : Prime B.Y) (Q : Prime R.Z) (he : B.f.f P.val = R.j (R.a.f Q.val)) :
    S.divisor P = 0 ∧ T.divisor P = 0 := by
  have ht : B.f.f P.val ∈ B.torus := by rw [R.range.symm]; exact ⟨_,he.symm⟩
  let z := B.s.pull (D.f.pull.symm J.μ)
  have hz : z ≠ 0 := (map_ne_zero _).mpr (mu_nonzero J)
  have h0 : (ord P (B.r.pull J.μ) : ℝ) = 0 := by
    rw [← mu_eq]
    have h₁ := (Lattice.localOfReg ht.1).resolve_left hz
    have h₂ := (Lattice.localOfReg ht.2).resolve_left (inv_ne_zero hz)
    obtain ⟨x,hx⟩ : ∃ x : Prime B.V, x.val = B.f.f P.val :=
      ⟨Open.prime R.j ⟨_,R.small Q⟩,he.symm⟩
    have hp : x.val ⤳ B.f.f P.val := specializes_of_eq hx
    specialize h₁ x hp
    specialize h₂ x hp
    rw [B.f.ord_pull B.gw.1 B.gx.1 P x hx.symm]
    simp only [Finsupp.zero_apply,add_zero,ord,Scheme.ord_inv,Int.cast_neg] at h₁ h₂ ⊢
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  rw [← hμ.2,Finsupp.sub_apply] at h0
  by_cases heS : S = P
  · subst P
    have := J.pos.1.ne'
    simp [Prime.divisor,hst.symm,this] at h0
  have hs : S.divisor P = 0 := by simp [Prime.divisor,heS]
  refine ⟨hs,?_⟩
  simpa [nsmul_eq_mul,hs,J.pos.2.ne'] using h0

theorem matchedFloor (hb : B.Properties) : R.Match B.E.divisor R.F.divisor := by
  intro P Q he
  have h : P = B.E ↔ Q = R.F := by
    constructor
    · intro h
      subst P
      exact (R.a.primeOver R.normalV ⟨_,R.small R.F⟩).unique
        (R.j.isOpenEmbedding.injective (he.symm.trans R.floor)) rfl
    intro h
    subst Q
    exact (B.f.primeOver B.gw.1 ⟨_,hb.2.1 B.E⟩).unique (he.trans R.floor.symm) rfl
  simp only [Prime.divisor,Finsupp.single_apply]
  split_ifs with hp hq hq
  · rfl
  · exact False.elim (hq (h.mp hp.symm).symm)
  · exact False.elim (hp (h.mpr hq.symm).symm)
  · rfl

theorem qCartier : QCartier R.M := by
  have hr : RationalDiv R.M := by
    intro P
    obtain ⟨n,hn⟩ := R.integral P
    exact ⟨n,by simp [hn]⟩
  obtain ⟨n,hn,ha⟩ := Models.ampleMultiple hr R.ample
  exact ⟨n,hn,ha.1⟩

theorem matched (A : Divisor B.Y) : ∃ G, R.Match A G := by
  obtain ⟨H,hH,_⟩ := pushforwardUnique B.f B.gw.1 B.gx.1 A
  let c (Q : Prime R.Z) : Prime R.V := ⟨_,R.small Q⟩
  have hi : Function.Injective c := fun Q Q' he =>
    (R.a.primeOver R.normalV (c Q')).unique (congrArg Subtype.val he) rfl
  exact ⟨(Open.divisor R.j H).comapDomain c hi.injOn,
    fun P Q e => hH (Open.prime R.j (c Q)) P e⟩

theorem matchedCanonical [IsAlgClosed k] {K : Divisor B.Y} (h : IsCanonical K) :
    ∃ L, IsCanonical L ∧ R.Match K L := by
  obtain ⟨G,hG,_⟩ := pushforwardUnique B.f B.gw.1 B.gx.1 K
  obtain ⟨L,⟨hL,hL'⟩,_⟩ := canonicalLift R.a R.normalV R.normal (Open.divisor R.j G)
    (Open.canonical R.j R.hbase (canonicalPush B.f B.gx.1 B.gw.1 h hG))
  exact ⟨L,hL,fun P Q e => (hG (Open.prime R.j ⟨_,R.small Q⟩) P e).trans
    (hL' ⟨_,R.small Q⟩ Q rfl).symm⟩

theorem transformedAmple [IsAlgClosed k] (hb : B.Properties)
    (S T : Prime B.Y) (hst : S ≠ T)
    (hS : PullsTo B.r D.S.divisor (S.divisor + J.a • B.E.divisor))
    (hμ : Principal (J.l • T.divisor - J.m • S.divisor) (B.r.pull J.μ))
    (K Δ : Divisor B.Y)
    (hp : PullsTo B.r (D.K + D.S.divisor + D.A.divisor + D.B)
      (K + S.divisor + T.divisor + B.E.divisor + Δ))
    (δ : ℝ) (L G : Divisor R.Z) (hK : R.Match K L)
    (hG : R.Match ((1-δ) • (S.divisor + T.divisor) + B.E.divisor + Δ) G) :
    Ample R.a.f (L+G) ∧ QCartier R.F.divisor := by
  have hS' : R.Match (S.divisor + J.a • B.E.divisor) (J.a • R.F.divisor) := by
    intro P Q he
    simp only [Finsupp.add_apply,Finsupp.nsmul_apply,
      (R.axes hst hμ P Q he).1,R.matchedFloor hb P Q he,zero_add]
  have hrel : QPrincipal (J.a • R.F.divisor - R.M) := by
    refine R.tracePrincipal ?_ (pullRelation B.r D.dlt.1.2.1.1
      (show QPrincipal (D.S.divisor - C.P) from ⟨1,C.t,one_pos,by simpa using C.divt⟩)
      (pullsSub B.r hS B.pull))
    exact fun P Q he => by simp only [Finsupp.sub_apply,hS' P Q he,R.coeff P Q he]
  constructor
  · have h' : QPrincipal (L+G-(D.κ : ℝ) • (J.a • R.F.divisor)) := by
      refine R.tracePrincipal ?_ (pullRelation B.r D.dlt.1.2.1.1 D.adjoint
        (pullsSub B.r hp (pullsSmul B.r hS (D.κ : ℝ))))
      intro P Q he
      obtain ⟨hu,hv⟩ := R.axes hst hμ P Q he
      rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,hS' P Q he]
      simp only [Finsupp.add_apply,hK P Q he,← hG P Q he,Finsupp.smul_apply,hu,hv]
      ring
    refine ampleOfRelation R.a R.normal R.ample (c := (D.κ : ℝ)) (by exact_mod_cast D.pos) ?_
    apply ((qpRel h' R.a.f).add ((qpRel hrel R.a.f).smul (D.κ : ℝ))).congrDiff
    simp only [smul_zero,add_zero,sub_zero,smul_sub]
    abel
  have hj : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hj
  obtain ⟨n,s,hn,hs⟩ := hrel
  apply floorCartier (Nat.mul_pos hn ha) (realSmul (ampleReal R.ample) (n : ℝ))
    (show Cartier (0 : Divisor R.Z) from fun _ =>
      ⟨⊤,1,trivial,one_ne_zero,fun P _ => by simp [ord]⟩)
  refine ⟨s⁻¹,?_⟩
  rw [Nat.cast_smul_eq_nsmul,zero_add,mul_smul]
  have hp' := principalZPow hs (-1)
  simpa only [neg_one_smul,zpow_neg_one,smul_sub,neg_sub,neg_sub_neg] using hp'

theorem dltOfStep [IsAlgClosed k] (hb : B.Properties)
    {K Θ : Divisor B.Y} {L G : Divisor R.Z}
    (h : Dlt K Θ) (hL : IsCanonical L) (hK : R.Match K L) (hG : R.Match Θ G)
    (hneg : Ample B.f.f (-(K+Θ))) (hpos : Ample R.a.f (L+G)) : Dlt L G := by
  obtain ⟨Y,b,i,hi,hb',hy,he,hr⟩ := Glue.base_open B.f B.gx.1 R.j R.hbase
  have h' := CrossingLocal.dlt_on_open i hb' hy h
  refine dltOfSmall b R.a R.normalV hy R.normal
    (Glue.small B.f b i R.j he hb.2.1) R.small (Open.factorial i hb.1)
    h' hL ?_ ?_ ?_ hpos
  · intro P Q h
    apply hK (Open.prime i P) Q
    change (i ≫ B.f.f) P.val = _
    rw [he,Scheme.Hom.comp_apply,h]
  · intro P Q h
    apply hG (Open.prime i P) Q
    change (i ≫ B.f.f) P.val = _
    rw [he,Scheme.Hom.comp_apply,h]
  · rw [show -(Open.divisor i K + Open.divisor i Θ) = Open.divisor i (-(K+Θ)) by ext; rfl]
    exact Open.ample i R.j he hr hneg

theorem boundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hb : B.Properties) :
    ∃ L G, Dlt L G ∧ G R.F = 1 ∧ QCartier R.F.divisor := by
  have hB := hb
  obtain ⟨_,_,_,_,_,_,_,S,T,hS,hT,hS',_,hμ,K,Δ,hK,_,_,hz,hpull,h⟩ := hB
  have hst : S ≠ T := fun he => D.distinct (Subtype.ext
    (hS.symm.trans ((congrArg (fun P : Prime B.Y => B.r.f P.val) he).trans hT)))
  let δ := (1/2 : ℚ)
  let Θ := (1 - (δ : ℝ)) • (S.divisor + T.divisor) + B.E.divisor + Δ
  have hh : Plt K Θ ∧ Ample B.f.f (-(K+Θ)) := h δ (by unfold δ; norm_num) (by unfold δ; norm_num)
  obtain ⟨L,hL,hL'⟩ := R.matchedCanonical hK
  obtain ⟨G,hG⟩ := R.matched Θ
  obtain ⟨hpos,hq⟩ := R.transformedAmple hb S T hst hS' hμ K Δ hpull δ L G hL' hG
  refine ⟨L,G,R.dltOfStep hb (dlt_of_plt hp hh.1) hL hL' hG hh.2 hpos,?_,hq⟩
  obtain ⟨hu,hv⟩ := R.axes hst hμ _ _ R.floor
  rw [← hG _ _ R.floor]
  simp only [Θ,Finsupp.add_apply,Finsupp.smul_apply,hu,hv,hz,add_zero,smul_zero,zero_add]
  simp [Prime.divisor]

end Torus
end BCHM.Comparison.PencilReturn
end
end
