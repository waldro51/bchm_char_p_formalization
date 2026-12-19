module

public import BCHM.Session1.ThroughChar
public import BCHM.Session1.CriticalAdjunction
public import BCHM.Session3.StratumWall
public import BCHM.Session3.GStepsFullRun

import all BCHM.Session3.StratumWall
import all BCHM.Session3.GStepsWallFrames
import all BCHM.Session3.GStepsFullRun
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Abel
import BCHM.Session4.StageRestrict
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import BCHM.Session4.DirAmple
import BCHM.Session4.DirSupport
import BCHM.Session4.DirWall
import BCHM.Dilution
import Mathlib.Algebra.Group.Submonoid.Pointwise
import BCHM.Session5.MovNef
import BCHM.Session3.GStepsDilutedLimit
import Mathlib.Topology.Order.MonotoneConvergence
import BCHM.Session4.DirIso
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion
import BCHM.Session3.OpenSteps
import BCHM.Types.Induction
import BCHM.Session3.GStepsCoverBelow

/-! Termination over the retained fibre, including the case in which the
total dimension is the characteristic. We restrict each step to a unit
component and use the program only in smaller dimensions. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Strata
open Session1
variable {k : Type u} [Field k] {X Y : Variety k}
variable [IsAlgClosed k] {p : ℕ} [CharP k p] {P : Prime X} {K B H : Divisor X}
theorem floor_restriction_through_char (hp : p.Prime) (hr : ThroughChar p X)
    (h : LC K (P.divisor+B)) (N : PrimeNormalization P) {L G M : Divisor N.T}
    (hg : IsDifferent N K B L G) (hl : LC L G) (hc : Cartier H) (he : 0 ≤ H)
    (hz : H P = 0) (hu : ∀ R, H R ≠ 0 → B R = 1)
    (hm : ProperRestriction N.ν H M) (hm' : 0 ≤ M) (Q : Prime N.T) (hq : M Q ≠ 0) :
    G Q = 1 := by
  by_contra hn
  have hd : 0 ≤ B := by
    intro R
    by_cases e : P = R
    · subst R; exact hg.1.ge
    simpa [Prime.divisor,e] using h.1 R
  apply no_variation B H (G Q) (M Q) (lt_of_le_of_ne (hl.2.bound Q) hn)
    (lt_of_le_of_ne (hm' Q) (Ne.symm hq)) he hu hd
  intro x hx hxe
  have hc' : RCartier (K + (P.divisor + (B - x • H))) := by
    rw [← add_sub_assoc,← add_sub_assoc]
    exact realSub h.2.1.2.2 (realSmul (realCartier hc) x)
  have h' : LC K (P.divisor + (B - x • H)) := lcLower h hc'
    (add_nonneg (fun R => by simp [Prime.divisor,Finsupp.single_apply]; split <;> simp) hxe)
    (add_le_add_right (sub_le_self _ (smul_nonneg hx.le he)) _)
  have hd' : IsDifferent N K (B-x • H) L (G-x • M) := by
    obtain ⟨hb,K',hk,hres,hd⟩ := hg
    refine ⟨by simp [hb,hz],K',hk,hres,?_⟩
    simpa only [neg_smul,← sub_eq_add_neg,add_sub_assoc] using proper_add hd hm (-x)
  rcases BCHM.Bounded.Meeting.differentCoefficientCritical hp K _ h' N L _ hd' Q with hq'|⟨m,l,hm,hq',_⟩
  · left; simpa using hq'
  exact .inr ⟨m,l,hm,by simpa using hq'⟩

end BCHM.Session3.Strata
end
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Strata
open Session4
variable {k : Type u} [Field k] {X Y : Variety k}
variable [IsAlgClosed k] {p : ℕ} [CharP k p] {P : Prime X} {K B H : Divisor X}
private theorem normalize_through_char (P : Prime X) (hr : ThroughChar p X) :
    ∃ N : PrimeNormalization P, Set.range N.ν = P.locus ∧ ThroughChar p N.T := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure P.val
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : PrimeNormalization P := ⟨R,T,i,hc,hi.2,he,n,hf,hn⟩
  refine ⟨N,?_,hr.1,?_⟩
  · change Set.range (n.f ≫ i) = P.locus
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective n),Set.image_univ]
    exact he
  · have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {P.val}) :=
      (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
    change topologicalKrullDim T.S < _
    rw [dimensionOfModification n, hdim]
    exact (topologicalKrullDim_subspace_le _ _).trans_lt hr.2

private theorem lift_selected_through_char (hp : p.Prime) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∀ {X : Variety k} {K B H : Divisor X}, ThroughChar p X → LC K B → Cartier H → 0 ≤ H →
      LC K (B+t • H) → ∀ (J : Finset (Divisor X)) (x : X.S), J.card ≤ n →
      (∀ A ∈ J, UnitCut B A ∧ x ∈ support A) →
      ∃ z : X.S, z ⤳ x ∧ z ∉ support H ∧ ∀ A ∈ J, z ∈ support A := by
  induction n with
  | zero =>
    intro X K B H _ _ _ _ _ J x hcard _
    have he : J = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨_,genericPoint_specializes x,genericOutside H,by simp [he]⟩
  | succ n ih =>
    intro X K B H hr h hc he hL J x hcard hx
    rcases J.eq_empty_or_nonempty with hJ | ⟨A,hA⟩
    · exact ⟨_,genericPoint_specializes x,genericOutside H,by simp [hJ]⟩
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp (hx A hA).2
    have h1 := (hx A hA).1.2.2 P (Finsupp.mem_support_iff.mp hP)
    obtain ⟨N,hN,hr'⟩ := normalize_through_char P hr
    obtain ⟨y,hy⟩ := hN.symm.subset hxP
    let D := B-P.divisor
    have hd : D P = 0 := by simp [D,h1,Prime.divisor]
    have heq : P.divisor+D = B := by unfold D; abel
    have h' : LC K (P.divisor+D) := heq.symm ▸ h
    obtain ⟨L,G,hG,hg⟩ := BCHM.Bounded.Meeting.adjunctionCritical hp K D h' hd N
    have hH : H P = 0 := by
      have hle := hL.2.bound P
      rw [Finsupp.add_apply,h1,Finsupp.smul_apply,smul_eq_mul] at hle
      exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [hle]) ht) (he P)
    obtain ⟨M,hM,hm,hpos,hs⟩ := restrict h.2.1.1 N hN hc he hH
    have hnew : LC L (G+t • M) := by
      have hL' : LC K (P.divisor+(D+t • H)) := by rwa [← add_assoc,heq]
      refine ⟨add_nonneg hg.1 (smul_nonneg ht.le hpos),BCHM.Bounded.Meeting.subLcCritical hp K _ hL' N L _ ?_⟩
      obtain ⟨_,K',hk,hres,hg⟩ := hG
      refine ⟨by simp [hd,hH],K',hk,hres,?_⟩
      simpa only [add_assoc] using proper_add hg hm t
    let I := J.filter (fun R => R P = 0)
    have chooseM (R : I) : ∃ F : Divisor N.T, UnitCut G F ∧ support F = N.ν ⁻¹' support R.val := by
      obtain ⟨hR,hz⟩ := Finset.mem_filter.mp R.property
      obtain ⟨⟨hc',he',hu⟩,_⟩ := hx R.val hR
      obtain ⟨F,hf,hf',hF,hS⟩ := restrict h.2.1.1 N hN hc' he' hz
      refine ⟨F,⟨hf,hF,floor_restriction_through_char hp hr h' N hG hg hc' he' hz ?_ hf' hF⟩,hS⟩
      intro Q hQ
      have hne : P ≠ Q := fun e => hQ (e ▸ hz)
      simp [D,Prime.divisor,hne,hu Q hQ]
    choose F hF using chooseM
    have hcard' : (Finset.univ.image F).card ≤ n := by
      have hlt : I ⊂ J := ⟨Finset.filter_subset _ _,fun hsub =>
        Finsupp.mem_support_iff.mp hP (Finset.mem_filter.mp (hsub hA)).2⟩
      have hlt' := Finset.card_lt_card hlt
      have hle : (Finset.univ.image F).card ≤ I.card := by
        simpa using Finset.card_image_le (s := Finset.univ) (f := F)
      omega
    obtain ⟨z,hzy,hz,hz'⟩ := ih hr' hg hM hpos hnew _ y hcard' (by
      rintro _ hR
      obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hR
      refine ⟨(hF R).1,?_⟩
      rw [(hF R).2,Set.mem_preimage,hy]
      exact (hx R.val (Finset.mem_filter.mp R.property).1).2)
    refine ⟨N.ν z,(hzy.map N.ν.continuous).trans (specializes_of_eq hy),?_,fun R hR => ?_⟩
    · exact fun hmem => hz (hs.symm.subset hmem)
    by_cases hzero : R P = 0
    · let R' : I := ⟨R,Finset.mem_filter.mpr ⟨hR,hzero⟩⟩
      exact (hF R').2.subset (hz' (F R') (Finset.mem_image.mpr ⟨R',Finset.mem_univ _,rfl⟩))
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hzero,hN.subset (Set.mem_range_self _)⟩

theorem perturbation_misses_through_char (hp : p.Prime) (hr : ThroughChar p X) (hf : QFactorial X)
    (h : Dlt K B) (hH : Cartier H) (he : 0 ≤ H) {t : ℝ} (ht : 0 < t) (hL : LC K (B+t • H))
    {x : X.S} (hx : Stratum B (closure {x})) : x ∉ support H := by
  obtain ⟨J,_,hu,_,hs,hm⟩ := hx
  have chooseA (P : J) : ∃ A : Divisor X, UnitCut B A ∧ support A = P.val.locus := by
    obtain ⟨m,hm,hc⟩ := hf P.val.divisor (fun Q => by
      by_cases e : P.val = Q
      · exact ⟨1, by simp [Prime.divisor,e]⟩
      · exact ⟨0, by simp [Prime.divisor,e]⟩)
    have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    refine ⟨m • P.val.divisor,⟨hc,nsmul_nonneg (fun Q => by
      simp [Prime.divisor,Finsupp.single_apply]; split <;> simp) _,fun Q hQ => ?_⟩,?_⟩
    · by_cases e : P.val = Q
      · exact e ▸ hu P.val P.property
      simp [Prime.divisor,e] at hQ
    ext y
    constructor
    · intro hmem
      obtain ⟨Q,hQ,hy⟩ := Set.mem_iUnion₂.mp hmem
      by_cases e : P.val = Q
      · rw [e]; exact hy
      exact (Finsupp.mem_support_iff.mp hQ (by simp [Prime.divisor,e])).elim
    exact fun hy => Set.mem_iUnion₂.mpr
      ⟨P.val,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor,hne]),hy⟩
  choose A hA using chooseA
  obtain ⟨z,hz,hn,hz'⟩ := lift_selected_through_char hp t ht (Finset.univ.image A).card hr h.1 hH he hL
    _ x le_rfl (by
      rintro _ hR
      obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hR
      exact ⟨(hA R).1,(hA R).2.symm.subset (hs R.val R.property (subset_closure rfl))⟩)
  have hsub : closure {z} ⊆ closure {x} := by
    refine hm _ isIrreducible_singleton.closure (fun P hP => ?_)
      (closure_minimal (Set.singleton_subset_iff.mpr hz.mem_closure) isClosed_closure)
    let R : J := ⟨P,hP⟩
    exact closure_minimal (Set.singleton_subset_iff.mpr ((hA R).2.subset
      (hz' (A R) (Finset.mem_image.mpr ⟨R,Finset.mem_univ _,rfl⟩)))) isClosed_closure
  intro hmem
  exact hn (closure_minimal (Set.singleton_subset_iff.mpr hmem) (Session3.supportClosed H)
    (hsub (subset_closure rfl)))

end BCHM.Session3.Strata
end
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Strata
open Session4 Session1 BCHM.Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] {X U : Variety k}
    {K B G : Divisor X} {s t : Stage U} {v : ℝ}
theorem perturbation_real_through_char (hp : p.Prime) (hr : ThroughChar p X) (hf : QFactorial X)
    (h : Dlt K B) (he : 0 ≤ G) (hL : LC K (B+G))
    {x : X.S} (hx : Stratum B (closure {x})) : x ∉ support G := by
  intro hmem
  obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hmem
  have hq : QCartier P.divisor := by
    apply hf
    intro Q
    by_cases e : P = Q
    · exact ⟨1, by simp [Prime.divisor,e]⟩
    · exact ⟨0, by simp [Prime.divisor,e]⟩
  obtain ⟨m,hm,hM⟩ := hq
  have hp' : 0 < G P := lt_of_le_of_ne (he P) (Finsupp.mem_support_iff.mp hP).symm
  have hpos : 0 ≤ m • P.divisor := nsmul_nonneg (fun Q => by
    simp [Prime.divisor,Finsupp.single_apply]; split <;> simp) m
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine perturbation_misses_through_char hp hr hf h hM hpos (div_pos hp' hm') ?_ hx
    (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor,hm'.ne']),hxP⟩)
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ hm'.ne']
  have hle : G P • P.divisor ≤ G := by
    intro Q
    by_cases e : P = Q
    · subst Q; simp [Prime.divisor]
    simpa [Prime.divisor,e] using he Q
  have ha := h.1.2.1
  refine ⟨?_,⟨ha.1,ha.2.1,realCartierOfFactorial hf _⟩,?_⟩
  · rw [← div_mul_cancel₀ (G P) hm'.ne',← smul_smul,Nat.cast_smul_eq_nsmul]
    exact add_nonneg h.1.1 (smul_nonneg (div_pos hp' hm').le hpos)
  intro W hw a E
  obtain ⟨d,⟨L,hl,hp,hc⟩,hd⟩ := hL.2.2 W hw a E
  obtain ⟨M,hm,_⟩ := pullbackExists ha.1 hw a (G - G P • P.divisor) (realCartierOfFactorial hf _)
  have hn := (hm E).nonneg ha.1 (sub_nonneg.mpr hle)
  refine ⟨d+M E,⟨L,hl,hp,?_⟩,add_nonneg hd hn⟩
  have hh := hc.add_smul (hm E) (-1)
  rw [neg_one_smul,← sub_eq_add_neg,add_sub_assoc,add_sub_assoc,sub_sub_cancel,neg_one_mul,← sub_eq_add_neg,sub_sub] at hh
  exact hh

theorem generic_target_through_char (hp : p.Prime) (hr : ThroughChar p s.X) (htarget : ThroughChar p t.X)
    (w : Wall s t v) (hv : 0 < v) (y : t.X.S) (hy' : Stratum t.B (closure {y})) :
    IsoAt w.f.f (w.g.f y) ∧ IsoAt w.g.f (w.g.f y) := by
  have hym : y ∈ support t.B := by
    obtain ⟨J,⟨P,hP⟩,hu,_,hs,_⟩ := hy'
    exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr ((hu P hP).trans_ne one_ne_zero),
      hs P hP (subset_closure rfl)⟩
  obtain ⟨u,hu⟩ := place_at hp t.pair.1.2.1 y hym
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  obtain ⟨T,a,b,ht,he⟩ := commonModel hy w.b u.a
  obtain ⟨F,hF⟩ := (b.primeOver u.normal u.E).exists
  let l := composeModification a w.a
  let r := composeModification b u.a
  have comm : l.f ≫ w.f.f = r.f ≫ w.g.f := by
    change (a.f ≫ w.a.f) ≫ _ = (b.f ≫ u.a.f) ≫ _
    rw [Category.assoc,w.comm,← Category.assoc,he]
  have tr {D : Divisor s.X} {G : Divisor t.X} (hd : SameTransform w.a w.b D G) :
      SameTransform l r D G := by
    intro J P Q hP hQ
    let R : Prime w.W := ⟨_,Resolution.coheight_one w.a hx _ (by
      change Order.coheight (l.f J.val) = 1; rw [hP,P.property])⟩
    refine hd R P Q hP ?_
    change w.b.f (a.f J.val) = _
    rw [← Scheme.Hom.comp_apply,he]
    exact hQ
  obtain ⟨K,hK,hKx,hKy⟩ := w.canonical
  obtain ⟨L,⟨hL,hpL⟩,_⟩ := canonicalLift a w.normal ht K hK
  have hl : PushesTo l L s.K := PushesTo.compose rfl hx w.normal hKx hpL
  have hr' : PushesTo r L t.K := PushesTo.compose he hy w.normal hKy hpL
  let W : Wall s t v := { w with
    W := T
    normal := ht
    a := l
    b := r
    comm := comm
    canonical := ⟨L,hL,hl,hr'⟩
    boundary := tr w.boundary
    scaling := tr w.scaling }
  let φ : BirationalContraction w.f.f :=
    ⟨t.X,hy,w.g.f,w.g.projective,T,ht,l,r,comm,by
      intro E he
      apply Resolution.coheight_one w.f w.cf.2.1
      rw [← Scheme.Hom.comp_apply,comm,Scheme.Hom.comp_apply]
      exact w.small ⟨_,he⟩⟩
  obtain ⟨A,hA,heA,_,_,hpert⟩ := Dilution.dltPerturbation hp w.f.f w.f.projective s.K s.B _
    s.pair (semiample_of_ample hx _ w.neg) 1 one_pos
  obtain ⟨hpair,_,_⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hpair
  obtain ⟨G,hG,_⟩ := transformUnique hx φ A
  have hrel : RelLinEq w.f.f (s.D+A) 0 := heA.congrDiff (by abel)
  have htr : TransformsTo φ (s.D+A) (t.D+G) := by
    intro J P Q hP hQ
    simp only [Stage.D,Finsupp.add_apply,hG J P Q hP hQ,W.boundary J P Q hP hQ,
      (hr' Q J hQ).symm.trans (hl P J hP)]
  obtain ⟨_,M,hm,hm'⟩ := Session5.transportRelation hx φ hrel htr
    (show TransformsTo φ 0 0 from fun _ _ _ _ _ => rfl)
  rw [sub_zero] at hm hm'
  have hGe : 0 ≤ G := by
    intro Q
    obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal Q
    let P : Prime s.X := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
    rw [hG E P Q rfl hE]
    exact hA P
  have hlc : LC t.K (t.B+G) := by
    rw [Stage.D,add_assoc] at hm hm'
    have hsub : SubPair L (M-L) := ⟨ht,hL,by
      rw [add_sub_cancel]
      exact pullRCartier l hx ht hpair.1.2.1.2.2 hm⟩
    have hlc' := (Dilution.subLcCrepant l hpair.1.2.1 hsub hl
      (by simpa using hm)).mp hpair.1.2
    refine ⟨add_nonneg t.pair.1.1 hGe,(Dilution.subLcCrepant r
      ⟨hy,t.pair.1.2.1.2.1,realCartierOfFactorial t.fac _⟩ hsub hr' ?_).mpr hlc'⟩
    simpa using hm'
  have hn := perturbation_real_through_char hp htarget t.fac t.pair hGe hlc hy'
  obtain ⟨_,_,D,N,_,_,hD,hN,hle,_⟩ := wall_difference W 0 hv
  have hfy : r.f F.val = y := by
    change u.a.f (b.f F.val) = _
    rw [hF]
    exact hu
  have hlow : D F ≤ M F := by
    have hh := (hm F).add_smul (hD F) (-1)
    rw [neg_one_smul,← sub_eq_add_neg,add_sub_cancel_left,neg_one_mul,← sub_eq_add_neg] at hh
    exact sub_nonneg.mp (hh.nonneg hx hA)
  have heq : M F = N F := by
    have hh := (hm' F).add_smul (hN F) (-1)
    rw [neg_one_smul,← sub_eq_add_neg,add_sub_cancel_left,neg_one_mul,← sub_eq_add_neg] at hh
    let O : t.X.S.Opens := ⟨(support G)ᶜ,(Session3.supportClosed G).isOpen_compl⟩
    apply sub_eq_zero.mp
    apply coeff_local_zero hy O (show r.f F.val ∈ O from by rw [hfy]; exact hn) hh
    intro P hP
    exact by_contra fun h => hP (Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr h,subset_closure rfl⟩)
  have hEq : N F = D F := le_antisymm (hle F) (hlow.trans_eq heq)
  obtain ⟨hf,hg⟩ := iso_of_zero W hD hN hle F hEq
  have hfy' : w.f.f (l.f F.val) = w.g.f y := by
    rw [← Scheme.Hom.comp_apply,comm,Scheme.Hom.comp_apply,hfy]
  change IsoAt w.f.f (w.f.f (l.f F.val)) at hf
  change IsoAt w.g.f (w.g.f (r.f F.val)) at hg
  rw [hfy'] at hf
  rw [hfy] at hg
  exact ⟨hf,hg⟩

end BCHM.Session3.Strata
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Graphs.OpenSteps
open Session3
variable {k : Type u} [Field k] {W U X : Variety k} {f : W.S ⟶ U.S}
    {p : ℕ} (D : OpenSteps f) (z : U.S)
theorem preceding_through_char [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X)
    (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j) (i : ℕ) :
    ∃ e : Floor (D.S (i+1)).stage ↪ Floor (D.S i).stage,
      ∀ Q, D.tracks z i (e Q).val Q.val := by
  let w := D.w i
  have hi : ThroughChar p (D.S i).stage.X := ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
  have ht : ThroughChar p (D.R i).X := ⟨hd.1,((Session4.dimensionOfModification w.g).trans
    (Session4.dimensionOfModification w.f).symm).trans_lt hi.2⟩
  obtain ⟨e,he⟩ := predecessor w
  obtain ⟨u,j,hou,hu,hj,heq,hj',hk,hb,hc⟩ := D.shrink i
  let g : Floor (D.S (i+1)).stage ↪ Floor (D.R i) :=
    ⟨fun Q => ⟨Open.prime j Q.val,(((Open.proper j).mp hb).2 Q.val).symm.trans Q.property⟩,
      fun _ _ h => Subtype.ext ((Open.prime j).injective (congrArg Subtype.val h))⟩
  refine ⟨g.trans e,fun Q => ?_⟩
  have hunit := (g Q).property
  obtain ⟨hl,hr⟩ := Strata.generic_target_through_char hp hi ht w (D.pos i) (g Q).val.val
    (unitPrimeStratum _ _ hunit)
  have hsq : j ≫ (D.R i).π ≫ (D.S i).j = (D.S (i+1)).stage.π ≫ (D.S (i+1)).j := by
    rw [← Category.assoc,heq,Category.assoc,hu]
  have hret : ((D.R i).π ≫ (D.S i).j ≫ f) ⁻¹' {z} ⊆ Set.range j := by
    have := (D.S i).openImage
    rw [hj']
    intro x hx
    obtain ⟨a,ha⟩ := keeps (i+1) (show (D.S i).j ((D.R i).π x) ∈ f ⁻¹' {z} from hx)
    refine ⟨a,(D.S i).j.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply,hu,ha]
  refine ⟨?_,?_,j,hj,hk,hb,hc,hsq,hret,he (g Q),hr,u,hou,heq,hj',hu⟩
  · change (D.S i).j ((D.S i).stage.π (e (g Q)).val.val) = _
    rw [← w.left,Scheme.Hom.comp_apply,he]
    change (D.S i).j ((w.g.f ≫ w.q) (j Q.val.val)) = _
    rw [w.right]
    change (j ≫ (D.R i).π ≫ (D.S i).j) Q.val.val = _
    exact congrArg (fun a : (D.S (i+1)).stage.X.S ⟶ W.S => a Q.val.val) hsq
  · change IsoAt w.f.f (w.f.f (e (g Q)).val.val)
    rw [he]
    exact hl

variable {D z} {P : ∀ i, Prime (D.S i).stage.X}
end BCHM.Graphs.OpenSteps
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Session3 Directed
variable {k : Type u} [Field k] {W U X : Variety k} {s : Stage W} {P : Prime s.X}
variable {A : OpenReplacement s P} {N : PrimeNormalization P}
variable [IsAlgClosed k] {p : ℕ} [CharP k p]
theorem cut_exists_through_char (hp : p.Prime) (hd : ThroughChar p s.X) (A : OpenReplacement s P)
    (N : PrimeNormalization P) : Nonempty (Cut A N) := by
  have he : P.divisor+(A.B-P.divisor) = A.B := by abel
  have hb : (A.B-P.divisor) P = 0 := by simp [Prime.divisor,A.unit]
  have h : Dlt s.K (P.divisor+(A.B-P.divisor)) := by rw [he]; exact A.pair
  obtain ⟨L,Θ,hΘ,hlc⟩ := BCHM.Bounded.Meeting.adjunctionCritical hp _ _ h.1 hb N
  exact ⟨⟨L,Θ,hΘ,BCHM.Bounded.Meeting.kltCritical hp s.fac _ _ h hb
    (by rw [he]; exact Single.plt A) N L Θ hΘ hlc⟩⟩

theorem Cut.bound_through_char (hp : p.Prime) (hd : ThroughChar p s.X)
    (T : Cut A N) {I : Set ℝ} (hi : Set.range A.B ⊆ I) (Q : Prime N.T) :
    T.Θ Q ∈ coefficients I := by
  let G := A.B-P.divisor
  have h : LC s.K (P.divisor + G) := by
    rw [show P.divisor+G = A.B by unfold G; abel]
    exact A.pair.1
  rcases BCHM.Bounded.Meeting.differentCoefficientCritical hp _ _ h N _ _ T.diff Q with hq|⟨m,l,hm,he,_⟩
  · exact .inl hq
  let a := ∑ R ∈ G.support, (l R : ℝ)*G R
  have hsum : a ≤ 1 := by
    have hlt : 1-(1-a)/m < 1 := he ▸ kltBelowOne _ _ T.klt Q
    have hpos : (0:ℝ) < m := by exact_mod_cast hm
    have hdiv : 0 < (1-a)/m := by linarith only [hlt]
    exact (sub_pos.mp (by simpa using (lt_div_iff₀ hpos).mp hdiv)).le
  refine .inr ⟨(a,m),⟨⟨?_,hsum⟩,hm⟩,he.symm⟩
  apply (AddSubmonoid.closure I).sum_mem
  intro R hR
  have hn : P ≠ R := fun e => Finsupp.mem_support_iff.mp hR (e ▸ T.diff.1)
  have hg : G R ∈ I := hi ⟨R,by simp [G,Prime.divisor,hn]⟩
  rw [← nsmul_eq_mul]
  exact (AddSubmonoid.closure I).nsmul_mem (AddSubmonoid.subset_closure hg) _

variable {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X}
    (B : ∀ i, OpenReplacement (D.S i).stage (R i))
    (step : ∀ i, Nonempty (OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1))))
end BCHM.Graphs.Cuts
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Inversion
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X Y V : Variety k} {s t : Stage V} {v : ℝ}
variable {w : Wall s t v} {P : Prime s.X} {Q : Prime t.X}
    {N : PrimeNormalization P} {T : PrimeNormalization Q}
variable (S : Square w N T)
theorem Square.outgoing_through_char (hp : p.Prime) (ht : ThroughChar p t.X) (hv : 0 < v)
    {L Θ : Divisor N.T} (hd : IsDifferent N s.K (s.B-P.divisor) L Θ)
    (hL : KltPair L Θ) (hQ : t.B Q = 1) :
    ∃ J Γ : Divisor T.T, IsDifferent T t.K (t.B-Q.divisor) J Γ ∧
      Nonempty (Frames S L Θ J Γ) := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  obtain ⟨hP,K',⟨u,hu⟩,hr,hres⟩ := hd
  have hz := adjoint_zero hx N hr hP
  rw [add_assoc,add_sub_cancel] at hz hres
  obtain ⟨K,hK,ha,hb⟩ := w.canonical
  obtain ⟨F,hF,_⟩ := principalExists (w.a.pull u) ((map_ne_zero _).mpr hu.1)
  let z := w.b.pull.symm (w.a.pull u)
  obtain ⟨A,hA,_⟩ := principalExists z ((map_ne_zero _).mpr hF.1)
  let H := t.K + A
  have hH : Principal (H-t.K) z := by simp [H,hA]
  have hg : Principal F (w.b.pull z) := by simpa [z] using hF
  obtain ⟨M,hM,hm,hres'⟩ := residue_frames S.M S.a hx w.normal S.left S.sq hr
    (hK.changeFrame hF) (transport_shift w.a hx w.normal ha hu hF)
  obtain ⟨J,hJ,_⟩ := pushforwardUnique S.b T.normal S.M.normal M
  have hr' := descend_residue hy w.normal S.right S.sq' hres'
    (transport_shift w.b hy w.normal hb hH hg) hJ
  have hq : (t.B-Q.divisor) Q = 0 := by simp [hQ,Prime.divisor]
  have hlc : LC t.K (Q.divisor+(t.B-Q.divisor)) := by
    rw [add_sub_cancel]; exact t.pair.1
  obtain ⟨Γ,hΓ⟩ := BCHM.Bounded.Meeting.restrictBranch t.K _ hlc hq T H J ⟨z,hH⟩ hr'
  refine ⟨J,Γ,⟨hq,H,⟨z,hH⟩,hr',hΓ⟩,?_⟩
  have hz' := adjoint_zero hy T hr' hq
  rw [add_assoc,add_sub_cancel] at hz' hΓ
  have hc : RCartier (J+Γ) := by
    obtain ⟨r,c,_,F,hF,_,he⟩ := restrictProper hy hΓ
    exact ⟨r,c,F,fun i => (hF i).2.1,he⟩
  obtain ⟨_,_,D,G,_,_,hD,hG,hle,_⟩ := Directed.wall_difference w 0 hv
  obtain ⟨D',hd',_⟩ := pullbackExists N.normal S.M.normal S.a _ hL.1.2.2
  obtain ⟨G',hg',_⟩ := pullbackExists T.normal S.M.normal S.b _ hc
  have h₁ := adjoint_pull N S.M w.a S.a S.sq hx (realCartierOfFactorial s.fac _)
    hz hres hD (Directed.principal_pull w.a hu hF) hd'
  have h₂ := adjoint_pull T S.M w.b S.b S.sq' hy (realCartierOfFactorial t.fac _)
    hz' hΓ hG (Directed.principal_pull w.b hH hg) hg'
  refine ⟨⟨M,hM,hm,hJ,D,G,hD,hG,hle,D',G',hd',hg',?_⟩⟩
  simpa only [add_sub_add_right_eq_sub] using subtract_proper h₁ h₂

end BCHM.Graphs.Cuts
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Inversion Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U V W : Variety k} {s : Stage V} {P : Prime s.X}
theorem scaled_exists_through_char (hp : p.Prime) (hd : ThroughChar p s.X) (A : OpenReplacement s P)
    (N : PrimeNormalization P) (hz : s.C P = 0) : Nonempty (Scaled A N) := by
  obtain ⟨T⟩ := cut_exists_through_char hp hd A N
  obtain ⟨C,hC⟩ := Adjunction.properReal s.pair.1.2.1.1 (generic_prime N).1
    s.C (realCartierOfFactorial s.fac _) hz
  exact ⟨⟨T,C,hC,hz⟩⟩

variable {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X} {i : ℕ}
variable {A : OpenReplacement (D.S i).stage (R i)}
    {B : OpenReplacement (D.S (i+1)).stage (R (i+1))}
    {N : PrimeNormalization (R i)} {T : PrimeNormalization (R (i+1))}
variable {X : Scaled A N} {Y : Scaled B T}
end BCHM.Graphs.Cuts
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Directed Inversion
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {X Y V W : Variety k} {s : Stage V} {P : Prime s.X} {N : PrimeNormalization P}
    {x : ℝ}
theorem Reserve.big_through_char (F : Reserve s P x) (hp : p.Prime) (hd : ThroughChar p s.X)
    {L Θ : Divisor N.T} (he : IsDifferent N s.K (F.B-P.divisor) L Θ) :
    Big (N.ν ≫ s.π) Θ := by
  have hx := s.pair.1.2.1.1
  obtain ⟨A,ha,hA,hf⟩ := F.ample
  have h₀ : A P = 0 := le_antisymm (by simpa [Fraction,F.unit] using hf P) (ha P)
  have hle := hf.trans (fraction_le F.pair.1.1)
  have h := dlt_lower F.pair (realCartierOfFactorial s.fac _) (sub_nonneg.mpr hle)
    (sub_le_self _ ha)
  have h₁ : (F.B-A-P.divisor) P = 0 := by simp [F.unit,Prime.divisor,h₀]
  have h₂ : Dlt s.K (P.divisor+(F.B-A-P.divisor)) := by rw [add_sub_cancel]; exact h
  obtain ⟨H,hH⟩ := Adjunction.properReal hx (generic_prime N).1 A (ampleReal hA) h₀
  have hH : ProperRestriction N.ν A H := hH
  have hl : IsDifferent N s.K (F.B-A-P.divisor) L (Θ-H) := by
    obtain ⟨_,J,hj,hr,hs⟩ := he
    refine ⟨h₁,J,hj,hr,?_⟩
    rw [show F.B-A-P.divisor = F.B-P.divisor-A by abel,
      ← add_sub_assoc (J+P.divisor) (F.B-P.divisor),← add_sub_assoc L Θ]
    exact subtract_proper hs hH
  have hn := BCHM.Bounded.Meeting.differentNonnegativeCritical hp _ _ h₂.1 N L _ hl
  have := N.closed
  have := N.finite
  have : IsAffineHom N.ν := by unfold PrimeNormalization.ν; infer_instance
  obtain ⟨G,hg,hG⟩ := ample_finite hx N.normal N.ν hA
  have hp' : ProjectiveOver (N.ν ≫ s.π) :=
    ⟨IsProjectiveMorphism.comp (cut_projective N).1 s.proj.1,
      by rw [Category.assoc,s.proj.2,(cut_projective N).2]⟩
  have hnum := restrict_num hx N.normal (cut_projective N).2 hg (restrictProper hx hH)
    (numericalOfLinear _ s.proj hx _ _ (RelLinEq.refl s.π A))
  obtain ⟨D,hD,hDH⟩ := bigOfNumerical _ hp' N.normal G H hnum ⟨G,hG,le_rfl⟩
  exact ⟨D,hD,hDH.trans (sub_nonneg.mp hn)⟩

theorem Reserve.on_cut_through_char (F : Reserve s P x) (hp : p.Prime) (hd : ThroughChar p s.X)
    {A : OpenReplacement s P} (Y : Scaled A N) (j : V.S ⟶ W.S) [IsOpenImmersion j]
    (hπ : ProjectiveOver (N.ν ≫ s.π ≫ j)) :
    ∃ L Θ : Divisor N.T, KltPair L Θ ∧ Big (N.ν ≫ s.π ≫ j) Θ ∧
      NumEq (N.ν ≫ s.π ≫ j) (L+Θ) (Y.L+Y.Θ+x • Y.C) := by
  obtain ⟨T⟩ := cut_exists_through_char (s := altered s F.B F.pair) (P := P) hp hd F.repl N
  have hf := cut_projective N
  have hp' : ProjectiveOver (N.ν ≫ s.π) :=
    ⟨IsProjectiveMorphism.comp hf.1 s.proj.1,by rw [Category.assoc,s.proj.2,hf.2]⟩
  have h : RelLinEq s.π (s.K+F.B) (s.K+A.B+x • s.C) := by
    rw [add_assoc]
    exact (RelLinEq.refl s.π s.K).add (F.rel.trans (A.rel.add (RelLinEq.refl _ _)).symm)
  have hn := restrict_num s.pair.1.2.1.1 N.normal hf.2 T.restrict
    (restrictLinear Y.toCut.restrict (restrictProper s.pair.1.2.1.1 Y.scale) x)
    (numericalOfLinear _ s.proj s.pair.1.2.1.1 _ _ h)
  rw [← Category.assoc] at hπ ⊢
  refine ⟨T.L,T.Θ,T.klt,over_base j hp' hπ N.normal (F.big_through_char hp hd T.diff),
    hn.1,fun C hc => hn.2 C ?_⟩
  exact fun u v => j.isOpenEmbedding.injective (hc u v)

end BCHM.Graphs.Cuts
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.OpenSteps
open Session3 Directed
variable {k : Type u} [Field k] {W U : Variety k} {f : W.S ⟶ U.S}
    (D : OpenSteps f) {t : ℝ} {p : ℕ}
variable [IsAlgClosed k] [CharP k p]
theorem track_at_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X) {z : U.S}
    (ho : D.Retains z) (h : ∃ᶠ i in atTop, D.activeAt z i) :
    ∃ y : U.S, y ⤳ z ∧ ∃ P, D.PrimeTrack y P ∧ ∃ᶠ i in atTop, D.changeAt z P i := by
  have keeps (i : ℕ) : f ⁻¹' {z} ⊆ Set.range (D.S i).j := by
    obtain ⟨O,hz,hO⟩ := ho i
    exact fun w hw => hO (show f w ∈ O from (show f w = z from hw).symm ▸ hz)
  choose e he using D.preceding_through_char z hp hd keeps
  let B (i : ℕ) (Q : Floor (D.S i).stage) :=
    ∃ x ∈ Q.val.locus, D.projection i x = z ∧ ¬ IsoAt (D.w i).f.f ((D.w i).f.f x)
  have hb : ∃ᶠ i in atTop, ∃ Q, B i Q := by
    refine h.mono ?_
    rintro i ⟨x,hx,hn,P,hP,hxP⟩
    exact ⟨⟨P,hP⟩,x,hxP,hx,hn⟩
  obtain ⟨Q,hQ,hfreq⟩ := Strata.compatible e B hb
  have hlink (i) := show D.tracks z i (Q i).val (Q (i+1)).val by
    simpa only [hQ] using he i (Q (i+1))
  let y := D.projection 0 (Q 0).val.val
  have hsame (i : ℕ) : D.projection i (Q i).val.val = y := by
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg f (hlink i).1.symm).trans ih
  have hy : y ⤳ z := by
    obtain ⟨j,x,hx,hh,_⟩ := hfreq.exists
    rw [← hsame j,← hh]
    exact (specializes_iff_mem_closure.mpr hx).map (D.projection j).continuous
  exact ⟨y,hy,fun i => (Q i).val,⟨fun i => (Q i).property,
    fun i => D.tracks_at ho hy (hlink i),hsame,
    hfreq.mono fun _ ⟨x,hx,_,hn⟩ => ⟨x,hx,hn⟩⟩,hfreq⟩

theorem horizontal_track_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X)
    {s : ℕ} (h : ∃ᶠ i in atTop, D.touches i s) :
    ∃ P, D.PrimeTrack (genericPoint U.S) P ∧
      ∃ᶠ i in atTop, D.changeAt (genericPoint U.S) P i := by
  have hact : ∃ᶠ i in atTop, D.activeAt (genericPoint U.S) i := by
    refine h.mono ?_
    rintro i ⟨x,Z,hx,hz,⟨J,⟨P,hP⟩,hu,_,hs,_⟩,_,hn⟩
    exact ⟨x,hx,hn,P,hu P hP,hs P hP hz⟩
  obtain ⟨y,hy,h'⟩ := D.track_at_through_char hp hd D.retains_generic hact
  rwa [show y = genericPoint U.S from (hy.antisymm (genericPoint_specializes _)).eq] at h'

end BCHM.Graphs.OpenSteps
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Inversion Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U V W : Variety k} {s t : Stage V} {v : ℝ}
    {P : Prime s.X} {Q : Prime t.X} {A : OpenReplacement s P} {B : OpenReplacement t Q}
theorem klt_diff_through_char (hp : p.Prime) (hd : ThroughChar p s.X) (A : OpenReplacement s P)
    (N : PrimeNormalization P) {J Γ : Divisor N.T}
    (h : IsDifferent N s.K (A.B-P.divisor) J Γ) : KltPair J Γ := by
  have h₂ : Dlt s.K (P.divisor+(A.B-P.divisor)) := by rw [add_sub_cancel]; exact A.pair
  refine BCHM.Bounded.Meeting.kltCritical hp s.fac _ _ h₂ h.1
    (by rw [add_sub_cancel]; exact Single.plt A) N J Γ h ?_
  exact ⟨BCHM.Bounded.Meeting.differentNonnegativeCritical hp _ _ h₂.1 N J Γ h,
    BCHM.Bounded.Meeting.subLcCritical hp _ _ h₂.1 N J Γ h⟩

theorem across_through_char (hp : p.Prime) (w : Wall s t v) (hv : 0 < v) (ht : ThroughChar p t.X)
    (hi : IsoAt w.f.f (w.f.f P.val)) (he : w.f.f P.val = w.g.f Q.val)
    (hb : SameTransform w.a w.b A.B B.B) (X : Model A) :
    ∃ Y : Model B, Nonempty (Across w X Y) := by
  obtain ⟨M,_⟩ := normalizeFloor Q
  let r : Wall (altered s A.B A.pair) (altered t B.B B.pair) v :=
    alteredWall w A.pair B.pair A.rel B.rel hb
  obtain ⟨S⟩ := square_exists r X.N M hi he
  obtain ⟨J,Γ,hΓ,⟨F⟩⟩ := S.outgoing_through_char hp ht hv X.X.diff X.X.klt B.unit
  have hk := klt_diff_through_char hp ht B M hΓ
  have hz : t.C Q = 0 := (w.scaling S.E _ _ S.left S.right).trans X.X.zero
  obtain ⟨C,hC⟩ := Adjunction.properReal t.pair.1.2.1.1 (generic_prime M).1
    t.C (realCartierOfFactorial t.fac _) hz
  let Y : Model B := ⟨M,⟨⟨J,Γ,hΓ,hk⟩,C,hC,hz⟩⟩
  obtain ⟨H,G,hH,hG,h⟩ := F.scaled hv X.X.zero X.X.scale hC
  refine ⟨Y,⟨⟨F.diagram hp A.unit X.X.klt hk,S.over,H,G,hH,hG,h,?_⟩⟩⟩
  intro x hx hn
  rw [← X.N.image] at hx
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := Resolution.surjective X.N.n y
  obtain ⟨a,rfl⟩ := Resolution.surjective S.a z
  have hmem : a ∈ support (F.A-F.B) := by
    by_contra h
    exact hn (F.iso hp A.unit a h).1
  obtain ⟨E,hE,he⟩ := Set.mem_iUnion₂.mp hmem
  refine ⟨E,(F.effective E).lt_of_ne (fun e => Finsupp.mem_support_iff.mp hE ?_),?_⟩
  · rw [Finsupp.sub_apply,e,sub_self]
  · exact (specializes_iff_mem_closure.mpr he).map (S.a.f ≫ X.π).continuous

variable {r : Stage U} {R : Prime r.X} {C : OpenReplacement r R}
theorem next_cut_through_char (hp : p.Prime) (hd : ThroughChar p r.X)
    (j : r.X.S ⟶ s.X.S) [IsOpenImmersion j] (hj : j ≫ s.X.toSpec = r.X.toSpec)
    {A : OpenReplacement s (Open.prime j R)} (Y : Model A)
    (hk : ProperRestriction j s.K r.K) (hb : ProperRestriction j A.B C.B)
    (hc : ProperRestriction j s.C r.C) :
    ∃ Z : Model C, Nonempty (Restriction j Y Z) := by
  obtain ⟨M,i,h,he,hs,hr⟩ := restrict_normalization j hj Y.N
  have hdiff := restrict_diff hj i he hs hk hb Y.X.diff
  have hklt := klt_diff_through_char hp hd C M hdiff
  have hscale : ProperRestriction M.ν r.C (Open.divisor i Y.X.C) := by
    have hsq := proper_along_open i Y.X.scale
    rw [hs] at hsq
    rw [show r.C = Open.divisor j s.C from Finsupp.ext ((Open.proper _).mp hc).2]
    exact open_proper j _ hsq
  let Z : Model C := ⟨M,⟨⟨_,_,hdiff,hklt⟩,_,hscale,(((Open.proper j).mp hc).2 _).trans Y.X.zero⟩⟩
  have res (D : Divisor Y.N.T) (hd : RCartier D) : ProperRestriction i D (Open.divisor i D) :=
    (Open.proper _).mpr ⟨hd,fun _ => rfl⟩
  refine ⟨Z,⟨⟨⟨i,h,he,rfl,rfl⟩,hs,hr,res _ ?_⟩⟩⟩
  obtain ⟨n,c,_,B,hB,_,eq⟩ := restrictProper s.pair.1.2.1.1 Y.X.scale
  exact ⟨n,c,B,fun l => (hB l).2.1,eq⟩

end BCHM.Graphs.Cuts
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X} {i : ℕ}
    {B : ∀ i, OpenReplacement (D.S i).stage (R i)}
theorem passage_exists_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X)
    (h : D.PrimeTrack z R) (u : OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1)))
    (X : Model (B i)) : ∃ Z : Model (B (i+1)), Nonempty (Passage (B := B) u X Z) := by
  have := u.isOpen
  let w := D.w i
  have ht : ThroughChar p (D.R i).X :=
    ⟨hd.1,((dimensionOfModification w.g).trans
      (dimensionOfModification w.f).symm).trans_le (D.dimension_le i) |>.trans_lt hd.2⟩
  obtain ⟨Y,⟨a⟩⟩ := across_through_char hp w (D.pos i) ht (h.linked i).2.1 u.common u.boundary X
  have hj : u.j ≫ (D.R i).X.toSpec = (D.S (i+1)).stage.X.toSpec := by
    rw [← (D.R i).proj.2,← (D.S i).overK,← Category.assoc (D.R i).π,
      ← Category.assoc,u.square,Category.assoc,(D.S (i+1)).overK,(D.S (i+1)).stage.proj.2]
  have hnext : ThroughChar p (D.S (i+1)).stage.X := ⟨hd.1,(D.dimension_le _).trans_lt hd.2⟩
  obtain ⟨Z,⟨b⟩⟩ := next_cut_through_char (C := B (i+1)) hp hnext u.j hj Y
    u.openCanonical u.openBoundary u.openScale
  exact ⟨Z,⟨⟨Y,a,b⟩⟩⟩

variable (B) (u : ∀ i, OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1)))
theorem path_exists_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X)
    (h : D.PrimeTrack z R) (hz : (D.S 0).stage.C (R 0) = 0) :
    ∃ X : ∀ i, Model (B i), ∀ i, Nonempty (Passage (B := B) (u i) (X i) (X (i+1))) := by
  obtain ⟨N,_⟩ := normalizeFloor (R 0)
  obtain ⟨S⟩ := scaled_exists_through_char hp hd (B 0) N hz
  let next (i : ℕ) (X : Model (B i)) :=
    (passage_exists_through_char (B := B) hp hd h (u i) X).choose
  let X := Nat.rec (motive := fun i => Model (B i)) ⟨N,S⟩ next
  exact ⟨X,fun i => (passage_exists_through_char (B := B) hp hd h (u i) (X i)).choose_spec⟩

variable (X : ∀ i, Model (B i))
    (w : ∀ i, Passage (B := B) (u i) (X i) (X (i+1)))
theorem outgoing_wf_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X) :
    {b | ∃ i, ∃ Q : Prime (w i).Y.pair.X, (w i).Y.pair.B Q = b}.IsWF := by
  apply (coefficients_wf (range_finite (B 0).B)
    (by rintro _ ⟨P,rfl⟩; exact (B 0).pair.1.1 P)).mono
  rintro _ ⟨i,Q,rfl⟩
  have ht : ThroughChar p (D.R i).X :=
    ⟨hd.1,((dimensionOfModification (D.w i).g).trans
      (dimensionOfModification (D.w i).f).symm).trans_lt ((D.dimension_le _).trans_lt hd.2)⟩
  refine (w i).Y.X.toCut.bound_through_char hp ht ?_ Q
  rintro _ ⟨P,rfl⟩
  apply initial B (fun j => ⟨u j⟩) i
  exact ⟨_,((u i).boundary _ (preceding (D.w i) P) P rfl (overPrime_eq (D.w i) P)).symm⟩

theorem no_rise_on_opens_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X) :
    ∀ᶠ i in atTop, ∀ E : Prime (w i).wall.g.W,
      Order.coheight ((w i).wall.g.b.f E.val) = 1 → (w i).wall.g.N E = (w i).wall.g.M E :=
  eventually_equal_open hp (fun i => (X i).pair) (fun i => (w i).Y.pair)
    (fun i => (w i).wall.g) (fun i => (w i).smaller.h) (outgoing_wf_through_char B u X w hp hd)

end BCHM.Graphs.Cuts
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Directed SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W V : Variety k} {f : W.S ⟶ U.S}
variable {D : OpenSteps f} {R : ∀ i, Prime (D.S i).stage.X} {z : U.S}
    {B : ∀ i, OpenReplacement (D.S i).stage (R i)}
    {u : ∀ i, OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1))}
    {X : ∀ i, Model (B i)}
    (w : ∀ i, Passage (B := B) (u i) (X i) (X (i+1)))
theorem eventual_active_through_char (y : U.S) (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X)
    (S : ∀ i, (X i).Lifted) (T : ∀ i, (w i).Y.Lifted)
    (h : ∀ i, Portion (T i).model (S (i+1)).model (u i).u) :
    ∀ᶠ i in atTop, Nonempty (Active ((D.S i).j ≫ f) y (S i).model (T i).model
      (D.changeAt y R i)) := by
  apply open_links (fun i => (D.S i).B) (fun i => (D.S i).j ≫ f) (fun i => (S i).model)
    (fun i => (T i).model) (fun i => (u i).u) h
  filter_upwards [no_rise_on_opens_through_char B u X w hp hd] with i hi
  obtain ⟨hr,ht,hs⟩ := (w i).wall.transform (D.pos i) hi
  apply forward_at (w i).wall.g (S i) (T i) (w i).wall.over hr ht hs
    (X i).X.cartier (w i).Y.X.cartier
  rintro ⟨x,hx,hhor,hn⟩
  obtain ⟨E,hE,he⟩ := (w i).wall.strict x hx hn
  refine ⟨E,hE,?_⟩
  have h' := he.map ((D.S i).j ≫ f).continuous
  rw [show ((D.S i).j ≫ f) ((D.S i).stage.π x) = y from hhor] at h'
  exact h'

end BCHM.Graphs.Cuts
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 SmallModels Inversion Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S} {D : OpenSteps f} {z y : U.S}
    {P : ∀ i, Prime (D.S i).stage.X} {B : ∀ i, OpenReplacement (D.S i).stage (P i)}
    {u : ∀ i, OpenSteps.SingleStep (z := y) D P i (B i) (B (i+1))}
    {X : ∀ i, Model (B i)} {t : ℝ}
theorem limit_on_lift_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X) (i : ℕ)
    (Z : Model (B i)) (F : Z.Lifted) (H : Reserve (D.S i).stage (P i) t) :
    ∃ L G, KltPair L G ∧ Big F.model.π G ∧
      NumEq F.model.π (L+G) (F.model.D+t • F.model.C) := by
  have hd' : ThroughChar p (D.S i).stage.X := ⟨hd.1,(D.dimension_le i).trans_lt hd.2⟩
  have hπ : ProjectiveOver (Z.N.ν ≫ (D.S i).stage.π ≫ 𝟙 _) := by
    rw [Category.comp_id]
    exact Z.projective
  have h := H.on_cut_through_char hp hd' Z.X (𝟙 _) hπ
  rw [Category.comp_id] at h
  obtain ⟨K,G,hk,hb,he⟩ := h
  exact F.representative hk hb he

theorem stops_on_prime_through_char (hp : p.Prime) (hd : ThroughChar p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (small : ∀ d < n, SmallFactorializations k d)
    (cover : ∀ V : Variety k, CoverBelow V n)
    (ho : D.Retains z) (hy : y ⤳ z) (h : D.PrimeTrack y P)
    (ht : Tendsto D.r atTop (𝓝 t))
    (res : ∀ i, Nonempty (Reserve (D.S i).stage (P i) t))
    (w : ∀ i, Passage (B := B) (u i) (X i) (X (i+1))) :
    ∀ᶠ i in atTop, ¬D.changeAt z P i := by
  obtain ⟨S,T,hq⟩ := factorialized_cuts w small dim
  let q := fun i => Classical.choice (hq i)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventual_active_through_char w z hp hd S T q)
  let G : Sequence f := {
    z := z
    B := fun i => (D.S (m+i)).B
    j := fun i => (D.S (m+i)).j
    op := fun i => (D.S (m+i)).openImage
    overK := fun i => (D.S (m+i)).overK
    opens := fun i => ho (m+i)
    S := fun i => (S (m+i)).model
    T := fun i => (T (m+i)).model
    point := fun i => by
      obtain ⟨x,hx⟩ := horizontal_lift (B := B) h (m+i) (X _) (S _)
      exact ⟨x,hx.symm ▸ hy⟩
    u := fun i => (u (m+i)).u
    base := fun i => (u (m+i)).base
    isOpen := fun i => (u (m+i)).baseOpen
    part := fun i => q (m+i)
    changes := fun i => D.changeAt z P (m+i)
    step := fun i => Classical.choice (hm (m+i) (Nat.le_add_right _ _)) }
  have hd' : topologicalKrullDim (G.S 0).X.S < n := by
    change topologicalKrullDim (S m).Y.S < n
    rw [dimensionOfModification (S m).m]
    exact (X m).dim ((D.dimension_le m).trans_eq dim)
  obtain ⟨H⟩ := res m
  obtain ⟨L,A,hl,ha,he⟩ := limit_on_lift_through_char (B := B) hp hd m (X m) (S m) H
  have shift : Tendsto (fun i : ℕ => m+i) atTop atTop := by
    simpa only [Nat.add_comm _ m] using tendsto_add_atTop_nat m
  have hstop : ∀ᶠ i in atTop, ¬ D.changeAt z P (m+i) :=
    G.stops hp cover hd' L A hl ha (fun i => D.r (m+i)) (ht.comp shift) he
      (fun i => nef_on_lift (B := B) (m+i) (X _) (S _))
  obtain ⟨j,hj⟩ := eventually_atTop.mp hstop
  refine eventually_atTop.mpr ⟨m+j,fun i hi => ?_⟩
  simpa only [Nat.add_sub_of_le (show m ≤ i by omega)] using hj (i-m) (by omega)

end BCHM.Graphs.Cuts
namespace BCHM.Graphs.OpenSteps
open Cuts
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}
theorem stratum_of_lower_through_char (D : OpenSteps f) (hp : p.Prime)
    (hd : ThroughChar p (D.S 0).stage.X) (n : ℕ)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (small : ∀ d < n, SmallFactorializations k d)
    (cover : ∀ V : Variety k, CoverBelow V n)
    (t : ℝ) (hc : D.controlled t) (s : ℕ) :
    ∀ᶠ i in atTop, ¬D.touches i s := by
  by_contra hn
  have ht : ∃ᶠ i in atTop, D.touches i s :=
    (not_eventually.mp hn).mono fun _ h => not_not.mp h
  obtain ⟨P,h,hchanges⟩ := D.horizontal_track_through_char hp hd ht
  obtain ⟨B,_,_,hs⟩ := h.replace hp hc.ample
  let u := fun i => Classical.choice (hs i)
  obtain ⟨X,w⟩ := path_exists_through_char B u hp hd h (hc.zero (h.unit 0))
  have hstop := stops_on_prime_through_char (u := u) (X := X) hp hd dim small cover
    D.retains_generic (specializes_refl _) h hc.2.2.1 (hc.reserve hp h)
    (fun i => Classical.choice (w i))
  obtain ⟨i,hi,hni⟩ := (hchanges.and_eventually hstop).exists
  exact hni hi

end BCHM.Graphs.OpenSteps
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
universe u
namespace BCHM.Graphs.OpenSteps
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}
theorem stratum_through_char (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (hd : ThroughChar p (D.S 0).stage.X) (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (t : ℝ) (hc : D.controlled t) (s : ℕ) :
    ∀ᶠ i in atTop, ¬ D.touches i s := by
  exact D.stratum_of_lower_through_char hp hd n dim (fun d h => (ih k d (by omega)).factorialize)
    (fun _ => Cuts.cover_of_range hp ih) t hc s

end BCHM.Graphs.OpenSteps
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.OpenSteps
open Cuts
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}
theorem avoids_at_through_char (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (hd : ThroughChar p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (ha : AmpleCartier (D.S 0).stage.π (D.S 0).stage.C)
    (hf : AmpleFraction (D.S 0).stage.π (D.S 0).stage.B) :
    ∀ᶠ i in atTop, ¬ D.activeAt z i := by
  by_contra hn
  have ht : ∃ᶠ i in atTop, D.activeAt z i :=
    (not_eventually.mp hn).mono fun _ h => not_not.mp h
  have ho := D.retains_of_active z keeps ht
  obtain ⟨y,hy,R,h,hfreq⟩ := D.track_at_through_char hp hd ho ht
  obtain ⟨B,_,_,step⟩ := h.replace hp hf
  have hz : (D.S 0).stage.C (R 0) = 0 := by
    obtain ⟨δ,hδ,hctl⟩ := hδ
    have hh := hctl (R 0)
    simp only [Fraction,Finsupp.filter_apply,h.unit 0,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hδ) (hc _)
  let x := ⨅ i, D.r i
  have hb : BddBelow (Set.range D.r) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact (D.pos i).le⟩
  have hx : 0 ≤ x := le_ciInf fun i => (D.pos i).le
  obtain ⟨G,hG,he,hu,hA⟩ := scaling_limit_representative hp _ ha hf x hx
  let u := fun i => Classical.choice (step i)
  obtain ⟨X,w⟩ := path_exists_through_char B u hp hd h hz
  have hstop := stops_on_prime_through_char (u := u) (X := X) hp hd dim
    (fun d h => (ih k d (by omega)).factorialize) (fun _ => cover_of_range hp ih)
    ho hy h (tendsto_atTop_ciInf D.mono hb)
    (reserve_all hp h (ciInf_le hb) (reserve hp hG he (hu _ (h.unit 0)) hA))
    (fun i => Classical.choice (w i))
  obtain ⟨i,hi,hni⟩ := (hfreq.and_eventually hstop).exists
  exact hni hi

theorem terminates_at_through_char (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (active : ∀ i, ∃ x : (D.S i).stage.X.S, D.projection i x = z ∧
      ¬ IsoAt (D.w i).f.f ((D.w i).f.f x) ∧
      ∃ P : Prime (D.S i).stage.X, (D.S i).stage.B P = 1 ∧ x ∈ P.locus)
    (hd : ThroughChar p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (ha : AmpleCartier (D.S 0).stage.π (D.S 0).stage.C)
    (hf : AmpleFraction (D.S 0).stage.π (D.S 0).stage.B) : False := by
  obtain ⟨i,hi⟩ := (D.avoids_at_through_char hp ih z keeps hd dim hc hδ ha hf).exists
  exact hi (active i)

end BCHM.Graphs.OpenSteps
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U : Variety k} {s : Stage U} {v x : ℝ} {P : Prime s.X}
end BCHM.Graphs.Cuts
namespace BCHM.Graphs.OpenSteps
open Cuts Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}
theorem avoids_at_reserve_through_char (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (hd : ThroughChar p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (v : ℝ) (hv : D.r 0 ≤ v)
    (reserve : ∀ P : Prime (D.S 0).stage.X, (D.S 0).stage.B P = 1 →
      ∀ x : ℝ, 0 ≤ x → x ≤ v → Nonempty (Reserve (D.S 0).stage P x)) :
    ∀ᶠ i in atTop, ¬ D.activeAt z i := by
  by_contra hn
  have ht : ∃ᶠ i in atTop, D.activeAt z i :=
    (not_eventually.mp hn).mono fun _ h => not_not.mp h
  have ho := D.retains_of_active z keeps ht
  obtain ⟨y,hy,R,h,hfreq⟩ := D.track_at_through_char hp hd ho ht
  obtain ⟨δ,hδ,hctl⟩ := hδ
  have hz : (D.S 0).stage.C (R 0) = 0 := by
    have hh := hctl (R 0)
    simp only [Fraction,Finsupp.filter_apply,h.unit 0,ne_eq,not_true_eq_false,
      ite_false,Finsupp.smul_apply,smul_eq_mul] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh hδ) (hc _)
  obtain ⟨A⟩ := reserve (R 0) (h.unit 0) _ le_rfl ((D.pos 0).le.trans hv)
  let A₀ : OpenReplacement (D.S 0).stage (R 0) :=
    ⟨A.B,A.pair,by simpa using A.rel,A.unit,A.unique⟩
  let B (i : ℕ) := Nat.rec (motive := fun i => OpenReplacement (D.S i).stage (R i))
    A₀ (fun i B => (h.replaceStep i B).choose) i
  let u := fun i => Classical.choice (h.replaceStep i (B i)).choose_spec
  obtain ⟨X,w⟩ := path_exists_through_char B u hp hd h hz
  let x := ⨅ i, D.r i
  have hb : BddBelow (Set.range D.r) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact (D.pos i).le⟩
  have hx : 0 ≤ x := le_ciInf fun i => (D.pos i).le
  have h₀ := reserve (R 0) (h.unit 0) _ hx ((ciInf_le hb 0).trans hv)
  have hstop := stops_on_prime_through_char (u := u) (X := X) hp hd dim
    (fun d h => (ih k d (by omega)).factorialize) (fun _ => cover_of_range hp ih)
    ho hy h (tendsto_atTop_ciInf D.mono hb) (reserve_all hp h (ciInf_le hb) h₀)
    (fun i => Classical.choice (w i))
  obtain ⟨i,hi,hni⟩ := (hfreq.and_eventually hstop).exists
  exact hni hi

theorem avoids_at_restart_through_char (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (z : U.S) (keeps : ∀ i, f ⁻¹' {z} ⊆ Set.range (D.S i).j)
    (hd : ThroughChar p (D.S 0).stage.X)
    (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (hc : 0 ≤ (D.S 0).stage.C)
    (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B)
    (v : ℝ) (hv : D.r 0 ≤ v) (hr : Restart (D.S 0).stage v) :
    ∀ᶠ i in atTop, ¬ D.activeAt z i := by
  refine D.avoids_at_reserve_through_char hp ih z keeps hd dim hc hδ v hv ?_
  obtain ⟨δ,hδ,hctl⟩ := hδ
  exact fun _ hP _ hx hle => by_restart hp hc hδ hctl hr hP hx hle

end BCHM.Graphs.OpenSteps
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs.Discard
variable {k : Type u} [Field k] {W U : Variety k} {f : W.S ⟶ U.S}
def FibreTermination_through_char (f : W.S ⟶ U.S) (z : U.S) (p n : ℕ) : Prop :=
  ∀ D : OpenSteps f, ActiveFibre D z → (∀ i, (D.w i).FloorNegative) →
    ThroughChar p (D.S 0).stage.X → topologicalKrullDim (D.S 0).stage.X.S = n →
    0 ≤ (D.S 0).stage.C →
    (∃ δ : ℝ, 0 < δ ∧ δ • (D.S 0).stage.C ≤ Fraction (D.S 0).stage.B) →
    AmpleCartier (D.S 0).stage.π (D.S 0).stage.C →
    AmpleFraction (D.S 0).stage.π (D.S 0).stage.B → False

end BCHM.Graphs.Discard
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
open Directed
variable {k : Type u} [Field k] {W U X Y : Variety k}
open FixedBase
variable [IsAlgClosed k] {p n : ℕ} [CharP k p]
theorem Discard.fibre_termination_through_char (hp : p.Prime) (ih : Through.{u} p (n-1))
    (f : W.S ⟶ U.S) (z : U.S) : Discard.FibreTermination_through_char f z p n := by
  intro D h _ hr dim hc hδ ha hf
  exact D.terminates_at_through_char hp ih z h.1 h.2 hr dim hc hδ ha hf

theorem directed_through_char (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : ThroughChar p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (v : ℝ) (hv : r.u 0 ≤ v) (h : Restart (r.s 0) v) :
    ∀ᶠ i in atTop, (r.w i).Avoids := by
  exact ((fullSteps r).avoids_at_restart_through_char hp ih _ (keeps r) hr dim hc.1 hc.2 v hv h).mono
    (avoids r)

theorem fractional_through_char (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : ThroughChar p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (ha : AmpleCartier (r.s 0).π (r.s 0).C)
    (hf : AmpleFraction (r.s 0).π (r.s 0).B) :
    ∀ᶠ i in atTop, (r.w i).Avoids := by
  exact ((fullSteps r).avoids_at_through_char hp ih _ (keeps r) hr dim hc.1 hc.2 ha hf).mono
    (avoids r)

theorem no_fractional_through_char (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : ThroughChar p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (ha : AmpleCartier (r.s 0).π (r.s 0).C)
    (hf : AmpleFraction (r.s 0).π (r.s 0).B) :
    ¬ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨i,hi⟩ := (fractional_through_char hp ih r hr dim hc ha hf).exists
  exact fun h => not_negative_of_avoids _ hi (h i)

theorem no_restart_through_char (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : ThroughChar p (r.s 0).X)
    (dim : topologicalKrullDim (r.s 0).X.S = n) (hc : r.Controlled)
    (v : ℝ) (hv : r.u 0 ≤ v) (h : Restart (r.s 0) v) :
    ¬ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨i,hi⟩ := (directed_through_char hp ih r hr dim hc v hv h).exists
  exact fun hn => not_negative_of_avoids _ hi (hn i)

end BCHM.Graphs
end
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
open FixedBase Cuts
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S}

/-- With a dlt limit and an ample part away from the floor, the changing
loci eventually avoid the unit primes above the generic point. -/
theorem OpenSteps.avoidsGeneric (D : OpenSteps f) (hp : p.Prime) (ih : Through.{u} p (n-1))
    (hd : ThroughChar p (D.S 0).stage.X) (dim : topologicalKrullDim (D.S 0).stage.X.S = n)
    (t : ℝ) (hc : D.controlled t) :
    ∀ᶠ i in atTop, ¬D.activeAt (genericPoint U.S) i := by
  by_contra hn
  have ht : ∃ᶠ i in atTop, D.activeAt (genericPoint U.S) i :=
    (not_eventually.mp hn).mono fun _ h => not_not.mp h
  obtain ⟨y,hy,P,h,hchanges⟩ := D.track_at_through_char hp hd D.retains_generic ht
  obtain ⟨B,_,_,hs⟩ := h.replace hp hc.ample
  let u := fun i => Classical.choice (hs i)
  obtain ⟨X,w⟩ := path_exists_through_char B u hp hd h (hc.zero (h.unit 0))
  have hstop := stops_on_prime_through_char (u := u) (X := X) hp hd dim
    (fun d h => (ih k d (by omega)).factorialize) (fun _ => cover_of_range hp ih)
    D.retains_generic hy h hc.2.2.1 (hc.reserve hp h)
    (fun i => Classical.choice (w i))
  obtain ⟨i,hi,hni⟩ := (hchanges.and_eventually hstop).exists
  exact hni hi

/-- All the programs used for termination are on normalized strata of
strictly smaller dimension. In particular this excludes a floor-negative
run over the resolution of a pair of dimension p. -/
theorem stopAtCharacteristic (hp : p.Prime) (ih : Through.{u} p (n-1))
    (r : Run W) (hr : ThroughChar p (r.s 0).X) (dim : topologicalKrullDim (r.s 0).X.S = n)
    (hc : r.Controlled) (t : ℝ) (hu : Tendsto r.u atTop (𝓝 t))
    (hd : Dlt (r.s 0).K ((r.s 0).B+t • (r.s 0).C))
    (ha : AmpleFraction (r.s 0).π ((r.s 0).B+t • (r.s 0).C)) :
    ¬ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨i,hi⟩ :=
    ((fullSteps r).avoidsGeneric hp ih hr dim t ⟨hc.1,hc.2,hu,hd,ha⟩).exists
  exact fun hn => not_negative_of_avoids _ (avoids r i hi) (hn i)

end BCHM.Graphs
end
