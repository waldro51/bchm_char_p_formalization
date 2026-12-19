module

public import BCHM.Session4.ExFloorModification
public import BCHM.Bridge
import BCHM.Session4.ExSeparatedCorrection
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session4.ExMarkedModification
import BCHM.Session4.ExRationalLC
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirRestart
import BCHM.Session4.DirShiftBase
import BCHM.Session4.LiftLength
import BCHM.Session1.BaseEquations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A full floor with nonpositive error. If each exceptional component
has either negative discrepancy or positive order on the pulled-back
boundary, a small lowering yields a klt pair whose relative adjoint
is a positive multiple of the original one. Over a klt variety one
can preserve the relative class exactly, even for a non-lc boundary.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4.FullProgram
open ExceptionalSteps Session1 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Variety k} {K B : Divisor X}
    {a : Modification Y X} {p n : ℕ} [CharP k p]

private theorem smallMultiple {M G : Divisor Y} (hg : 0 ≤ G)
    (h : ∀ P ∈ M.support, 0 < G P) :
    ∃ t : ℝ, 0 < t ∧ t • M ≤ G := by
  obtain ⟨r,hr⟩ := exists_nat_gt (∑ P ∈ M.support, |M P / G P|)
  have hpos : (0:ℝ) < r := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans_lt hr
  refine ⟨(r:ℝ)⁻¹,inv_pos.mpr hpos,fun P => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hpos]
  by_cases hP : P ∈ M.support
  · exact (div_le_iff₀ (h P hP)).mp ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun Q => |M Q / G Q|) (fun _ _ => abs_nonneg _) hP).trans hr.le))
  rw [Finsupp.notMem_support_iff.mp hP]
  exact mul_nonneg hpos.le (hg P)

/-- The perturbation is pulled from the original target, so it has
degree zero on every contracted curve. -/
theorem lowerFullFloor (hp : p.Prime) (hk : KltPair K 0) (hb : 0 ≤ B)
    (hB : RCartier B) (R : FullFloor a K B) (he : R.error ≤ 0)
    {M : Divisor Y} (hM : PullsTo a B M) :
    ∃ t : ℝ, 0 < t ∧ KltPair R.L (R.G-t • M) := by
  have hx := hk.1.1
  have hy := R.dlt.1.2.1.1
  have hpush := pullPush a hx hy hB hM
  have hpos : 0 ≤ M := effectivePullback a hx hy _ _ hB hb hM
  obtain ⟨t,ht,hle⟩ := smallMultiple R.dlt.1.1 (M := M) (fun P hP => by
    by_cases h : Exceptional a P
    · rw [R.floor P h]; exact one_pos
    have h₁ : Order.coheight (a.f P.val) = 1 := not_not.mp h
    let Q : Prime X := ⟨_,h₁⟩
    rw [R.boundary Q P rfl,← hpush Q P rfl]
    exact (show 0 ≤ M P from hpos P).lt_of_ne (Finsupp.mem_support_iff.mp hP).symm)
  have hlow : R.G-t • M ≤ R.G := sub_le_self _ (smul_nonneg ht.le hpos)
  have hdlt := Directed.dlt_lower R.dlt (realCartierOfFactorial R.fac _) (sub_nonneg.mpr hle) hlow
  obtain ⟨L,hL,hK,hklt⟩ := hk.2.2 Y hy a
  have heq := (canonicalLift a hx hy K hk.1.2.1).unique ⟨hL,hK⟩
    ⟨R.dlt.1.2.1.2.1,R.canonical⟩
  subst L
  have hD : PullsTo a (K+0) (R.D-M) := by simpa using pullsSub a R.pull hM
  refine ⟨t,ht,Directed.klt_empty_floor hp hdlt (fun P hP => ?_)⟩
  have h₁ : R.G P = 1 := le_antisymm (R.dlt.1.2.bound P) (hP ▸ hlow P)
  rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,h₁] at hP
  have h₀ : M P = 0 := (mul_eq_zero.mp (show t * M P = 0 by linarith only [hP])).resolve_left ht.ne'
  obtain ⟨d,hd,hlt⟩ := hklt P
  have hpull := (hD P).unique hd hx
  have her : R.error P ≤ 0 := he P
  rw [Finsupp.sub_apply,h₀,sub_zero] at hpull
  rw [FullFloor.error,Finsupp.sub_apply,Finsupp.add_apply,h₁] at her
  linarith only [hpull,her,hlt]

/-- A correction pulled from the base and a positive rescaling both
preserve the sign of the graph comparison and of the vertical degrees. -/
private theorem restoreScale {L G M F : Divisor Y}
    (hx : IsNormal X.S) (h : Dlt L G) (hB : RCartier B) (hM : PullsTo a B M)
    (φ : BirationalContraction a.f) (b : Modification φ.Y X) (hb : b.f = φ.ρ)
    {c t : ℝ} (hpos : 0 < c) (hscale : L+F = c • (L+G)-t • M)
    {L' G' : Divisor φ.Y} (hfac : QFactorial φ.Y)
    (hL : IsCanonical L') (ht : TransformsTo φ L L') (hg : TransformsTo φ F G')
    (hc : NonPositive φ (L+F) (L'+G')) (hn : Nef φ.ρ (L'+G')) :
    ∃ H, TransformsTo φ G H ∧ LC L' H ∧ Nef b.f (L'+H) := by
  have hy := h.1.2.1.1
  have hD := h.1.2.1.2.2
  obtain ⟨T,hT,hTr,_⟩ := pullbackExists hx φ.normal b B hB
  obtain ⟨H,htG,_⟩ := transformUnique hy φ G
  have htM := transformsOriginalPullback a φ b hb hx hy hB hM hT
  have htarget : L'+G' = c • (L'+H)-t • T := by
    apply (transformUnique hy φ (L+F)).unique
    · intro E P Q hp hq
      rw [Finsupp.add_apply,Finsupp.add_apply,ht E P Q hp hq,hg E P Q hp hq]
    rw [hscale]
    intro E P Q hp hq
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.add_apply,ht E P Q hp hq,
      htG E P Q hp hq,htM E P Q hp hq]
  have hreal : RCartier (L'+H) := realCartierOfFactorial hfac _
  refine ⟨H,htG,⟨Directed.transform_nonneg φ htG h.1.1,?_⟩,
    (nefCurveCriterion _ b.projective φ.normal _ hreal).mpr ?_⟩
  · obtain ⟨D,hD',_,_⟩ := pullbackExists hy φ.normalW φ.a (L+G) hD
    obtain ⟨J,hJ,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b (L'+H) hreal
    obtain ⟨U,hU,_,_⟩ := pullbackExists hy φ.normalW φ.a M (pullRCartier a hx hy hB hM)
    obtain ⟨V,hV,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b T hTr
    let c₀ := composeModification φ.a a
    let d := composeModification φ.b b
    have hcd : c₀.f = d.f := by change φ.a.f ≫ a.f = φ.b.f ≫ b.f; rw [hb,φ.overBase]
    have hU' := pullbackComposite a φ.a c₀ rfl hx hy φ.normalW _ _ _ hB hM hU
    have hV' := pullbackComposite b φ.b d rfl hx φ.normal φ.normalW _ _ _ hB hT hV
    rw [← modificationEqOfMap c₀ d hcd] at hV'
    have e := samePullback c₀ hx φ.normalW hB hU' hV'
    have h₁ : PullsTo φ.a (L+F) (c • D-t • U) := by
      rw [hscale]
      exact pullsSub φ.a (pullsSmul φ.a hD' c) (pullsSmul φ.a hU t)
    have h₂ : PullsTo φ.b (L'+G') (c • J-t • U) := by
      rw [htarget,e]
      exact pullsSub φ.b (pullsSmul φ.b hJ c) (pullsSmul φ.b hV t)
    apply Directed.compare_lc φ h.1.2 hL ht hreal hD' hJ
    intro E
    obtain ⟨r,s,hr,hs,hle,_⟩ := hc.2 E
    rw [← (h₁ E).unique hr hy,← (h₂ E).unique hs φ.normal,
      Finsupp.sub_apply,Finsupp.sub_apply,sub_le_sub_iff_right,
      Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul] at hle
    exact le_of_mul_le_mul_left hle hpos
  · intro C hv
    have hd := (nefCurveCriterion _ φ.projective φ.normal _ hn.1).mp hn C (hb ▸ hv)
    rw [htarget, degreeSub φ.normal C (realSmul hreal c) (realSmul hTr t),
      degree_smul φ.normal C hreal c,degree_smul φ.normal C hTr t,
      degreePullConstant b hx φ.normal C hv hB hT,mul_zero,sub_zero] at hd
    exact nonneg_of_mul_nonneg_right hd hpos

private theorem floorAfterCrepant (h : SubPair K B) (b : Modification Y X)
    (L G : Divisor Y) (hl : LC L G)
    (hK : PushesTo b L K) (hB : PushesTo b G B)
    (hfl : ∀ E, Exceptional b E → G E = 1) (hn : Nef b.f (L+G))
    (c : Modification Z Y) (J T : Divisor Z) (hf : QFactorial Z)
    (hd : Dlt J T) (hj : PushesTo c J L) (hg : PullsTo c (L+G) (J+T))
    (ht : ∀ E, Exceptional c E → T E = 1) :
    ∃ R : FullFloor (composeModification c b) K B,
      Nef (composeModification c b).f (R.L+R.G) := by
  have hy := hl.2.1.1
  have hz := hd.1.2.1.1
  let a := composeModification c b
  have ht' : PushesTo c T G := by
    intro P Q he
    have e := pullPush c hy hz hn.1 hg P Q he
    rw [Finsupp.add_apply,Finsupp.add_apply,hj P Q he] at e
    exact add_left_cancel e
  have hfloor (E : Prime Z) (hex : Exceptional a E) : T E = 1 := by
    by_cases hm : Exceptional c E
    · exact ht E hm
    let P : Prime Y := ⟨_,not_not.mp hm⟩
    exact (ht' P E rfl).trans (hfl P hex)
  obtain ⟨D,hD,_,_⟩ := pullbackExists h.1 hz a (K+B) h.2.2
  let R : FullFloor a K B := ⟨J,T,hd,hf,pushesComposite c b h.1 hj hK,
    pushesComposite c b h.1 ht' hB,hfloor,D,hD⟩
  refine ⟨R,(nefCurveCriterion a.f a.projective hz (J+T) hd.1.2.1.2.2).mpr ?_⟩
  exact degreePullOfVertical c hy hz hn.1 hg (fun x => 0 ≤ x) le_rfl
    ((nefCurveCriterion b.f b.projective hy _ hn.1).mp hn)

private theorem pushRestored (R : FullFloor a K B) (φ : BirationalContraction a.f)
    (b : Modification φ.Y X) (hb : b.f = φ.ρ)
    {L G : Divisor φ.Y} (hL : TransformsTo φ R.L L) (hG : TransformsTo φ R.G G) :
    PushesTo b L K ∧ PushesTo b G B ∧ (∀ E, Exceptional b E → G E = 1) := by
  have hlift (Q : Prime φ.Y) : ∃ P : Prime Y, a.f P.val = b.f Q.val ∧
      L Q = R.L P ∧ G Q = R.G P := by
    obtain ⟨E,he⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime Y := ⟨_,φ.noExtraction E (by rw [he,Q.property])⟩
    refine ⟨P,?_,hL E P Q rfl he,hG E P Q rfl he⟩
    rw [← he,hb]
    exact congrArg (fun f : φ.W.S ⟶ X.S => f E.val) φ.overBase
  refine ⟨fun P Q he => ?_,fun P Q he => ?_,fun Q he => ?_⟩
  · obtain ⟨E,h,hK,_⟩ := hlift Q
    exact hK.trans (R.canonical P E (h.trans he))
  · obtain ⟨E,h,_,hB⟩ := hlift Q
    exact hB.trans (R.boundary P E (h.trans he))
  · obtain ⟨E,h,_,hB⟩ := hlift Q
    exact hB.trans (R.floor E (by unfold Exceptional; rwa [h]))

private theorem nefOfCorrected (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hrat : RationalDiv B) (R : FullFloor a K B)
    {A : Divisor X} {M F N : Divisor Y} {c t : ℝ}
    (hA : RCartier A) (hM : PullsTo a A M) (hpos : 0 < c)
    (hscale : R.L+F = c • (R.L+R.G)-t • M)
    (hN : 0 ≤ N) (hsep : Disjoint (a.f '' support R.error) (a.f '' support N))
    (hpair : KltPair R.L (F-N)) :
    ∃ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), Nef b.f (Q.L+Q.G) := by
  have hy := R.dlt.1.2.1.1
  have hbF := bigOverBirational _ a.projective hy a rfl (F-N) (realCartierOfFactorial R.fac _)
  have hEff : EffectiveClass a.f (R.L+(F-N)) := by
    obtain ⟨T,ht,hT⟩ := dominate_vertical hy a.f (R.L+(F-N))
      (fun P _ => prime_non_dominant hy a P)
    refine ⟨_,hT,realAdd hpair.1.2.2 (realCartier ht.1),?_⟩
    rw [NumEq,sub_add_eq_sub_sub,sub_self,zero_sub]
    refine ⟨by simpa using realSmul (realCartier ht.1) (-1),fun C hc => ?_⟩
    rw [degreeNeg hy C (realCartier ht.1),ht.degree_eq_zero hy C hc,neg_zero]
  obtain ⟨φ,hfac,L,G,hL,htL,htG,_,_,hne,hn⟩ :=
    make a.f a.projective ((dimensionOfModification a).trans hd) R.fac R.L (F-N) hpair hbF hEff
  let b := factorModification (composeModification φ.a a) φ.b φ.ρ φ.projective φ.overBase.symm
  obtain ⟨N',htN,_⟩ := transformUnique hy φ N
  let F' := G+N'
  have htF : TransformsTo φ F F' := by
    intro E P Q hP hQ
    change (G+N') Q = _
    rw [Finsupp.add_apply,htG E P Q hP hQ,htN E P Q hP hQ,Finsupp.sub_apply,sub_add_cancel]
  have htD : TransformsTo φ (R.L+F) (L+F') := by
    intro E P Q hP hQ
    simp only [Finsupp.add_apply,htL E P Q hP hQ,htF E P Q hP hQ]
  have heq : L+F'-N' = L+G := by dsimp only [F']; abel
  have hsep' : Disjoint (a.f '' support (R.L+F-(c • R.D-t • M))) (a.f '' support N) := by
    have he : R.L+F-(c • R.D-t • M) = c • R.error := by
      rw [hscale,FullFloor.error,smul_sub]
      abel
    rw [he]
    refine hsep.mono_left (Set.image_mono ?_)
    intro x hx
    obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr ?_,hx⟩
    intro hz
    exact Finsupp.mem_support_iff.mp hQ (by rw [Finsupp.smul_apply,hz,smul_zero])
  obtain ⟨hD,hnef⟩ := restoreOffSupport h.1 hy R.fac
    (realSub (realSmul h.2.2 c) (realSmul hA t))
    (pullsSub a (pullsSmul a R.pull c) (pullsSmul a hM t)) hN hsep' φ b rfl hfac htD htN
    (by rw [heq,add_sub_assoc]; exact hne.1) (by rwa [heq])
  obtain ⟨H,htH,hLc,hNef⟩ :=
    restoreScale h.1 R.dlt hA hM φ b rfl hpos hscale hfac hL htL htF hD hnef
  obtain ⟨hK',hB',hfloor⟩ := pushRestored R φ b rfl htL htH
  have hRat := rationalUpstairs hB' hrat hfloor
  have hbnd : IsBoundary H := ⟨hLc.1,hLc.2.bound⟩
  have hy' : InRange p φ.Y := ⟨hr.1,(dimensionOfModification b).trans_lt hr.2⟩
  obtain ⟨W,c,J,T,_,hf,hdlt,hj,_,hc,hpull,_,_,hz⟩ :=
    dltModificationOfThrough hp hy' ((dimensionOfModification b).trans hd) ih flip hLc.2.1 hbnd hRat (.inr hLc)
  rw [hz hLc,add_zero] at hpull
  obtain ⟨Q,hQ⟩ := floorAfterCrepant h b L H hLc hK' hB' hfloor hNef c J T hf hdlt hj hpull hc
  exact ⟨W,composeModification c b,Q,hQ⟩

private theorem nefOfScaledKlt (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hrat : RationalDiv B) (R : FullFloor a K B)
    {A : Divisor X} {M F : Divisor Y} {c t : ℝ}
    (hA : RCartier A) (hM : PullsTo a A M) (hpos : 0 < c)
    (hscale : R.L+F = c • (R.L+R.G)-t • M) (hpair : KltPair R.L F) :
    ∃ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), Nef b.f (Q.L+Q.G) := by
  exact nefOfCorrected hp hr hd ih flip make h hrat R hA hM hpos hscale
    (N := 0) le_rfl (by simp [support]) (by simpa using hpair)

/-- Exceptional primes of zero discrepancy outside the pulled-back
boundary may be lowered separately when their images miss the image
of the error divisor. -/
theorem nefOfSeparatedCentres (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (R : FullFloor a K B) (he : R.error ≤ 0) (hB : RCartier B)
    {M : Divisor Y} (hM : PullsTo a B M)
    (hs : ∀ P, Exceptional a P → R.error P = 0 → M P = 0 →
      Disjoint (a.f '' support R.error) (a.f '' P.locus)) :
    ∃ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), Nef b.f (Q.L+Q.G) := by
  have hy := R.dlt.1.2.1.1
  have hpush := pullPush a h.1 hy hB hM
  have hpM := effectivePullback a h.1 hy _ _ hB hb.1 hM
  let zeroCentre (P : Prime Y) := Exceptional a P ∧ R.error P = 0 ∧ M P = 0
  let Z := R.G.filter zeroCentre
  have hZ : 0 ≤ Z := by
    intro P
    simp only [Z,Finsupp.filter_apply,Finsupp.zero_apply]
    split
    · exact R.dlt.1.1 P
    exact le_rfl
  have hsep : Disjoint (a.f '' support R.error) (a.f '' support Z) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨x,hx',rfl⟩
    obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hx'
    have hp : zeroCentre P := by
      by_contra hh
      exact Finsupp.mem_support_iff.mp hP (by simp [Z,hh])
    exact Set.disjoint_left.mp (hs P hp.1 hp.2.1 hp.2.2) hx ⟨x,hx',rfl⟩
  let J := M-R.error+Z
  have hJ : 0 ≤ J := add_nonneg (sub_nonneg.mpr (he.trans hpM)) hZ
  have hJE (P : Prime Y) (hP : ¬ Exceptional a P) : J P = R.G P := by
    let Q : Prime X := ⟨_,not_not.mp hP⟩
    have hz := Finsupp.notMem_support_iff.mp (mt ((fullCoefficients h R).1 P) hP)
    have h₀ : Z P = 0 := by simp only [Z,Finsupp.filter_apply,ite_eq_right (show ¬ zeroCentre P from fun h => hP h.1)]
    rw [show J = M-R.error+Z from rfl,Finsupp.add_apply,h₀,add_zero,Finsupp.sub_apply,hz,
      sub_zero,hpush Q P rfl,R.boundary Q P rfl]
  have hpos (P : Prime Y) (hP : R.G P = 1) : 0 < J P := by
    by_cases ha : Exceptional a P
    · have hm : 0 ≤ M P := hpM P
      have hd : R.error P ≤ 0 := he P
      have hz : 0 ≤ Z P := hZ P
      rw [show J = M-R.error+Z from rfl,Finsupp.add_apply,Finsupp.sub_apply]
      by_contra! hn
      have hp : zeroCentre P := ⟨ha,by linarith only [hm,hd,hz,hn],by linarith only [hm,hd,hz,hn]⟩
      have he : Z P = 1 := by simp only [Z,Finsupp.filter_apply,ite_eq_left hp,hP]
      linarith only [hm,hd,he,hn]
    rw [hJE P ha,hP]; exact one_pos
  obtain ⟨t,ht,hle⟩ := smallMultiple R.dlt.1.1 (M := J) (fun P hP => by
    by_cases h : Exceptional a P
    · rw [R.floor P h]; exact one_pos
    rw [← hJE P h]
    exact (show 0 ≤ J P from hJ P).lt_of_ne (Finsupp.mem_support_iff.mp hP).symm)
  have hlow : R.G-t • J ≤ R.G := sub_le_self _ (smul_nonneg ht.le hJ)
  have hdlt := Directed.dlt_lower R.dlt (realCartierOfFactorial R.fac _) (sub_nonneg.mpr hle) hlow
  have hpair : KltPair R.L (R.G-t • J) := by
    apply Directed.klt_empty_floor hp hdlt
    intro P hP
    have h₁ : R.G P = 1 := le_antisymm (R.dlt.1.2.bound P) (hP ▸ hlow P)
    have hpJ := mul_pos ht (hpos P h₁)
    rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,h₁] at hP
    linarith only [hpJ,hP]
  have hT : PullsTo a (K+B+B) (R.D+M) := by
    simpa only [one_smul] using pullbackLinear a _ _ _ _ R.pull hM 1
  refine nefOfCorrected hp hr hd ih flip make h hrat R (realAdd h.2.2 hB) hT
    (c := 1+t) (t := t) (F := R.G-t • (M-R.error)) (N := t • Z) (by positivity) ?_
    (smul_nonneg ht.le hZ) ?_ ?_
  · dsimp only [FullFloor.error]
    module
  · refine hsep.mono_right (Set.image_mono ?_)
    intro x hx
    obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr ?_,hx⟩
    intro hz
    exact Finsupp.mem_support_iff.mp hQ (by rw [Finsupp.smul_apply,hz,smul_zero])
  · rw [sub_sub,← smul_add]
    exact hpair

/-- On a nonpositive-error floor the pullback of the original boundary
minus the error is effective. Lowering by this divisor changes the
relative adjoint only by a positive factor. This also applies to
non-klt targets when each exceptional prime occurs in one of the
two terms. -/
theorem nefOfExceptionalSupport (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (R : FullFloor a K B) (he : R.error ≤ 0) (hB : RCartier B)
    {M : Divisor Y} (hM : PullsTo a B M)
    (hs : ∀ P, Exceptional a P → R.error P = 0 → M P ≠ 0) :
    ∃ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), Nef b.f (Q.L+Q.G) := by
  exact nefOfSeparatedCentres hp hr hd ih flip make h hb hrat R he hB hM
    (fun P hP h₀ hm => (hs P hP h₀ hm).elim)

/-- Over a klt base one can finish the full-floor program, including
when the error has negative coefficients. First find a log terminal
model for the lowered boundary, then restore the pullback and take a
crepant dlt modification. -/
theorem nefOfKltBase (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (hk : KltPair K 0) (R : FullFloor a K B) (he : R.error ≤ 0) :
    ∃ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), Nef b.f (Q.L+Q.G) := by
  have hy := R.dlt.1.2.1.1
  have hK : RCartier K := by simpa using hk.1.2.2
  have hB : RCartier B := by simpa using realSub h.2.2 hK
  obtain ⟨M,hM,_,_⟩ := pullbackExists h.1 hy a B hB
  obtain ⟨t,ht,hpair⟩ := lowerFullFloor hp hk hb.1 hB R he hM
  refine nefOfScaledKlt hp hr hd ih flip make h hrat R hB hM (c := 1) (t := t)
    one_pos ?_ hpair
  rw [one_smul,add_sub_assoc]

/-- Full-floor termination in the lc case and over a klt target, with
only lower-dimensional induction and current-dimensional inputs. -/
theorem nefOfLcOrKltBase (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (hf : QFactorial X ∨ LC K B) (hk : LC K B ∨ KltPair K 0) :
    ∃ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), Nef b.f (Q.L+Q.G) := by
  obtain ⟨Y,a,L,G,F,hfac,hdlt,hK,hB,hfloor,hD,hF,_,_⟩ :=
    dltModificationOfThrough hp hr hd ih flip h hb hrat hf
  let R : FullFloor a K B := ⟨L,G,hdlt,hfac,hK,hB,hfloor,L+G+F,hD⟩
  have he : R.error ≤ 0 := by
    change L+G-(L+G+F) ≤ 0
    rw [sub_add_eq_sub_sub,sub_self,zero_sub]
    exact neg_nonpos.mpr hF
  rcases hk with hlc | hk
  · refine ⟨Y,a,R,?_⟩
    by_contra hn
    obtain ⟨P,hP⟩ := positiveFullErrorOfLCNonNef h hlc R hn
    exact hP.not_ge (he P)
  exact nefOfKltBase hp hr hd ih flip make h hb hrat hk R he

/-- If the full-floor conclusion fails, then on every model with
nonpositive error a discrepancy-zero exceptional centre of the
underlying variety meets the image of a negative-discrepancy prime.
The zero prime has order zero on the original boundary. -/
theorem intersectingCentresOfNonNef (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (flip : PrimeFloorAt k p n) (make : EffectiveModelsIn k n)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B)
    (hf : QFactorial X ∨ LC K B)
    (hn : ∀ (T : Variety k) (b : Modification T X) (Q : FullFloor b K B), ¬ Nef b.f (Q.L+Q.G))
    (R : FullFloor a K B) (he : R.error ≤ 0) :
    ∃ P Q : Prime Y, Exceptional a P ∧ Exceptional a Q ∧ R.error P = 0 ∧
      PullbackCoeff a B P 0 ∧ LogDiscrepancy a K 0 P 0 ∧ R.error Q < 0 ∧
      ¬ Disjoint (a.f '' P.locus) (a.f '' Q.locus) := by
  have hfac : QFactorial X := hf.resolve_right fun hlc => by
    obtain ⟨T,hT⟩ := positiveFullErrorOfLCNonNef h hlc R (hn Y a R)
    exact hT.not_ge (he T)
  have hB := realCartierOfFactorial hfac B
  obtain ⟨M,hM,_,_⟩ := pullbackExists h.1 R.dlt.1.2.1.1 a B hB
  by_contra hnone
  have hsep (P : Prime Y) (hP : Exceptional a P) (hz : R.error P = 0) (hm : M P = 0) :
      Disjoint (a.f '' support R.error) (a.f '' P.locus) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ hy
    obtain ⟨Q,hQ,hx⟩ := Set.mem_iUnion₂.mp hx
    have hQ' : R.error Q < 0 := lt_of_le_of_ne (he Q) (Finsupp.mem_support_iff.mp hQ)
    refine hnone ⟨P,Q,hP,(fullCoefficients h R).1 Q hQ,hz,hm ▸ hM P,?_,hQ',
      fun hs => Set.disjoint_left.mp hs hy ⟨x,hx,rfl⟩⟩
    have hD : PullsTo a (K+0) (R.D-M) := by simpa using pullsSub a R.pull hM
    refine ⟨R.L,R.dlt.1.2.1.2.1,R.canonical,?_⟩
    have e : 1+R.L P-0 = (R.D-M) P := by
      rw [FullFloor.error,Finsupp.sub_apply,Finsupp.add_apply,R.floor P hP] at hz
      rw [Finsupp.sub_apply,hm]
      linarith only [hz]
    rw [e]
    exact hD P
  obtain ⟨T,b,Q,hQ⟩ := nefOfSeparatedCentres hp hr hd ih flip make h hb hrat R he hB hM hsep
  exact hn T b Q hQ

end BCHM.Session4.FullProgram
end
