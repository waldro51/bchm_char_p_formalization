module

public import BCHM.Session4.DirJetAssembly
import BCHM.Session4.StageRestrict
import BCHM.Session1.EffectiveDegree
import BCHM.Session1.SystemsOrders
import BCHM.Session5.DesDominant
import BCHM.Session5.Ample
import BCHM.Session5.DesNef
import BCHM.Session4.DirJet
import BCHM.Session4.StageNefPull
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.ResolutionGraph
import BCHM.Session2.ResolutionComposite
import BCHM.Session3.GStepsSupport
import BCHM.Session5.Box
import BCHM.Session5.MovBases
import BCHM.Cone
import Mathlib.Tactic.Module

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5 Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k} {π : X.S ⟶ U.S}
    {L : Divisor X}

private theorem jetWeightDegree (R : Quotient π L) (q : Modification Z X)
    {E : Divisor Z} (J : JetAssembly R q E) (hx : IsNormal X.S) (hL : RCartier L)
    {M : Divisor J.W} (hM : PullsTo (composeModification J.t q) L M)
    {P' : Divisor J.T} {P₀ : Divisor J.W} (hP' : PullsTo J.a R.P P')
    (hP₀ : Restricts J.f P' P₀) (C : Curve J.W) :
    degree C M = degree C P₀ := by
  let u := C.f ≫ J.d.f
  have hu : u ≫ R.W.toSpec = C.T.toSpec := by
    dsimp [u]
    rw [Category.assoc,J.d.projective.2,C.overK]
  have hu' : (u ≫ R.b) ≫ R.Y.toSpec = C.T.toSpec := by
    rw [Category.assoc,R.contraction.1.2,hu]
  have hy := R.contraction.2.1
  obtain ⟨D,hD,m,F,hm,hF,s,hlin⟩ := R.desc
  have hDr := pullRCartier R.a hx R.normal hL hD
  obtain ⟨N,hN,_,_⟩ := pullbackExists R.normal J.normalW J.d D hDr
  have hN' := pullbackComposite R.a J.d (composeModification J.d R.a) rfl
    hx R.normal J.normalW _ _ _ hL hD hN
  rw [← modificationEqOfMap (composeModification J.t q) (composeModification J.d R.a) J.graph] at hN'
  have hMN := samePullback (composeModification J.t q) hx J.normalW hL hM hN'
  have hdeg := mapDegPrincipal J.normalW R.normal C hu hlin
  rw [← Nat.cast_smul_eq_nsmul ℝ,sub_eq_add_neg,← neg_one_smul ℝ F,
    NV.mapDegLinear J.normalW R.normal C hu (realSmul hDr _) (realCartier hF.2.1),
    mapDegSmul J.normalW R.normal C hu hDr,neg_one_mul] at hdeg
  have hFP := NV.mapDegRestriction J.normalW R.normal hy C hu R.contraction.1.2
    (show Restricts R.b (m • R.P) F from ⟨1,fun _ => 1,fun _ => _,fun _ => _,
      fun _ => hF,by simp,by simp⟩)
  rw [← Nat.cast_smul_eq_nsmul ℝ,mapDegSmul J.normalW hy C hu' R.nef.1] at hFP
  have hND := NV.mapDegPull J.normalW J.normalW R.normal C C.overK hDr hN
  have hPB := NV.mapDegRestriction J.normalW J.normalW J.normalT C C.overK J.projective.2 hP₀
  have hBP := NV.mapDegPull J.normalW J.normalT hy C
    (by rw [Category.assoc,J.projective.2,C.overK]) R.nef.1 hP'
  rw [Category.assoc,J.factor,← Category.assoc] at hBP
  change degree C P₀ = _ at hPB
  change degree C N = NV.mapDeg C u D at hND
  rw [← hMN] at hND
  rw [← hND,hFP,← hBP,← hPB,← sub_eq_add_neg,← mul_sub] at hdeg
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdeg).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))

private theorem jetPolarizationDegree (R : Quotient π L) (q : Modification Z X)
    {E : Divisor Z} (J : JetAssembly R q E) {H H' : Divisor R.Y} {B : Divisor R.W}
    {B₀ H₀ : Divisor J.W} {H_T : Divisor J.T}
    (hH : Cartier H) (m : ℕ) (hlin : LinEq H' (m • H))
    (hB : RestrictsCartier R.b H' B) (hB₀ : PullsTo J.d B B₀)
    (hH_T : PullsTo J.a H H_T) (hH₀ : Restricts J.f H_T H₀) (C : Curve J.W) :
    degree C B₀ = (m : ℝ) * degree C H₀ := by
  let u := C.f ≫ J.d.f
  have hu : u ≫ R.W.toSpec = C.T.toSpec := by
    dsimp [u]
    rw [Category.assoc,J.d.projective.2,C.overK]
  have hu' : (u ≫ R.b) ≫ R.Y.toSpec = C.T.toSpec := by
    rw [Category.assoc,R.contraction.1.2,hu]
  have hy := R.contraction.2.1
  have hB0 := NV.mapDegPull J.normalW J.normalW R.normal C C.overK (realCartier hB.2.1) hB₀
  have hBH := NV.mapDegRestriction J.normalW R.normal hy C hu R.contraction.1.2
    (show Restricts R.b H' B from ⟨1,fun _ => 1,fun _ => _,fun _ => _,fun _ => hB,by simp,by simp⟩)
  have hH0 := NV.mapDegRestriction J.normalW J.normalW J.normalT C C.overK J.projective.2 hH₀
  have hHT := NV.mapDegPull J.normalW J.normalT hy C
    (by rw [Category.assoc,J.projective.2,C.overK]) (realCartier hH) hH_T
  rw [Category.assoc,J.factor,← Category.assoc] at hHT
  obtain ⟨s,hs⟩ := hlin
  have hdeg := mapDegPrincipal J.normalW hy C hu' hs
  rw [← Nat.cast_smul_eq_nsmul ℝ,sub_eq_add_neg,← neg_one_smul ℝ ((m : ℝ) • H),
    NV.mapDegLinear J.normalW hy C hu' (realCartier hB.1) (realSmul (realCartier hH) _),
    mapDegSmul J.normalW hy C hu' (realCartier hH),neg_one_mul] at hdeg
  change degree C B₀ = NV.mapDeg C u B at hB0
  change degree C H₀ = _ at hH0
  rw [hB0,hBH,hH0,hHT]
  linarith

private theorem jetDegree {Y : Variety k} (hy : IsNormal Y.S) (C : Curve Y)
    {P H E : Divisor Y} (hP : RCartier P) (hH : RCartier H) (hE : RCartier E)
    (n : ℕ) (a b : ℝ) :
    degree C (n • P+a • H-b • E) =
      (n : ℝ)*degree C P+a*degree C H-b*degree C E := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  have hnp := realSmul hP (n : ℝ)
  rw [degreeSub hy C (realAdd hnp (realSmul hH a)) (realSmul hE b),
    linearDegree hy C _ _ _ hnp hH,degree_smul hy C hP,degree_smul hy C hE]

private theorem jetNefDown {Y : Variety k} {q : Y.S ⟶ U.S}
    (f : Modification X Y) (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hπ : ProjectiveOver π) (hq : ProjectiveOver q) (he : f.f ≫ q = π)
    {D : Divisor X} {H : Divisor Y} (hn : Nef π D) (hH : RCartier H)
    (ht : PullsTo f H D) : Nef q H := by
  apply (nefCurveCriterion q hq hy _ hH).mpr
  intro C hv
  have hc : C.cls ∈ ConeOn q (Set.range f.f) := by
    rw [Set.range_eq_univ.mpr (Resolution.surjective f)]
    exact curve_mem hv
  obtain ⟨α,hα,hpush⟩ := pushClosedCone hy hx q hq f.f f.projective C.cls hc
  have hα' : α ∈ Cone π := by rwa [← he]
  have hdeg := cone_nonneg hn.1 ((nefCurveCriterion _ hπ hx _ hn.1).mp hn) hα'
  rw [hpush H D (restrictsOfPull f hy hx hH ht)] at hdeg
  simpa only [Curve.cls,ite_eq_left hH] using hdeg

private theorem jetOffSupport {Y : Variety k} (hy : IsNormal Y.S) (C : Curve Y)
    {D : Divisor Y} (hD : Cartier D) (h0 : 0 ≤ D)
    (h : Disjoint (Set.range C.f) (support D)) : degree C D = 0 := by
  have hη : C.f (genericPoint C.T.S) ∉ support D :=
    fun hc => Set.disjoint_left.mp h (Set.mem_range_self _) hc
  obtain ⟨G,hG,_,hs⟩ := restrictEffectiveCartier C.normal hy hD h0 hη
  have hG0 : G = 0 := by
    ext P
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    have hP : P.val ∈ support G :=
      Set.mem_iUnion₂.mpr ⟨P,hmem,subset_closure (Set.mem_singleton _)⟩
    rw [hs] at hP
    exact Set.disjoint_left.mp h (Set.mem_range_self _) hP
  have hr : Restricts C.f D G :=
    ⟨1,fun _ => 1,fun _ => D,fun _ => G,fun _ => hG,by simp,by simp⟩
  rw [degree_value hy C hr,hG0,map_zero]

/-- On a curve that meets the fibre, the graph correction contributes
nonnegative degree. On every other curve the fibre has degree zero. -/
private theorem jetDegrees (R : Quotient π L) (q : Modification Z X)
    {E : Divisor Z} (J : JetAssembly R q E) {D : Divisor R.W} {D₀ : Divisor J.W}
    (hd : RCartier D₀) (hd₀ : 0 ≤ D₀) (hp : PullsTo J.d D D₀)
    (ha : Disjoint (support D) (R.a.f ⁻¹' (R.V : Set X.S)))
    (C : Curve J.W) : degree C J.divisorW = 0 ∨ 0 ≤ degree C D₀ := by
  obtain ⟨he,hs⟩ := idealSupport J.normalW J.idealW
  by_cases hn : Disjoint (Set.range C.f) (support J.divisorW)
  · exact Or.inl (jetOffSupport J.normalW C (cartierOfIdealDivisor J.idealW) he hn)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := Set.not_disjoint_iff.mp hn
  rw [hs,← Scheme.IdealSheafData.comap_comp,J.graph,Scheme.IdealSheafData.support_comap] at hx
  right
  apply effective_degree J.normalW C hd hd₀
  intro hη
  have hmem := ((genericPoint_specializes x).map C.f.continuous).mem_closed
    (Graphs.support_closed D₀) hη
  exact Set.disjoint_left.mp ha (Graphs.pull_support_subset R.normal hp hmem) (R.support hx)

private theorem jetBasePull (R : Quotient π L) (q : Modification Z X)
    {E : Divisor Z} (J : JetAssembly R q E) {H : Divisor R.Y} (hb : BaseJets R H)
    {ρ : J.W.S ⟶ U.S} (hρ : ProjectiveOver ρ) (htπ : ProjectiveOver (J.a.f ≫ R.v))
    (hcomp : J.f ≫ J.a.f ≫ R.v = ρ)
    {P' H' : Divisor J.T} {P₀ H₀ : Divisor J.W} (hP' : PullsTo J.a R.P P')
    (hH' : PullsTo J.a H H') (hP₀ : Restricts J.f P' P₀) (hH₀ : Restricts J.f H' H₀)
    {c δ : ℚ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Nef ρ (n • P₀ + (δ : ℝ) • H₀ - (c : ℝ) • J.divisorW) := by
  have hI : IdealDivisor (((PointIdeal R).comap J.a.f).comap J.f) J.divisorW := by
    rw [← Scheme.IdealSheafData.comap_comp,J.factor,Scheme.IdealSheafData.comap_comp,
      PointIdeal,← R.fibre,← Scheme.IdealSheafData.comap_comp,← J.graph,
      Scheme.IdealSheafData.comap_comp]
    exact J.idealW
  have hr : Restricts J.f J.divisorT J.divisorW :=
    ⟨1, fun _ => 1, fun _ => J.divisorT, fun _ => J.divisorW,
      fun _ => restrictIdealDivisor J.f J.surjective J.normalT J.idealT hI, by simp, by simp⟩
  obtain ⟨n₀,hn₀⟩ := hb c δ hc hδ J.T J.a J.blowup J.divisorT P' H' J.idealT hP' hH'
  refine ⟨n₀,fun n hn => ?_⟩
  have hsum := Session1.restrictLinear (restrictsSmul hP₀ (n : ℝ)) hH₀ (δ : ℝ)
  have ht : Restricts J.f (n • P' + (δ : ℝ) • H' - (c : ℝ) • J.divisorT)
      (n • P₀ + (δ : ℝ) • H₀ - (c : ℝ) • J.divisorW) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ,neg_smul,sub_eq_add_neg] using
      Session1.restrictLinear hsum hr (-(c : ℝ))
  exact hcomp ▸ nefOfActualRestriction J.projective.2 J.normalT J.normalW htπ
    (hcomp.symm ▸ hρ) (hn₀ n hn) ht

/-- Transfer the base blowup bound to the normal source model. The small
ample reserve is supplied by the exceptional line on the source blowup. -/
theorem sourceJetNefReserve (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hfac : QFactorial X)
    (R : Quotient π L) (hL : Nef π L) (H : Divisor R.Y) (hH : AmpleCartier R.v H)
    (hb : BaseJets R H) (q : Modification Z X) (hz : IsNormal Z.S)
    {E : Divisor Z} (he : IdealDivisor (R.I.comap q.f) E)
    {A : Divisor X} {A' M' : Divisor Z} (hA : AmpleCartier π A)
    (hQA : PullsTo q A A') (hQM : PullsTo q L M') {c ε : ℚ} (hεc : ε < c)
    (hReserve : Ample (q.f ≫ π) ((1/2 : ℝ) • A'-(ε : ℝ) • E)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Ample (q.f ≫ π) (A'+n • M'-(c : ℝ) • E) := by
  obtain ⟨J⟩ := jetAssembly R hx q he
  have hy := R.contraction.2.1
  let u := composeModification J.t q
  let w := composeModification J.d R.a
  have huw : u = w := modificationEqOfMap u w J.graph
  let ρ := u.f ≫ π
  have hρ : ProjectiveOver ρ := ⟨IsProjectiveMorphism.comp u.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,u.projective.2]⟩
  have hqπ : ProjectiveOver (q.f ≫ π) := ⟨IsProjectiveMorphism.comp q.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,q.projective.2]⟩
  have htπ : ProjectiveOver (J.a.f ≫ R.v) :=
    ⟨IsProjectiveMorphism.comp J.a.projective.1 R.projective.1,
      by rw [Category.assoc,R.projective.2,J.a.projective.2]⟩
  have hρcomp : J.f ≫ J.a.f ≫ R.v = ρ := by
    change J.f ≫ J.a.f ≫ R.v = (J.t.f ≫ q.f) ≫ π
    rw [← Category.assoc,J.factor,Category.assoc,← R.comm,← Category.assoc,← J.graph]
  have hRCA' := pullRCartier q hx hz (realCartier hA.1) hQA
  have hRCM' := pullRCartier q hx hz hL.1 hQM
  obtain ⟨A₀,hA₀,hA₀r,_⟩ := pullbackExists hz J.normalW J.t A' hRCA'
  obtain ⟨M₀,hM₀,hM₀r,_⟩ := pullbackExists hz J.normalW J.t M' hRCM'
  have hAu : PullsTo u A A₀ :=
    pullbackComposite q J.t u rfl hx hz J.normalW _ _ _ (realCartier hA.1) hQA hA₀
  have hMu : PullsTo u L M₀ :=
    pullbackComposite q J.t u rfl hx hz J.normalW _ _ _ hL.1 hQM hM₀
  obtain ⟨m,H',D,G,B,hm,hHL,hHC,hDq,hG,hB,hΔ,hAway⟩ := graphAmpleComparison R hx hfac H hH
  have hGr := pullRCartier R.a hx R.normal (qCartierReal hDq) hG
  have hBr := realCartier hB.2.1
  obtain ⟨G₀,hG₀,hG₀r,_⟩ := pullbackExists R.normal J.normalW J.d G hGr
  obtain ⟨B₀,hB₀,hB₀r,_⟩ := pullbackExists R.normal J.normalW J.d B hBr
  have hD₀ : PullsTo u D G₀ := huw.symm ▸
    pullbackComposite R.a J.d w rfl hx R.normal J.normalW _ _ _ (qCartierReal hDq) hG hG₀
  have hΔ₀ := pullsSub J.d hG₀ hB₀
  have hΔne := effectivePullback J.d R.normal J.normalW _ _ (realSub hGr hBr) hΔ hΔ₀
  have hhA : Ample π ((1/2 : ℝ) • A) := scaleAmple (ampleOfCartier hA) (by norm_num)
  obtain ⟨η,hη,hop⟩ := ampleOpen π hπ hx _ _ hhA (qCartierReal hDq)
  obtain ⟨δ,hδ,hδη⟩ := exists_rat_btwn hη
  have hMd : Ample π ((1/2 : ℝ) • A-(δ : ℝ) • D) := by
    simpa only [neg_smul,← sub_eq_add_neg] using hop (-(δ : ℝ)) (by rwa [abs_neg,abs_of_pos hδ])
  have hMargin : Nef ρ ((1/2 : ℝ) • A₀-(δ : ℝ) • G₀) :=
    NV.nefAlong u hx J.normalW ρ hρ π hπ (𝟙 _) (Category.comp_id _)
      (nefOfAmple hMd) (pullsSub u (pullsSmul u hAu _) (pullsSmul u hD₀ _))
  have hAnef : Nef ρ ((1/2 : ℝ) • A₀) :=
    NV.nefAlong u hx J.normalW ρ hρ π hπ (𝟙 _) (Category.comp_id _)
      (nefOfAmple hhA) (pullsSmul u hAu _)
  have hMnef : Nef ρ M₀ :=
    NV.nefAlong u hx J.normalW ρ hρ π hπ (𝟙 _) (Category.comp_id _) hL hMu
  obtain ⟨P',hP',hP'r,_⟩ := pullbackExists hy J.normalT J.a R.P R.nef.1
  obtain ⟨H_T,hH_T,hH_Tr,_⟩ := pullbackExists hy J.normalT J.a H (realCartier hH.1)
  obtain ⟨P₀,hP₀r,hP₀⟩ := NV.properExists J.surjective J.normalT hP'r
  obtain ⟨H₀,hH₀r,hH₀⟩ := NV.properExists J.surjective J.normalT hH_Tr
  have hP₀' := NV.properToRestricts J.surjective J.normalT hP₀
  have hH₀' := NV.properToRestricts J.surjective J.normalT hH₀
  have hδ' : 0 < δ := by exact_mod_cast hδ
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  obtain ⟨n₀,hn₀⟩ := jetBasePull R q J hb hρ htπ hρcomp hP' hH_T hP₀' hH₀'
    (sub_pos.mpr hεc) (mul_pos hδ' hm')
  have hEr := realCartier (cartierOfIdealDivisor he)
  have hF := realCartier (cartierOfIdealDivisor J.idealW)
  refine ⟨n₀,fun n hn => ?_⟩
  have hnM : RCartier (n • M₀) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hM₀r _
  have hnef : Nef ρ (n • M₀ + (1/2 : ℝ) • A₀ - ((c-ε : ℚ) : ℝ) • J.divisorW) := by
    apply (nefCurveCriterion ρ hρ J.normalW _
      (realSub (realAdd hnM hAnef.1) (realSmul hF _))).mpr
    intro C hv
    rw [jetDegree J.normalW C hM₀r hA₀r hF]
    rcases jetDegrees R q J (realSub hG₀r hB₀r) hΔne hΔ₀ hAway C with heq | hnon
    · have h1 := (nefCurveCriterion ρ hρ J.normalW _ hAnef.1).mp hAnef C hv
      have h2 := (nefCurveCriterion ρ hρ J.normalW _ hMnef.1).mp hMnef C hv
      rw [degree_smul J.normalW C hA₀r] at h1
      rw [heq,mul_zero,sub_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) h2) h1
    · have hb' := hn₀ n hn
      have h1 := (nefCurveCriterion ρ hρ J.normalW _ hb'.1).mp hb' C hv
      have h2 := (nefCurveCriterion ρ hρ J.normalW _ hMargin.1).mp hMargin C hv
      rw [jetDegree J.normalW C hP₀r hH₀r hF,Rat.cast_mul,Rat.cast_natCast] at h1
      rw [degreeSub J.normalW C hAnef.1 (realSmul hG₀r _),degree_smul J.normalW C hA₀r,
        degree_smul J.normalW C hG₀r] at h2
      rw [degreeSub J.normalW C hG₀r hB₀r,
        jetPolarizationDegree R q J hH.1 m hHL hB hB₀ hH_T hH₀' C] at hnon
      rw [jetWeightDegree R q J hx hL.1 hMu hP' hP₀' C]
      linarith only [h1,h2,mul_nonneg hδ.le hnon]
  have hnM' : RCartier (n • M') := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]; exact realSmul hRCM' _
  have hnefr : Nef (q.f ≫ π) (n • M' + (1/2 : ℝ) • A' - ((c-ε : ℚ) : ℝ) • E) := by
    apply jetNefDown J.t J.normalW hz hρ hqπ (Category.assoc _ _ _).symm hnef
      (realSub (realAdd hnM' (realSmul hRCA' _)) (realSmul hEr _))
    rw [← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ]
    exact pullsSub J.t (pullbackLinear J.t _ _ _ _ (pullsSmul J.t hM₀ _) hA₀ _)
      (pullsSmul J.t J.pullE _)
  have ha := ampleAddNef _ hqπ hz _ _ hReserve hnefr
  have ha' : (1/2 : ℝ) • A' - (ε : ℝ) • E +
      (n • M' + (1/2 : ℝ) • A' - ((c-ε : ℚ) : ℝ) • E) = A' + n • M' - (c : ℝ) • E := by
    rw [Rat.cast_sub]
    module
  exact ha' ▸ ha

/-- On a finite normal modification of the prescribed source blowup,
an ample Cartier perturbation of a sufficiently large weight of L
separates the fixed multiple of the exceptional ideal. -/
theorem normalizedJets {Y : Variety k} {K Δ : Divisor X} (h : ReducedSetting π K Δ L)
    (R : Quotient π L) (H : Divisor R.Y) (hH : AmpleCartier R.v H) (hb : BaseJets R H)
    (A : Divisor X) (hA : AmpleCartier π A) (c : ℕ) (hc : 0 < c)
    (g : Modification Y X) (hg : BlowupOf R.I g.f)
    (q : Modification Z X) (hz : IsNormal Z.S) (b : Z.S ⟶ Y.S)
    (hfin : IsFinite b) (hq : b ≫ g.f = q.f)
    {E : Divisor Z} (he : IdealDivisor (R.I.comap q.f) E) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G, PullsTo q (A+n • L) G → Ample (q.f ≫ π) (G - c • E) := by
  obtain ⟨_,hπ,hfac,hk,_,_,hL,_⟩ := h
  have hx := hk.1.1
  obtain ⟨A',hA',_,_⟩ := pullbackExists hx hz q A (realCartier hA.1)
  obtain ⟨M',hM',_,_⟩ := pullbackExists hx hz q L hL.1
  obtain ⟨ε,_,hεc,hres⟩ := jetReserve hx hz q g b hfin hq hg he hA hA' c
    (by exact_mod_cast hc)
  obtain ⟨n₀,hn₀⟩ := sourceJetNefReserve hπ.1 hx hfac R hL H hH hb q hz he hA hA' hM' hεc hres
  refine ⟨n₀,fun n hn G hG => ?_⟩
  have hr : RCartier (A+n • L) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realAdd (realCartier hA.1) (realSmul hL.1 _)
  have hp : PullsTo q (A+n • L) (A'+n • M') := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullbackLinear q A L A' M' hA' hM' (n : ℝ)
  rw [samePullback q hx hz hr hG hp]
  simpa only [Rat.cast_natCast,Nat.cast_smul_eq_nsmul ℝ] using hn₀ n hn

/-- The given blowup need not be normal. On its finite normalization
the pulled-back ideal is invertible, and the estimate holds for every
divisor realizing the indicated pullback. -/
theorem normalizedJetModel {K Δ : Divisor X} (h : ReducedSetting π K Δ L)
    (R : Quotient π L) (H : Divisor R.Y) (hH : AmpleCartier R.v H) (hb : BaseJets R H)
    (A : Divisor X) (hA : AmpleCartier π A) (c : ℕ) (hc : 0 < c)
    (q : Modification Z X) (hq : BlowupOf R.I q.f) :
    ∃ (W : Variety k) (b : Modification W Z) (r : Modification W X) (E : Divisor W),
      IsNormal W.S ∧ IsFinite b.f ∧ IdealDivisor (R.I.comap r.f) E ∧ b.f ≫ q.f = r.f ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G, PullsTo r (A+n • L) G → Ample (r.f ≫ π) (G - c • E) := by
  obtain ⟨W,b,hw,hbfin⟩ := Resolution.normalization Z
  let r := composeModification b q
  have hi : ∀ x, InvertibleAt (R.I.comap r.f) x := by
    change ∀ x, InvertibleAt (R.I.comap (b.f ≫ q.f)) x
    rw [Scheme.IdealSheafData.comap_comp]
    exact Resolution.invertible_pull b _ hq.1
  obtain ⟨E,hE⟩ := idealDivisorExists _ hi
  exact ⟨W,b,r,E,hw,hbfin,hE,rfl,normalizedJets h R H hH hb A hA c hc q hq r hw b.f hbfin rfl hE⟩

/-- Clear the index of L before descending the ample invertible sheaf.
This keeps the multiplicity of the exceptional ideal equal to the
chosen index times the requested jet order. -/
theorem jetMultiple {K Δ : Divisor X} (h : ReducedSetting π K Δ L)
    (R : Quotient π L) (H : Divisor R.Y) (hH : AmpleCartier R.v H) (hb : BaseJets R H)
    (A : Divisor X) (hA : AmpleCartier π A) (c : ℕ) (hc : 0 < c)
    (q : Modification Z X) (hq : BlowupOf R.I q.f) :
    ∃ (W : Variety k) (b : Modification W Z) (r : Modification W X) (E : Divisor W),
      IsNormal W.S ∧ IsFinite b.f ∧ IdealDivisor (R.I.comap r.f) E ∧ b.f ≫ q.f = r.f ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ m : ℕ, 0 < m ∧ Cartier (m • (A+n • L)) ∧
        ∃ G, PullsTo r (m • (A+n • L)) G ∧ AmpleCartier (r.f ≫ π) (G - (m*c) • E) := by
  obtain ⟨W,b,r,E,hw,hbfin,hE,hr,n₀,hn₀⟩ := normalizedJetModel h R H hH hb A hA c hc q hq
  obtain ⟨_,hπ,_,hk,_,⟨m,hm,hmc⟩,hL,_⟩ := h
  have hx := hk.1.1
  have : IsProper (r.f ≫ π) := isProper_of_isProjectiveMorphism _
    (IsProjectiveMorphism.comp r.projective.1 hπ.1.1)
  refine ⟨W,b,r,E,hw,hbfin,hE,hr,n₀,fun n hn => ?_⟩
  have hcart : Cartier (m • (A+n • L)) := by
    rw [smul_add,smul_comm m n L]
    exact Comparison.cartierAdd (Comparison.cartierNat hA.1 m) (Comparison.cartierNat hmc n)
  have hrc : RCartier (A+n • L) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realAdd (realCartier hA.1) (realSmul hL.1 _)
  obtain ⟨G,hG,_,_⟩ := pullbackExists hx hw r (A+n • L) hrc
  have hmp : PullsTo r (m • (A+n • L)) (m • G) := by
    simpa only [Nat.cast_smul_eq_nsmul ℝ] using pullsSmul r hG (m : ℝ)
  refine ⟨m,hm,hcart,m • G,hmp,Resolution.ample_cartier _
    (Resolution.cartier_sub (cartierPull r hx hw hcart hmp)
      (Comparison.cartierNat (cartierOfIdealDivisor hE) (m*c))) ?_⟩
  have ha := Session5.scaleAmple (hn₀ n hn G hG) (Nat.cast_pos.mpr hm : 0 < (m : ℝ))
  rw [Nat.cast_smul_eq_nsmul ℝ,smul_sub,← mul_smul] at ha
  exact ha

end BCHM.BPF
end
