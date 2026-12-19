module
public import BCHM.Session3.GMainBoundary
public import BCHM.Session3.GMainPrograms
import BCHM.Session3.GraphAmple
import BCHM.Session3.GraphRestart
import BCHM.Session3.GraphSlope
import BCHM.Session3.GMainFibre
import BCHM.Session3.GStepsSupport
import BCHM.Session3.AmpleModels
import BCHM.Session3.FlipPositivity
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session3.ExtraBase
import BCHM.Session3.LocalFlips
import Mathlib.Tactic.Linarith
import BCHM.Session4.ExDimension
import BCHM.Session4.ExPullback
import BCHM.Session5.Vertices
import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Preparing the initial stage over the affine neighbourhood of
the coordinate graph. All floor components retained at this stage are
exceptional for the map to the original chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.CoordinateGraph.MarkedOpen
open Comparison Session1 Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {T W X U : Variety k}
    {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {χ : T.F → k} {D : G.MarkedOpen χ} {B : Marks Z} {I : Finset T.F}
    {R : WeightedResolution D B I} {t : ℚ}
    {j : W.S ⟶ G.Z.S} {i : X.S ⟶ R.R.M.S} {a : Modification X W}

theorem WeightedResolution.factorial (R : WeightedResolution D B I) :
    QFactorial R.R.M :=
  fun P hP => ⟨1,one_pos,by simpa using R.R.reg.integralCartier P hP⟩

theorem WeightedResolution.orders (R : WeightedResolution D B I) {i : X.S ⟶ R.R.M.S}
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ R.R.d.f = a.f ≫ j)
    (P : Prime X) (f : T.F) :
    (ord P (a.pull (openField j (G.fieldMap f))) : ℝ) = R.weight (Open.prime i P) f := by
  have := Open.dominant i
  have := Open.dominant j
  have h : R.R.d.pull (G.fieldMap f) = R.R.c.pull (Z.ι f) := by
    let u := Resolution.compose G.b R.R.d
    let g := Z.a.pull.symm (Z.ι f)
    exact (Resolution.pull_comp Z.a R.R.c u R.R.comm g).symm.trans
      (congrArg R.R.c.pull (Z.a.pull.apply_symm_apply _))
  change (ord P (a.pull (dominantFunctionFieldMap j (G.fieldMap f))) : ℝ) = _
  rw [Open.pull_square a R.R.d j i he,h,ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rfl

theorem MarkedBoundary.orders (M : MarkedBoundary R t) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ R.R.d.f = a.f ≫ j) (hj : Set.range j ⊆ D.V)
    (ht : 0 < t) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    {V : Divisor X} (hle : Open.divisor i M.Ω ≤ V)
    (hV : ∀ P, V P = 1 ↔ Open.divisor i M.Ω P = 1) :
    MarkOrders B I t M.g ((G.fieldMap.trans (openField j)).trans a.pull) V := by
  let e := (G.fieldMap.trans (openField j)).trans a.pull
  have ev (P : Prime X) (f) : (ord P (e f) : ℝ) = R.weight (Open.prime i P) f :=
    R.orders he P f
  have hn (f) (hf : f ∈ I) : f ≠ 0 := fun h => hz (h ▸ hf)
  have pos (f : T.F) (hf : f ∈ Z.A) (hf0 : f ≠ 0) (P : Prime X) : 0 ≤ ord P (e f) := by
    apply (Int.cast_nonneg_iff (R := ℝ)).mp
    rw [ev]
    exact Int.cast_nonneg (regular_pull R.R.c hf hf0 (Open.prime i P))
  refine ⟨fun f hf => ⟨hn _ hf,pos f (hm hf).1 (hn _ hf)⟩,
    fun r => pos _ (B.regular r).1 (B.regular r).2,
    fun r => ⟨(M.general r).1,(M.general r).2.1,fun P => ?_⟩,ht,M.length,?_,?_⟩
  · exact (Int.cast_nonneg_iff (R := ℝ)).mp (((M.general r).2.2 (Open.prime i P)).trans_eq (ev P _).symm)
  · intro P hP
    have hmem : R.R.d.f (Open.prime i P).val ∈ D.V := by
      change (i ≫ R.R.d.f) P.val ∈ D.V
      rw [he]
      exact hj (Set.mem_range_self _)
    have h : M.Ω (Open.prime i P) ≠ 1 := mt (hV P).mpr hP
    apply le_trans _ (hle P)
    rw [Open.coeff,← M.bound _ hmem h]
    change (∑ r, (B.e r:ℝ)*(ord P (e (B.f r)):ℝ)) +
      ((t:ℝ)/M.n)*(∑ r, (ord P (e (M.g r)):ℝ)) ≤ _
    simp only [ev,Marks.val]
    <;> exact le_rfl
  · intro P hP r f hf
    have hfin : {x | ∃ g ∈ I, g ≠ 0 ∧ x = R.weight (Open.prime i P) g}.Finite := by
      refine (I.finite_toSet.image (R.weight (Open.prime i P))).subset ?_
      rintro _ ⟨g,hg,_,rfl⟩
      exact ⟨g,hg,rfl⟩
    apply (Int.cast_le (R := ℝ)).mp
    change (ord P (e (M.g r)) : ℝ) ≤ (ord P (e f) : ℝ)
    rw [ev,ev,M.minimum _ ((hV P).mp hP)]
    exact csInf_le hfin.bddBelow ⟨f,hf,hn _ hf,rfl⟩

theorem MarkedBoundary.old (M : MarkedBoundary R t) :
    G.OldFloor (𝟙 G.Z.S) R.R.d M.Ω := by
  intro P
  rw [M.floor]
  have h := (R.R.enum.2 P).symm.trans (R.R.enumW.2 P)
  change _ ↔ Order.coheight ((R.R.c.f ≫ Z.a.f) P.val) ≠ 1 at h
  rw [R.R.comm] at h
  exact h

theorem MarkedBoundary.span (M : MarkedBoundary R t) : FloorSpan R.R.d M.Ω :=
  FloorSpan.of_primes R.factorial R.R.span fun i =>
    (M.floor _).mpr ((R.R.enum.2 _).mp (Set.mem_range_self i))

theorem MarkedBoundary.ample (M : MarkedBoundary R t) :
    ∃ J : Divisor R.R.M, AmpleCartier R.R.d.f J ∧ ∀ P, J P ≠ 0 → 0 < M.E P := by
  obtain ⟨A,ha,hpush⟩ := R.R.ample_exceptional Z.data Z.image
  rw [R.R.comm] at ha
  have hr : RationalDiv A := Session5.ratOfQC ⟨1,one_pos,by simpa using ha.1⟩
  obtain ⟨n,_,hn⟩ := Models.ampleMultiple hr
    (graph_ample_over R.R.d G.b R.R.reg.normal R.factorial (ampleOfCartier ha))
  refine ⟨_,hn,fun P hP => (M.support P).mpr ?_⟩
  intro he
  have hz : A P = 0 := hpush ⟨_,he⟩ P rfl
  exact hP (by rw [Finsupp.nsmul_apply,hz,smul_zero])

theorem MarkedBoundary.restrict (M : MarkedBoundary R t) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ R.R.d.f = a.f ≫ j) (hj : Set.range j ⊆ D.V)
    (hi : i ≫ R.R.M.toSpec = X.toSpec)
    (hr : Set.range i = R.R.d.f ⁻¹' Set.range j) (hx : IsNormal X.S) :
    let K := Open.divisor i M.K
    let Ω := Open.divisor i M.Ω
    let E := Open.divisor i M.E
    Dlt K Ω ∧ RationalDiv Ω ∧ QPrincipal (K+Ω-E) ∧
    0 ≤ E ∧ (∀ P, 0 < E P ↔ Ω P = 1) ∧ G.OldFloor j a Ω ∧
    FloorSpan a Ω ∧ ∃ J : Divisor X, AmpleCartier a.f J ∧ ∀ P, J P ≠ 0 → 0 < E P := by
  have hf := Open.factorial i R.factorial
  obtain ⟨J,hJ,hs⟩ := M.ample
  have ho := M.old.restrict a i j he
  rw [Category.comp_id] at ho
  refine ⟨Open.dlt i hi hx R.factorial hf M.dlt M.dlt.1.1 le_rfl,
    fun P => M.rat (Open.prime i P),?_,fun P => M.effective (Open.prime i P),
    fun P => (M.support _).trans (M.floor _).symm,ho,
    M.span.restrict a i j hi he R.R.reg.normal hx hf,
    _,Open.ampleCartier i j he hr hJ,fun P => hs (Open.prime i P)⟩
  have eq : Open.divisor i M.K + Open.divisor i M.Ω - Open.divisor i M.E =
      Open.divisor i M.A := by
    ext P
    refine M.adjoint (Open.prime i P) ?_
    change (i ≫ R.R.d.f) P.val ∈ D.V
    rw [he]
    exact hj (Set.mem_range_self _)
  rw [eq]
  exact qprincipal_open i M.correction

variable {p n : ℕ} [CharP k p] {z : W.S}

set_option maxHeartbeats 5000000 in
theorem MarkedBoundary.initiate (M : MarkedBoundary R t) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ R.R.d.f = a.f ≫ j) (hj : Set.range j ⊆ D.V)
    (hi : i ≫ R.R.M.toSpec = X.toSpec)
    (hr : Set.range i = R.R.d.f ⁻¹' Set.range j) (hx : IsNormal X.S)
    (hjk : j ≫ G.Z.toSpec = W.toSpec) (hjz : j z = D.z) (hw : IsAffine W.S)
    (ht : 0 < t) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m) (hc : BadCharacter Z χ)
    (hp : p.Prime) (input : GraphWallInput k p n)
    (hzero : ZeroFloorInput k p n) (hlarger : LargerBases k n 0)
    (hd : InRange p X) (hn : topologicalKrullDim X.S = n)
    (d : Modification X U) (e : Modification U W) (hde : d.f ≫ e.f = a.f)
    (hu : IsNormal U.S) (L : Divisor U) (hL : AmpleCartier e.f (-L))
    (hl : 0 ≤ L) (hsupp : BCHM.support L = e.f ⁻¹' {z})
    (stop : Discard.Terminates e.f z p n) :
    D.Stalled p B I t M.g := by
  obtain ⟨hpair,hΩ,hpr,hEff,hFloor,hOrd,hSpan,J,hJ,hJ'⟩ := M.restrict he hj hi hr hx
  have hf := Open.factorial i R.factorial
  obtain ⟨H,hH,hHc⟩ := hL.1.pull hu d
  let v := 2*(n:ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨g⟩ := floor_start hp a hw hf hpair hΩ hpr hEff J hJ hJ' hHc
    (graph_free d e hw hx hu hL hH) v hv.le
  have hfloor (P : Prime X) (h : a.f P.val = z) : Open.divisor i M.Ω P = 1 := by
    apply (hOrd P).mpr
    rw [h,hjz]
    exact D.over_higher_codimension hc
  have hneg : PullsTo d L (-H) := by simpa using pullsSmul d hH (-1)
  have hvertical (P) (h : (-H) P ≠ 0) : a.f P.val = z := by
    have hP := pull_support_subset hu hneg (support_of_coeff h)
    rw [hsupp] at hP
    rw [← hde]
    exact hP
  have htrace : PointTrace a z (Open.divisor i M.K) g.G g.C g.E (-H) :=
    ⟨g.principal,g.nonneg,fun P => ((g.support P).trans (hFloor P)).trans (g.floors P).symm,
      by simpa using g.scaling,fun P => (hneg P).nonneg hu hl,
      fun P h => ⟨(g.floors P).mpr (hfloor P (hvertical _ h)),hvertical _ h⟩,g.rat,g.rc⟩
  have ho : G.OldFloor j a g.G := fun P => (g.floors P).trans (hOrd P)
  have hs : FloorSpan a g.G := by
    intro D'
    obtain ⟨A,ha,hb⟩ := hSpan D'
    exact ⟨A,ha,fun P hP => (g.floors P).mpr (hb P hP)⟩
  exact D.programs hjk hjz hj g hp input hzero hlarger d e hde hu hf hd hn
    (fun P => (hFloor P).mp) hfloor L hL hl hsupp hH (by unfold v;linarith) hv
    htrace ho hs (M.orders he hj ht hz hm g.base g.floors) stop

set_option maxHeartbeats 5000000 in
theorem MarkedBoundary.failure (M : MarkedBoundary R t)
    (ht : 0 < t) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m) (hc : BadCharacter Z χ)
    (hp : p.Prime) (input : GraphWallInput k p n)
    (hzero : ZeroFloorInput k p n) (hlarger : LargerBases k n 0)
    (hd : InRange p Z.Y) (hn : topologicalKrullDim Z.Y.S = n)
    (stop : ∀ {U W : Variety k} (f : U.S ⟶ W.S) (z : W.S), Discard.Terminates f z p n) :
    D.Stalled p B I t M.g := by
  let W := Open.openPart G.Z D.V ⟨D.z,D.mem⟩
  let j : W.S ⟶ G.Z.S := D.V.ι
  have hjk : j ≫ G.Z.toSpec = W.toSpec := rfl
  let z : W.S := ⟨D.z,D.mem⟩
  have hjz : j z = D.z := rfl
  obtain ⟨U,e,l,hl,hlk,hu,hel,hrl⟩ := Glue.base_open R.ρ R.normal j hjk
  obtain ⟨X,d,i,hi,hik,hx,hdi,hri⟩ := Glue.base_open R.τ R.R.reg.normal l hlk
  let a := composeModification d e
  have he : i ≫ R.R.d.f = a.f ≫ j := by
    change _ = (d.f ≫ e.f) ≫ j
    rw [← R.triangle,← Category.assoc,hdi,Category.assoc,hel,Category.assoc]
  have hr : Set.range i = R.R.d.f ⁻¹' Set.range j := by rw [hri,hrl,← R.triangle];rfl
  have dim : topologicalKrullDim X.S = topologicalKrullDim Z.Y.S :=
    (dimensionOfModification a).trans
      ((ExtraBase.dimension G.Z D.V ⟨D.z,D.mem⟩).trans
        ((dimensionOfModification G.b).trans (dimensionOfModification Z.a).symm))
  let L := Open.divisor l R.H
  have hL : AmpleCartier e.f (-L) := by
    rw [show -L = Open.divisor l (-R.H) by ext;rfl]
    exact Open.ampleCartier l j hel hrl R.ample
  have hs : BCHM.support L = e.f ⁻¹' {z} := by
    rw [Open.support_divisor,R.locus]
    ext x
    change (l ≫ R.ρ.f) x = D.z ↔ e.f x = z
    rw [hel,Scheme.Hom.comp_apply,← hjz,j.isOpenEmbedding.injective.eq_iff]
  exact M.initiate he D.V.range_ι.le hik hr hx hjk hjz D.affine ht hz hm hc hp input
    hzero hlarger ⟨hd.1,dim.trans_lt hd.2⟩ (dim.trans hn) d e rfl hu L hL
    (fun P => R.effective (Open.prime l P)) hs (stop e.f z)

end BCHM.Graphs.CoordinateGraph.MarkedOpen
end
