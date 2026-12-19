module

public import BCHM.Session1.CriticalHistory
public import BCHM.Graphs
public import BCHM.Session1.ThroughChar
public import BCHM.Session3.GenericInitial
public import BCHM.Session3.GenericInitiate

import BCHM.Session3.GStepsUpper
import BCHM.Session3.SpreadRank
import BCHM.Session3.GMainTransforms
import BCHM.Session3.GMainDirection
import BCHM.Session4.DirReplaced
import BCHM.Session3.GraphAmple
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import BCHM.Session3.GStepsHistoryRestart
import BCHM.Session3.ExtraBase

/-! Scaling on the first graph and the restart with the marked fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4
variable {k : Type u} [Field k] {X Z W V : Variety k} {a : Modification X W}
  {K B C H : Divisor X} {L : Divisor W} {p : ℕ} [CharP k p]
variable [IsAlgClosed k]
theorem GraphTrace.upper_through_char (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) X)
    (g : GraphTrace a K B C H L) (n : ℕ) (hn : topologicalKrullDim X.S = n)
    (hf : QFactorial X) (h : Dlt K B) (d : Modification X Z) (b : Modification Z W)
    (he : d.f ≫ b.f = a.f) (hz : IsNormal Z.S)
    {A : Divisor Z} (ha : AmpleCartier b.f A) (hh : PullsTo d A H)
    (hnef : Nef d.f (K+B)) (v : ℝ) (hv : 2*((n:ℝ)-1) ≤ v) :
    Nef a.f (K+B+v • C) := by
  have hx := h.1.2.1.1
  have hr := restrict_basis_pull d hx hz ha.1 hh
  obtain ⟨E,hE⟩ := g.adjoint
  have hF := hE.form hx hf (d.f ≫ b.f)
  have hu := graphUpper_through_char hp hd n hn hf d b K B H h hz hnef hr.2.1 A ha hr
    (fun _ hα => hF.negative hx hf hα.1)
  have rc := realCartierOfFactorial hf
  have hnum := num_of_qprincipal hx hf a.f _ _ g.equiv
  apply (nefCurveCriterion _ a.projective hx _ (rc _)).mpr
  intro T ht
  have ht' : T.Vertical (d.f ≫ b.f) := he.symm ▸ ht
  have hle : 0 ≤ degree T H := by
    rcases graphDegree d b hx hz ha hr T ht' with ⟨_,h0⟩ | hp'
    · exact h0.ge
    · exact zero_le_one.trans hp'
  rw [he] at hu
  have hh' := (nefCurveCriterion _ a.projective hx _ (rc _)).mp hu T ht
  rw [linearDegree hx T _ _ _ (rc _) (rc _)] at hh'
  rw [linearDegree hx T _ _ _ (rc _) (rc _),degree_eq hx (rc _) (rc _) hnum ht]
  exact hh'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hv hle) _)

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W Z : Variety k}
    {p : ℕ} [CharP k p] {K B : Divisor X} {S : Prime X}
theorem graph_second_through_char (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) (topologicalKrullDim W.S))
    (a : Modification X W) (ha : NegativeFloor a K S B)
    (hd : InRange (p+1) Y) (b : Modification Y W) (hf : QFactorial Y)
    {M G C H : Divisor Y} (h : Dlt M G) {L : Divisor W}
    (g : GraphTrace b M G C H L) {m : ℝ} (hm : 0 < m)
    (hpush : PushesTo a (m • S.divisor) L)
    (v : ℝ) (hv : 0 < v) (hupper : Nef b.f (M+G+v • C))
    (hC : 0 ≤ C) (hδ : ∃ t : ℝ, 0 < t ∧ t • C ≤ Fraction G)
    (hr : Restart ⟨Y,b.f,b.projective,hf,M,G,C,h⟩ v) :
    FlipExists a K (S.divisor+B) := by
  let s : Stage W := ⟨Y,b.f,b.projective,hf,M,G,C,h⟩
  have stop (r : Run W) (he : r.s 0 = s) (hle : r.u 0 ≤ v) : ¬∀ i, (r.w i).FloorNegative := by
    intro hn
    have hd' : InRange (p+1) (r.s 0).X := by rw [he];exact hd
    have hctl : r.Controlled := by rw [Run.Controlled,he];exact ⟨hC,hδ⟩
    have hr' : Restart (r.s 0) v := by rw [he];exact hr
    exact input.restart r (by rw [he];exact dimensionOfModification b) hd' hctl v hle hr' hn
  obtain ⟨T,hT⟩ := scaled_endpoint s v hv hupper stop
  obtain ⟨d,he⟩ := T.modification b rfl
  have he' : T.φ.a.f ≫ b.f = T.φ.b.f ≫ d.f := by rw [he];exact T.φ.overBase
  obtain ⟨H',ht,_⟩ := transformUnique h.1.2.1.1 T.φ H
  have g' := GraphTrace.transform T.φ g h.1.2.1.1 d he' T.canonical T.boundary T.scaling ht
  obtain ⟨E,hE⟩ := g'.adjoint
  have hdim : topologicalKrullDim T.φ.Y.S = topologicalKrullDim Y.S :=
    (dimensionOfModification T.φ.b).symm.trans (dimensionOfModification T.φ.a)
  have hd' : InRange (p+1) T.stage.X := ⟨hd.1,hdim.trans_lt hd.2⟩
  have hn : Nef T.φ.ρ (T.K+T.B) := by
    by_contra hn
    obtain ⟨F⟩ := graph_failure_through_char hp input T.stage hd' d he g'.rat g'.scaling
      (hE.form T.φ.normal T.fac T.φ.ρ) T.upper T.positive T.nef hT hn
    exact no_second_failure T.stage F ⟨g'.effective,g'.floors,
      num_of_qprincipal T.φ.normal T.fac T.φ.ρ _ _ g'.equiv⟩
  exact graph_terminal a ha d T.φ.normal T.fac hE hm hpush g'.push g'.equiv
    T.positive (by rw [he];exact T.nef) (by rw [he];exact hn)

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U V W : Variety k}
    {a : Modification X W} {K B : Divisor X} {S : Prime X}
    {b : Modification Y W} {M G H : Divisor Y} {L : Divisor W}
    {v m : ℝ} {z : W.S} {p n : ℕ} [CharP k p]
set_option maxHeartbeats 5000000 in
theorem GraphStart.over_refinement_through_char (g : GraphStart b M G H v)
    (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n)
    (hf : QFactorial Y)
    (d : Modification Y U) (e : Modification U W) (he : d.f ≫ e.f = b.f)
    {J : Divisor U} (hJ : AmpleCartier e.f J) (hh : PullsTo d J H)
    (hv : 2*((n:ℝ)-1) ≤ v) (hv' : 0 < v)
    (tr : GraphTrace b M g.G g.C H L)
    (D : Divisor Y) (A : Discard.History e.f z (p+1) n
      ⟨Y,d.f,d.projective,hf,M,g.G,D,g.pair⟩)
    (hn : Nef A.T.stage.π A.T.stage.D)
    (u : V.S ⟶ W.S) [IsOpenImmersion u] (e' : Modification A.B V)
    (he' : A.j ≫ e.f = e'.f ≫ u) (hr : Set.range A.j = e.f ⁻¹' Set.range u)
    (a' : Modification X V) {K' B' : Divisor X} {S' : Prime X}
    (ha : NegativeFloor a' K' S' B')
    (hm : 0 < m) (hpush : PushesTo a' (m • S'.divisor) (Open.divisor u L)) :
    FlipExists a' K' (S'.divisor+B') := by
  have := A.openImage
  obtain ⟨i,hi,hik,hiπ,hri,hK,hG⟩ := A.start_open d rfl
  change A.start.K = Open.divisor i M at hK
  change A.start.B = Open.divisor i g.G at hG
  let c := composeModification A.b e'
  have hib : i ≫ b.f = c.f ≫ u := by
    change _ = (A.b.f ≫ e'.f) ≫ u
    rw [← he,← Category.assoc,hiπ,Category.assoc,he',Category.assoc]
  have hir : Set.range i = b.f ⁻¹' Set.range u := by rw [hri,hr,← he];rfl
  have hy := A.start.pair.1.2.1.1
  obtain ⟨g',hg,hc⟩ := g.restrict c i u hik hib hir hy hf A.start.fac
  have tr' : GraphTrace c (Open.divisor i M) g'.G g'.C (Open.divisor i H)
      (Open.divisor u L) := by
    rw [hg,hc]
    exact tr.restrict c i u hib
  have hJ' := Open.ampleCartier A.j u he' hr hJ
  have hh' : PullsTo A.b (Open.divisor A.j J) (Open.divisor i H) :=
    fun P => Discard.pull_open d A.b A.j i hiπ (hh (Open.prime i P))
  obtain ⟨d',hd'⟩ := A.T.modification A.b A.base_map
  have hφ : A.T.φ.a.f ≫ A.b.f = A.T.φ.b.f ≫ d'.f := by
    rw [A.base_map,hd'];exact A.T.φ.overBase
  have hk' : TransformsTo A.T.φ (Open.divisor i M) A.T.K := by
    rw [← hK];exact A.T.canonical
  have hb' : TransformsTo A.T.φ g'.G A.T.B := by
    rw [hg,← hG]; exact A.T.boundary
  have hn' : Negative A.T.φ (Open.divisor i M+g'.G) (A.T.K+A.T.B) := by
    rw [hg,← hK,← hG];exact A.T.comparison
  let c' := composeModification d' e'
  have hdiag : A.T.φ.a.f ≫ c.f = A.T.φ.b.f ≫ c'.f := by
    change _ ≫ A.b.f ≫ e'.f = _ ≫ d'.f ≫ e'.f
    rw [← Category.assoc,hφ,Category.assoc]
  obtain ⟨H',hpull,_,_⟩ := pullbackExists A.normal A.T.φ.normal d' _
    (realCartier hJ'.1)
  have hH := equal_pulls_graph A.T.φ A.b d' hφ hy A.normal (realCartier hJ'.1) hh' hpull
  obtain ⟨C',ht,_⟩ := transformUnique hy A.T.φ g'.C
  have hC := hH.move hy (realCartierOfFactorial A.start.fac _) g'.scaling ht
  have tr'' := GraphTrace.transform A.T.φ tr' hy c' hdiag hk' hb' ht (hH.transform hy)
  have hupper := tr''.upper_through_char hp A.range n A.dim A.T.fac A.T.pair d' e' rfl
    A.normal hJ' hpull (by rw [hd']; exact hn) v hv
  obtain ⟨hc',hδ⟩ := transform_reserve A.T.φ ht hb' g'.effective g'.reserve
  exact graph_second_through_char hp (input.move_dim ((dimensionOfModification c').symm.trans A.dim))
    a' ha A.range c' A.T.fac A.T.pair tr'' hm hpush v hv' hupper hc' hδ
    (g'.restart A.start.fac A.T.φ _ c' hdiag A.T.fac A.T.pair rfl hk' hb' hn' hC)

set_option maxHeartbeats 5000000 in
theorem GraphStart.no_nef_at_through_char (g : GraphStart b M G H v)
    (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n)
    (hf : QFactorial Y)
    (d : Modification Y U) (e : Modification U W) (he : d.f ≫ e.f = b.f)
    (hu : IsNormal U.S) {J : Divisor U} (hJ : AmpleCartier e.f J) (hh : PullsTo d J H)
    (hv : 2*((n:ℝ)-1) ≤ v) (hv' : 0 < v)
    (tr : GraphTrace b M g.G g.C H L)
    (ha : NegativeFloor a K S B) (hm : 0 < m) (hpush : PushesTo a (m • S.divisor) L)
    (hz : FailsAt a K (S.divisor+B) z)
    (D : Divisor Y) (A : Discard.History e.f z (p+1) n
      ⟨Y,d.f,d.projective,hf,M,g.G,D,g.pair⟩) :
    ¬ Nef A.T.stage.π A.T.stage.D := by
  intro hnef
  obtain ⟨O,hO⟩ := A.base
  have hzO : z ∈ O := by
    obtain ⟨x,hx⟩ := Resolution.surjective e z
    have h := A.keeps (show x ∈ e.f ⁻¹' ({z} : Set W.S) from hx)
    rw [hO,Set.mem_preimage,hx] at h
    exact h
  obtain ⟨J',hj,hsub⟩ := Reduction.window ha.2.2.2.2.2.2.1 z hz O hzO
  obtain ⟨A',e',hn',he',hr'⟩ := A.refine_base hnef J'.j J'.hj hu ⟨J'.x,hj⟩
    (by rw [hO]; exact Set.preimage_mono hsub)
  obtain ⟨P,hP,hneg,hfail⟩ := Open.negative_with_prime a J'.b J'.i J'.j J'.hi J'.hj
    J'.comm J'.image (Glue.normal J'.i ha.2.1.1.2.1.1) J'.hc K S B ha J'.x J'.fail
  have hpush' : PushesTo J'.b (m • P.divisor) (Open.divisor J'.j L) := by
    have eq : Open.divisor J'.i (m • S.divisor) = m • P.divisor := by
      refine (congrArg (fun R : Prime X => Open.divisor J'.i (m • R.divisor)) hP.symm).trans ?_
      ext Q
      simp [Prime.divisor,Finsupp.single_apply,(Open.prime J'.i).injective.eq_iff]
    rw [← eq]
    exact push_over_open hpush J'.b J'.i J'.j J'.comm
  have hflip := g.over_refinement_through_char hp input hf d e he hJ hh hv hv' tr D A' hn' J'.j
    e' he' hr' J'.b hneg hm hpush'
  exact hfail ⊤ trivial (flip_on_top J'.b hneg.1 _ _ hflip)

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Reduction
open Session3 Session3.Zero Discard Session1 Session4
variable {k : Type u} [Field k] {X W U Y T : Variety k} {p n b : ℕ}
  {a : Modification X W} {D : Prime W} {F : Finset X.F}
  {R : CoordinateGraph a D F} {E : SlopeEquations a D F}
variable [IsAlgClosed k] [CharP k p]
theorem initial_over_through_char (hp : p.Prime) [Fact (5 < p)] (hzero : ZeroFloorInput k (p+1) n) (E : SlopeEquations a D F)
    (g : W.S ⟶ U.S) (hg : g ≫ U.toSpec = W.toSpec)
    (hu : Regular U) (hdim : topologicalKrullDim U.S = b) (hi : LargerBases k n b)
    (z : W.S) (hzg : g z = genericPoint U.S)
    (s : Stage R.Z)
    (hfloor : ∀ P : Prime s.X, s.π P.val ∈ support R.H → s.B P = 1)
    (hred : ∀ P : Prime s.X, s.B P ≠ 1 → Order.coheight (R.b.f (s.π P.val)) = 1)
    (A : History R.b.f z (p+1) n s) (Q : GraphFailure A.T.stage) (hr : RationalDiv A.T.stage.B)
    (y : Q.T.S) (hy : FailsAt Q.f A.T.stage.K A.T.stage.B y)
    (heq : R.b.f (A.j (Q.q y)) = z) :
    ∃ J : Window Q.f A.T.stage.K A.T.stage.B,
      Data (p+1) J.b (Open.divisor J.i A.T.stage.K) (Open.divisor J.i A.T.stage.B) ∧
      Nonempty (OverGenericPoint R E g J.b (Open.divisor J.i A.T.stage.K)
        (Open.divisor J.i A.T.stage.B)) ∧
      (∃ P : Prime J.Y, Open.divisor J.i A.T.stage.B P = 1) ∧
      ∀ P : Prime J.Y, Open.divisor J.i A.T.stage.B P = 1 → Ample J.b.f (-P.divisor) := by
  obtain ⟨O,hO,havoid,hneg⟩ := A.clear_at_through_char hp hzero g hg hzg hu hdim hi R.b.projective
    R.H R.ample.1 R.effective hfloor Q hr y hy heq
  let r := Q.q ≫ A.j ≫ R.b.f
  obtain ⟨V,t,m,hV,ht,ht0,hm,ho⟩ := E.local_eq (r y)
  obtain ⟨J,hj',hj⟩ := window Q.contraction y hy (O ⊓ r ⁻¹ᵁ V) ⟨hO,hV⟩
  have d : Data (p+1) Q.f A.T.stage.K A.T.stage.B :=
    ⟨A.range,A.T.fac,Q.small,Q.contraction,Q.rank,A.T.stage.pair,hr,Q.negative⟩
  have hmem (w : J.Y.S) : Q.f.f (J.i w) ∈ O ⊓ r ⁻¹ᵁ V :=
    hj (show J.i w ∈ Q.f.f ⁻¹' Set.range J.j by rw [← J.image]; exact Set.mem_range_self _)
  obtain ⟨c,hc⟩ := A.T.modification A.b A.base_map
  change c.f = A.T.stage.π at hc
  have := A.openImage
  obtain ⟨Z,d',i,hZ,hopen,hd'⟩ := Open.extend A.j A.overK c A.T.stage.pair.1.2.1.1
  have hbase : i ≫ Z.toSpec = A.T.stage.X.toSpec := by
    rw [← d'.projective.2,← Category.assoc,hd',Category.assoc,A.overK,c.projective.2]
  have e (x : A.T.stage.X.S) : d'.f (i x) = A.j (A.T.stage.π x) := by
    rw [← hc]
    exact congrArg (fun q : A.T.stage.X.S ⟶ R.Z.S => q x) hd'
  have hpatch : ∃ C : Patch R E J.b (Open.divisor J.i A.T.stage.B), C.r = J.j ≫ r := by
    refine ⟨⟨Z,hZ,d',J.i ≫ i,inferInstance,by rw [Category.assoc,hbase,J.hi],
      J.j ≫ r,?_,?_,?_,V,t,m,ht,ht0,hm,?_,ho⟩,rfl⟩
    · change (J.i ≫ i) ≫ d'.f ≫ R.b.f = J.b.f ≫ J.j ≫ Q.q ≫ A.j ≫ R.b.f
      rw [Category.assoc,← Category.assoc i,hd',hc,← Q.overBase,Category.assoc Q.f.f,
        Category.assoc Q.f.f,Category.assoc Q.q,← Category.assoc J.i,J.comm,Category.assoc]
    · intro P hP
      obtain ⟨P',hπ,hB,_⟩ := A.prime (Open.prime J.i P)
      change Order.coheight (R.b.f (d'.f (i (J.i P.val)))) = 1
      rw [e]
      change Order.coheight (R.b.f (A.j (A.T.stage.π (Open.prime J.i P).val))) = 1
      rw [hπ]
      exact hred _ (fun h => hP (hB.trans h))
    · intro w
      change d'.f (i (J.i w)) ∉ _
      rw [e,← Q.overBase]
      exact havoid _ (hmem w).1
    · intro w
      change R.b.f (d'.f (i (J.i w))) ∈ _
      rw [e,← Q.overBase]
      exact (hmem w).2
  obtain ⟨C,hC⟩ := hpatch
  refine ⟨J,J.restrict d,⟨⟨C,?_,J.x,?_,J.fails_at A.T.fac⟩⟩,?_,
    fun P h => J.anti P (hneg _ (hmem P.val).1 h)⟩
  · rw [hC,Category.assoc]
    unfold r
    rw [Category.assoc,Category.assoc,R.b.projective.2,A.overK,Q.proj.2,J.hj]
  · rw [hC,Scheme.Hom.comp_apply,hj']
    exact (congrArg g heq).trans hzg
  · obtain ⟨S,hS,hs⟩ := Q.crosses
    obtain ⟨P,hP⟩ := J.survives d S (Q.anti S hs)
    exact ⟨P,(congrArg A.T.stage.B hP).trans hS⟩

end BCHM.Graphs.Reduction
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session4 Session5 Discard Reduction
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k}
    {p n l : ℕ} [CharP k p] {a : Modification X W} {D : Prime W}
    {F : Finset X.F} {K B : Divisor X} {S : Prime X}
set_option maxHeartbeats 5000000 in
theorem CoordinateGraph.first_over_through_char (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n)
    (hzero : ZeroFloorInput k (p+1) n) (hd : InRange (p+1) X) (hw : IsAffine W.S)
    (R : CoordinateGraph a D F) (eqs : SlopeEquations a D F)
    (ha : NegativeFloor a K S B) (hD : a.f S.val = D.val)
    (f : W.S ⟶ U.S) (hfU : f ≫ U.toSpec = W.toSpec)
    (hu : Regular U) (hdim : topologicalKrullDim U.S = l) (hi : LargerBases k n l)
    (hdX : topologicalKrullDim X.S = n)
    (z : W.S) (hzg : f z = genericPoint U.S) (hfail : FailsAt a K (S.divisor+B) z)
    (stop : FibreTermination R.b.f z (p+1) n) : FirstPatch R eqs f (p+1) := by
  have hx := ha.2.1.1.2.1.1
  obtain ⟨G,L,Θ,_,hr,hgs,hplt,hplt',hk,hg,_,l,hl,t,ht⟩ := Completion.complete hp a hw S K B ha
  rw [sub_zero] at ht
  let B₀ := S.divisor+B+G
  have hB : RationalDiv B₀ := ratAdd (ratAdd (Session3.Zero.rat_prime S) ha.2.2.1) hr
  have hs : B₀ S = 1 := by simp [B₀,Prime.divisor,ha.2.2.2.1,hgs]
  obtain ⟨T⟩ := R.resolve hp ha hD {B₀} ∅ (by simp)
  obtain ⟨M,N,E,hdlt,hN,_,hpush,hE,_⟩ := T.adjoint ha.1 hplt.1 hB
    (Finset.mem_singleton_self _) hplt' hk hg ⟨l,t,hl,ht⟩
  obtain ⟨H,m,hH,hh,hm,hmp,he,hfloor⟩ := T.polarization ha hD hE hpush hs
  obtain ⟨A,hA,hA'⟩ := T.ample_exceptional ha hD
  let b := Resolution.compose a T.c
  have hf : QFactorial T.M := fun P hP => ⟨1,one_pos,by simpa using T.reg.integralCartier P hP⟩
  have heA (P) (hP : A P ≠ 0) : Exceptional b P := by
    apply (T.exceptional P).mp
    exact fun eq => hP (hA' ⟨_,eq⟩ P rfl)
  have hn := (dimensionOfModification T.c).trans hdX
  let v := 2*(n:ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨g⟩ := graph_start hp b hw hf hdlt hN hE A hA heA hH
    (graph_free T.d R.b hw T.reg.normal R.normal R.ample hh) v hv.le
  obtain ⟨J,hJ,_⟩ := pushforwardUnique a hplt'.1.2.1.1 hx (m • S.divisor)
  have tr : GraphTrace b M g.G g.C H J :=
    ⟨⟨g.E,g.adjoint⟩,PushesTo.compose rfl hplt'.1.2.1.1 hx hJ hmp,g.scaling,he,
      fun P hp => (g.floors P).mpr (hfloor P hp),g.rat,g.rc⟩
  have hd' : InRange (p+1) T.M := ⟨hd.1,(dimensionOfModification T.c).trans_lt hd.2⟩
  have hfrac : AmpleFraction T.d.f g.G :=
    ⟨g.A,g.positive,graph_ample_over T.d R.b T.reg.normal hf
      (by rw [← T.comm];exact g.ample),g.small⟩
  obtain ⟨C,u,hC,hpos,hδ,hup,hupper⟩ := fractional_scaling_start T.d T.reg.normal M g.G
    g.pair.1.2.1.2.2 g.rat hfrac
  let s : Stage R.Z := ⟨T.M,T.d.f,T.d.projective,hf,M,g.G,C,g.pair⟩
  have hred (P : Prime s.X) (hP : s.B P ≠ 1) : Order.coheight (R.b.f (s.π P.val)) = 1 := by
    change Order.coheight ((T.d.f ≫ R.b.f) P.val) = 1
    rw [← T.comm]
    exact Classical.byContradiction fun h => hP (g.adjoint.reduced P h)
  have hret (P : Prime s.X) (hP : R.b.f (s.π P.val) = z) : s.B P = 1 := by
    by_contra h
    have hz : Order.coheight z = 1 := hP ▸ hred P h
    obtain ⟨O,ho,hiso⟩ := a.isoAtPrime ha.2.2.2.2.2.2.1.2.1 ⟨z,hz⟩
    exact hfail O ho (flip_on_iso a hx ha.1 _ _ O ⟨z,ho⟩ hiso)
  have hpull (P : Prime s.X) (hP : s.π P.val ∈ support R.H) : s.B P = 1 := by
    apply tr.floors P
    apply (Index.in_support _).mp
    rw [pull_support_eq R.normal T.reg.normal ⟨1,one_pos,by simpa using R.ample.1⟩
      R.effective hh]
    exact hP
  have hrc : RationalDiv C := ratOfQC ⟨1,one_pos,by simpa using hC.1⟩
  rcases unmarked_over_through_char (s := s) hp input R.b.projective (Resolution.surjective R.b z)
      g.rat hrc (g.adjoint.form T.reg.normal hf T.d.f) T.d rfl R.normal hd' hn u hup hupper
      hpos hδ hC hfrac hret stop with ⟨A,hA⟩ | ⟨A,Q,y,hy,hQ⟩
  · exact (g.no_nef_at_through_char hp input hf T.d R.b T.comm.symm R.normal R.ample hh
      (by unfold v;linarith) hv tr ha hm hJ hfail C A hA).elim
  have hrA : RationalDiv A.T.stage.B := by
    intro P
    obtain ⟨P',_,he',_⟩ := A.prime P
    rw [he']
    exact g.rat P'
  obtain ⟨J',hdata,hpatch,hfl,hanti⟩ := initial_over_through_char hp hzero eqs f hfU hu hdim hi z hzg
    s hpull hred A Q hrA y hQ hy
  exact ⟨_,_,J'.b,_,_,J'.affine,hdata,hpatch,hfl,hanti⟩

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U V W Z : Variety k}
    {π : X.S ⟶ Z.S} {a : Modification X W} {K B H E : Divisor X} {v : ℝ}
variable {p n : ℕ} [CharP k p]
theorem charged_upper_through_char (hp : p.Prime) [Fact (5 < p)] (hd : InRange (p+1) X)
    {C : Divisor X} (heq : QPrincipal (C-H)) (hF : FloorForm a.f B (K+B) E) (n : ℕ) (hn : topologicalKrullDim X.S = n)
    (hf : QFactorial X) (h : Dlt K B) (d : Modification X Z) (b : Modification Z W)
    (he : d.f ≫ b.f = a.f) (hz : IsNormal Z.S)
    {A : Divisor Z} (ha : AmpleCartier b.f A) (hh : PullsTo d A H)
    (hnef : Nef d.f (K+B)) (v : ℝ) (hv : 2*((n:ℝ)-1) ≤ v) :
    Nef a.f (K+B+v • C) := by
  have hx := h.1.2.1.1
  have hr := restrict_basis_pull d hx hz ha.1 hh
  have hF' : FloorForm (d.f ≫ b.f) B (K+B) E := by rw [he]; exact hF
  have hu := graphUpper_through_char hp hd n hn hf d b K B H h hz hnef hr.2.1 A ha hr
    (fun _ hα => hF'.negative hx hf hα.1)
  have rc := realCartierOfFactorial hf
  have hnum := num_of_qprincipal hx hf a.f _ _ heq
  apply (nefCurveCriterion _ a.projective hx _ (rc _)).mpr
  intro T ht
  have ht' : T.Vertical (d.f ≫ b.f) := he.symm ▸ ht
  have hle : 0 ≤ degree T H := by
    rcases graphDegree d b hx hz ha hr T ht' with ⟨_,h0⟩ | hp'
    · exact h0.ge
    · exact zero_le_one.trans hp'
  rw [he] at hu
  have hh' := (nefCurveCriterion _ a.projective hx _ (rc _)).mp hu T ht
  rw [linearDegree hx T _ _ _ (rc _) (rc _)] at hh'
  rw [linearDegree hx T _ _ _ (rc _) (rc _),degree_eq hx (rc _) (rc _) hnum ht]
  exact hh'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hv hle) _)

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session1 Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U W : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {π : X.S ⟶ U.S}
variable {p n : ℕ} [CharP k p]
theorem FloorStart.second_through_char (g : FloorStart a K B H E v)
    (hp : p.Prime) [Fact (5 < p)] (hf : QFactorial X)
    (d : Modification X Z) (e : Modification Z W) (he : d.f ≫ e.f = a.f)
    (hz : IsNormal Z.S) {A : Divisor Z} (ha : AmpleCartier e.f A)
    (hh : PullsTo d A H) (hv : 2*((n:ℝ)-1) ≤ v)
    (t : PointTrace a z K g.G g.C g.E (-H))
    (φ : BirationalContraction π) (d' : Modification φ.Y Z)
    (hφ : φ.a.f ≫ d.f = φ.b.f ≫ d'.f)
    (hd : InRange (p+1) φ.Y) (hn : topologicalKrullDim φ.Y.S = n) (hf' : QFactorial φ.Y)
    {K' B' : Divisor φ.Y} (hb : Dlt K' B')
    (hk : TransformsTo φ K K') (hg : TransformsTo φ g.G B')
    (hneg : Negative φ (K+g.G) (K'+B')) (hnef : Nef d'.f (K'+B')) :
    let b := composeModification d' e
    ∃ C' E' L' : Divisor φ.Y, PointTrace b z K' B' C' E' L' ∧
      TransformsTo φ g.E E' ∧ TransformsTo φ (-H) L' ∧
      Nef b.f (K'+B'+v • C') ∧ 0 ≤ C' ∧
      (∃ r : ℝ, 0 < r ∧ r • C' ≤ Fraction B') ∧
      Restart ⟨φ.Y,b.f,b.projective,hf',K',B',C',hb⟩ v := by
  let b := composeModification d' e
  have hx := g.pair.1.2.1.1
  have hbase : φ.a.f ≫ a.f = φ.b.f ≫ b.f := by
    change _ = φ.b.f ≫ d'.f ≫ e.f
    rw [← he,← Category.assoc,hφ,Category.assoc]
  obtain ⟨H',hh',_,_⟩ := pullbackExists hz φ.normal d' A (realCartier ha.1)
  have hH := equal_pulls_graph φ d d' hφ hx hz (realCartier ha.1) hh hh'
  obtain ⟨C',ht,_⟩ := transformUnique hx φ g.C
  obtain ⟨E',htE,_⟩ := transformUnique hx φ g.E
  have htL : TransformsTo φ (-H) (-H') := by
    intro J P Q hP hQ
    simp only [Finsupp.neg_apply,hH.transform hx J P Q hP hQ]
  have hC := hH.move hx (realCartierOfFactorial hf _) g.scaling ht
  have t' := t.transform φ hx b hbase hk hg ht htE htL
  have heq : QPrincipal (C'-H') := by simpa only [neg_neg] using t'.scaling
  obtain ⟨h₀,hδ⟩ := transform_reserve φ ht hg g.effective g.reserve
  exact ⟨C',E',-H',t',htE,htL,
    charged_upper_through_char hp hd heq (t'.form φ.normal hf') n hn hf' hb d' e rfl hz ha hh' hnef v hv,
    h₀,hδ,g.restart hf φ _ b hbase hf' hb rfl hk hg hneg hC⟩

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
variable {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ} {r : T.F ≃+* W.F}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
set_option maxHeartbeats 5000000 in
theorem FloorStart.refinement_through_char (g : FloorStart a K B H E v)
    (hp : p.Prime) [Fact (5 < p)] (hf : QFactorial X)
    (d : Modification X U) (e : Modification U W) (he : d.f ≫ e.f = a.f)
    {J : Divisor U} (hJ : AmpleCartier e.f J) (hh : PullsTo d J H)
    (hv : 2*((n:ℝ)-1) ≤ v)
    (ht : PointTrace a z K g.G g.C g.E (-H)) (ho : G.OldFloor j a g.G)
    (hsp : FloorSpan a g.G) (hm : MarkOrders M I t f (r.trans a.pull) g.G)
    (D : Divisor X) (A : Discard.History e.f z (p+1) n
      ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩)
    (hn : Nef A.T.stage.π A.T.stage.D)
    (u : V.S ⟶ W.S) [IsOpenImmersion u] (e' : Modification A.B V)
    (he' : A.j ≫ e.f = e'.f ≫ u) (hr : Set.range A.j = e.f ⁻¹' Set.range u)
    {w : V.S} (hw : u w = z) :
    ∃ (a' : Modification A.T.φ.Y V) (C' E' L' : Divisor A.T.φ.Y),
      PointTrace a' w A.T.K A.T.B C' E' L' ∧ G.OldFloor (u ≫ j) a' A.T.B ∧
      FloorSpan a' A.T.B ∧ MarkOrders M I t f ((r.trans (openField u)).trans a'.pull) A.T.B ∧
      Nef a'.f (A.T.K+A.T.B+v • C') ∧ 0 ≤ C' ∧
      (∃ s : ℝ, 0 < s ∧ s • C' ≤ Fraction A.T.B) ∧
      Restart ⟨A.T.φ.Y,a'.f,a'.projective,A.T.fac,A.T.K,A.T.B,C',A.T.pair⟩ v := by
  have := A.openImage
  obtain ⟨i,hi,hik,hiπ,hri,hK,hG⟩ := A.start_open d rfl
  change A.start.K = Open.divisor i K at hK
  change A.start.B = Open.divisor i g.G at hG
  let b := composeModification A.b e'
  have hia : i ≫ a.f = b.f ≫ u := by
    change _ = (A.b.f ≫ e'.f) ≫ u
    rw [← he,← Category.assoc,hiπ,Category.assoc,he',Category.assoc]
  have hir : Set.range i = a.f ⁻¹' Set.range u := by rw [hri,hr,← he];rfl
  have hx := g.pair.1.2.1.1
  have hy := A.start.pair.1.2.1.1
  obtain ⟨g',hg,hc,heG⟩ := g.restrict b i u hik hia hir hy hf A.start.fac
  have ht' : PointTrace b w (Open.divisor i K) g'.G g'.C g'.E (-Open.divisor i H) := by
    rw [hg,hc,heG,show -Open.divisor i H = Open.divisor i (-H) by ext;rfl]
    exact ht.restrict b i u hia hw
  have hJ' := Open.ampleCartier A.j u he' hr hJ
  have hh' : PullsTo A.b (Open.divisor A.j J) (Open.divisor i H) :=
    fun P => Discard.pull_open d A.b A.j i hiπ (hh (Open.prime i P))
  obtain ⟨c,hc'⟩ := A.T.modification A.b A.base_map
  have hφ : A.T.φ.a.f ≫ A.b.f = A.T.φ.b.f ≫ c.f := by
    rw [A.base_map,hc'];exact A.T.φ.overBase
  have hk' : TransformsTo A.T.φ (Open.divisor i K) A.T.K := by
    rw [← hK];exact A.T.canonical
  have hB' : TransformsTo A.T.φ (Open.divisor i g.G) A.T.B := by
    rw [← hG];exact A.T.boundary
  have hb' : TransformsTo A.T.φ g'.G A.T.B := hg.symm ▸ hB'
  have hn' : Negative A.T.φ (Open.divisor i K+g'.G) (A.T.K+A.T.B) := by
    rw [hg,← hK,← hG];exact A.T.comparison
  have hf' : Nef c.f (A.T.K+A.T.B) := by rw [hc'];exact hn
  obtain ⟨C',E',L',ht'',_,_,hn'',hee,hδ,hre⟩ :=
    g'.second_through_char hp A.start.fac A.b e' rfl A.normal hJ' hh' hv ht'
      A.T.φ c hφ A.range A.dim A.T.fac A.T.pair hk' hb' hn' hf'
  let a' := composeModification c e'
  have hdiag : A.T.φ.a.f ≫ b.f = A.T.φ.b.f ≫ a'.f := by
    change _ ≫ A.b.f ≫ e'.f = _ ≫ c.f ≫ e'.f
    rw [← Category.assoc,hφ,Category.assoc]
  have hs := hsp.restrict b i u hik hia hx hy A.start.fac
  exact ⟨a',C',E',L',ht'',(ho.restrict b i u hia).transform A.T.φ a' hdiag hB',
    hs.transform A.T.φ hy a' hdiag A.T.fac hB',
    (hm.restrict_over b i u hia).overBase A.T.φ hy a' hdiag hB',hn'',hee,hδ,hre⟩

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Session3 Session4 Discard
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
    {Ω : Type u} [Field Ω] {χ : T.F → Ω}
variable {s : Stage W}
set_option maxHeartbeats 2400000 in
theorem along_through_char (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z)
    (a : Modification s.X W) (ha : a.f = s.π)
    {E L : Divisor s.X} (ht : PointTrace a z s.K s.B s.C E L)
    (ho : G.OldFloor j a s.B) (hs : FloorSpan a s.B)
    (hm : MarkOrders M I t f ((G.fieldMap.trans (openField j)).trans a.pull) s.B)
    (A : History (𝟙 W.S) z (p+1) n s) :
    ∃ (b : Modification A.T.stage.X A.B) (w : A.B.S) (E' L' : Divisor A.T.stage.X),
      b.f = A.T.stage.π ∧ A.j w = z ∧
      PointTrace b w A.T.stage.K A.T.stage.B A.T.stage.C E' L' ∧
      G.OldFloor (A.j ≫ j) b A.T.stage.B ∧ FloorSpan b A.T.stage.B ∧
      (letI := A.openImage
       MarkOrders M I t f ((G.fieldMap.trans (openField (A.j ≫ j))).trans b.pull) A.T.stage.B) := by
  have := A.openImage
  obtain ⟨w,hw⟩ := A.keeps (show z ∈ (𝟙 W.S) ⁻¹' {z} from rfl)
  obtain ⟨u,i,hu,heu,hi,hπ,_,hk,hb,hc⟩ := A.restricts
  have hik := Shrink.overK heu hπ
  change u ≫ 𝟙 W.S = A.j at heu
  rw [Category.comp_id] at heu
  have he : i ≫ a.f = A.b.f ≫ A.j := by
    rw [ha,A.base_map]
    exact hπ.trans (congrArg (A.start.π ≫ ·) heu)
  have hK : A.start.K = Open.divisor i s.K := by ext P; exact ((Open.proper i).mp hk).2 P
  have hB : A.start.B = Open.divisor i s.B := by ext P; exact ((Open.proper i).mp hb).2 P
  have hC : A.start.C = Open.divisor i s.C := by ext P; exact ((Open.proper i).mp hc).2 P
  have ht' : PointTrace A.b w A.start.K A.start.B A.start.C
      (Open.divisor i E) (Open.divisor i L) := by
    rw [hK,hB,hC]
    exact ht.restrict A.b i A.j he hw
  have ho' : G.OldFloor (A.j ≫ j) A.b A.start.B := by rw [hB];exact ho.restrict A.b i A.j he
  have hx := A.start.pair.1.2.1.1
  have hs' : FloorSpan A.b A.start.B := by
    rw [hB]
    exact hs.restrict A.b i A.j hik he s.pair.1.2.1.1 hx A.start.fac
  have hm' : MarkOrders M I t f
      ((G.fieldMap.trans (openField (A.j ≫ j))).trans A.b.pull) A.start.B := by
    rw [hB,openField_comp]
    exact hm.restrict_over A.b i A.j he
  obtain ⟨b,he'⟩ := A.T.modification A.b A.base_map
  have hπ' : A.T.φ.a.f ≫ A.b.f = A.T.φ.b.f ≫ b.f := by
    rw [A.base_map,he']; exact A.T.φ.overBase
  obtain ⟨E',heE,_⟩ := transformUnique hx A.T.φ (Open.divisor i E)
  obtain ⟨L',heL,_⟩ := transformUnique hx A.T.φ (Open.divisor i L)
  exact ⟨b,w,E',L',he',hw,ht'.transform A.T.φ hx b hπ' A.T.canonical A.T.boundary
    A.T.scaling heE heL,ho'.transform A.T.φ b hπ' A.T.boundary,
    hs'.transform A.T.φ hx b hπ' A.T.fac A.T.boundary,
    hm'.overBase A.T.φ hx b hπ' A.T.boundary⟩

end BCHM.Graphs.Generic.MarkedOpen
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Session3 Session4 Discard
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
    {Ω : Type u} [Field Ω] {χ : T.F → Ω}
variable {s : Stage W} {l : ℕ}
set_option maxHeartbeats 3500000 in
theorem second_through_char (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n) (zero : ZeroFloorInput k (p+1) n)
    (ih : BCHM.Through.{u} p (n-1))
    (r : Z.W.S ⟶ U.S) (hr : r ≫ U.toSpec = Z.W.toSpec) (hx : r Z.x = genericPoint U.S)
    (hu : Regular U) (hl : topologicalKrullDim U.S = l) (hi : LargerBases k n l)
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z) (hjV : Set.range j ⊆ D.V)
    (a : Modification s.X W) (ha : a.f = s.π)
    (hw : IsNormal W.S) (hd : InRange (p+1) s.X) (hn : topologicalKrullDim s.X.S = n)
    {E L : Divisor s.X} (ht : PointTrace a z s.K s.B s.C E L)
    (ho : G.OldFloor j a s.B) (hs : FloorSpan a s.B)
    (hm : MarkOrders M I t f ((G.fieldMap.trans (openField j)).trans a.pull) s.B)
    (v : ℝ) (hv : 0 < v) (hnef : Nef s.π (s.D+v • s.C))
    (hc : 0 ≤ s.C) (hδ : ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
    (hre : Restart s v) : D.Stalled (p+1) M I t f := by
  have hf : ProjectiveOver (𝟙 W.S) := (Modification.identity W).projective
  have hmem : z ∈ Set.range (𝟙 W.S) := ⟨z,rfl⟩
  let g := j ≫ G.b.f ≫ r
  have hg : g ≫ U.toSpec = W.toSpec := by
    unfold g
    rw [Category.assoc,Category.assoc,hr,G.b.projective.2,hj]
  have hzg : g z = genericPoint U.S := by
    simp only [g,Scheme.Hom.comp_apply,hz,D.image,hx]
  have form : FloorForm s.π s.B s.D E := by
    rw [← ha]
    exact ht.form s.pair.1.2.1.1 s.fac
  by_contra bad
  have good (A : History (𝟙 W.S) z (p+1) n s) (F : GraphFailure A.T.stage)
      (hrat : RationalDiv A.T.stage.B) :
      ∃ O : W.S.Opens, z ∈ O ∧ ∀ y : F.T.S, (𝟙 W.S) (A.j (F.q y)) ∈ O →
        ¬FailsAt F.f A.T.stage.K A.T.stage.B y := by
    let badset := {y : F.T.S | FailsAt F.f A.T.stage.K A.T.stage.B y}
    have := A.openImage
    have : IsProper F.q := isProper_of_isProjectiveMorphism _ F.proj.1
    have hoff : ∀ u ∈ F.q '' badset, (𝟙 W.S) (A.j u) ≠ z := by
      rintro _ ⟨y,hy,rfl⟩ heq
      obtain ⟨b,w,E',L',hb,hw,ht',ho',_,hm'⟩ := D.along_through_char hj hz a ha ht ho hs hm A
      obtain ⟨u,hu',hneg,hwall⟩ := F.wall
      obtain ⟨P,hP,hz',hn'⟩ := ht'.at_wall A.T.stage.pair.1.2.1.1 A.T.fac
        (by rw [hb];exact F.extremal.1) hneg hu' hwall
      obtain ⟨O,hO,hclean⟩ := A.clean_at_through_char hp zero g hg hzg hu hl hi hf F hrat y hy heq
      refine bad ⟨A.B,A.j ≫ j,inferInstance,A.T.stage,b,F,
        by rw [Category.assoc,hj,A.overK],?_,hb,A.range,hrat,ho',hm',P,y,O,hP,?_,hn',hy,?_,hO,hclean⟩
      · rintro _ ⟨x,rfl⟩
        exact hjV ⟨_,rfl⟩
      · rw [Scheme.Hom.comp_apply,hz',hw,hz]
      · change A.j (F.q y) = z at heq
        rw [Scheme.Hom.comp_apply,heq,hz]
    obtain ⟨O,hO,hgood⟩ := away_base A.model hf _
      (F.q.isClosedMap _ (failureClosed F.f _ _)) hoff
    exact ⟨O,hO,fun y hy h => hgood _ ⟨y,h,rfl⟩ hy⟩
  obtain ⟨A,hA⟩ := histories_restart_through_char hp a ha hmem hf hw hd hn v hv hnef hc hδ hre ih
    (History.next_given_good_through_char hp input hmem ht.rat ht.rc form good)
  have := A.openImage
  obtain ⟨b,w,E',L',hb,hw',ht',ho',hs',_⟩ := D.along_through_char hj hz a ha ht ho hs hm A
  apply D.no_nef (j := A.j ≫ j) (by rw [Category.assoc,hj,A.overK])
    (by rw [Scheme.Hom.comp_apply,hw',hz]) A.T.stage.pair.1.2.1.1 A.T.fac ht' ho' hs'
  rw [hb]
  exact hA

end BCHM.Graphs.Generic.MarkedOpen
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Session1 Session3 Session4 Discard
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}
    {Ω : Type u} [Field Ω] {χ : T.F → Ω}
theorem first_over_through_char {l : ℕ} {Z : Variety k} (g : FloorStart a K B H E v)
    (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n) (hzero : ZeroFloorInput k (p+1) n)
    (r : W.S ⟶ U.S) (hr : r ≫ U.toSpec = W.toSpec) (hx₀ : r z = genericPoint U.S)
    (hu₀ : Regular U) (hl : topologicalKrullDim U.S = l)
    (hi : LargerBases k n l) (d : Modification X Z) (e : Modification Z W)
    (he : d.f ≫ e.f = a.f) (hz : IsNormal Z.S)
    (hf : QFactorial X) (hd : InRange (p+1) X)
    (hn : topologicalKrullDim X.S = n) (hs : ∀ P : Prime X, 0 < E P → B P = 1)
    (hfloor : ∀ P : Prime X, a.f P.val ∈ closure {z} → B P = 1)
    (L : Divisor Z) (hL : Cartier L) (hpos : 0 ≤ L) (hsupp : BCHM.support L = e.f ⁻¹' closure {z})
    (stop : Discard.FibreTermination e.f z (p+1) n) :
    ∃ (D : Divisor X) (A : Discard.History e.f z (p+1) n
      ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩), Nef A.T.stage.π A.T.stage.D := by
  have hx := g.pair.1.2.1.1
  have ha : AmpleFraction d.f g.G :=
    ⟨g.A,g.positive,graph_ample_over d e hx hf (by rw [he];exact g.ample),g.small⟩
  obtain ⟨D,u,hD,hD',hδ,hu,hupper⟩ := fractional_scaling_start d hx K g.G
    g.pair.1.2.1.2.2 g.rat ha
  let s : Stage Z := ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩
  have hrat : RationalDiv D := Session5.ratOfQC ⟨1,one_pos,by simpa using hD.1⟩
  refine ⟨D,Discard.marked_over_through_char (s := s) hp input hzero r hr hx₀ hu₀ hl hi e.projective
    (Resolution.surjective e z) g.rat hrat (g.form hf hs d.f) d rfl hz hd hn
    u hu hupper hD' hδ hD ha ?_ L hL hpos hsupp stop⟩
  intro P hP
  apply (g.floors P).mpr
  exact hfloor P (by rw [← he,Scheme.Hom.comp_apply]; exact hP)

set_option maxHeartbeats 5000000 in
theorem programs_through_char {l : ℕ} {U₀ : Variety k} (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z) (hjV : Set.range j ⊆ D.V)
    (g : FloorStart a K B H E v) (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n)
    (hzero : ZeroFloorInput k (p+1) n) (ih : BCHM.Through.{u} p (n-1))
    (r : Z.W.S ⟶ U₀.S) (hr : r ≫ U₀.toSpec = Z.W.toSpec) (hx : r Z.x = genericPoint U₀.S)
    (hu₀ : Regular U₀) (hl₀ : topologicalKrullDim U₀.S = l) (hi : LargerBases k n l)
    (d : Modification X U) (e : Modification U W) (he : d.f ≫ e.f = a.f)
    (hu : IsNormal U.S) (hf : QFactorial X) (hd : InRange (p+1) X)
    (hn : topologicalKrullDim X.S = n) (hs : ∀ P : Prime X, 0 < E P → B P = 1)
    (hfloor : ∀ P : Prime X, a.f P.val ∈ closure {z} → B P = 1)
    (L : Divisor U) (hL : AmpleCartier e.f (-L)) (hl : 0 ≤ L)
    (hsupp : BCHM.support L = e.f ⁻¹' closure {z}) (hh : PullsTo d (-L) H)
    (hv : 2*((n:ℝ)-1) ≤ v) (hv' : 0 < v)
    (ht : PointTrace a z K g.G g.C g.E (-H)) (ho : G.OldFloor j a g.G)
    (hsp : FloorSpan a g.G)
    (hm : MarkOrders M I t f ((G.fieldMap.trans (openField j)).trans a.pull) g.G)
    (stop : Discard.FibreTermination e.f z (p+1) n) :
    D.Stalled (p+1) M I t f := by
  have hbase : (j ≫ G.b.f ≫ r) ≫ U₀.toSpec = W.toSpec := by
    rw [Category.assoc,Category.assoc,hr,G.b.projective.2,hj]
  have hpt : (j ≫ G.b.f ≫ r) z = genericPoint U₀.S := by
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hz,D.image,hx]
  have hc : Cartier L := by simpa using Session1.cartier_neg hL.1
  obtain ⟨A,R,hR⟩ := first_over_through_char g hp input hzero _ hbase hpt hu₀ hl₀ hi d e he hu hf hd hn hs
    hfloor L hc hl hsupp stop
  obtain ⟨O,hO⟩ := R.base
  have hzO : z ∈ O := by
    obtain ⟨x,hx⟩ := Resolution.surjective e z
    have h := R.keeps (show x ∈ e.f ⁻¹' ({z} : Set W.S) from hx)
    rw [hO,Set.mem_preimage,hx] at h
    exact h
  obtain ⟨V,i,hi',w,s,hw,hrange,hk,hvN,hvA,hs',him⟩ := D.smaller hj hz O hzO
  obtain ⟨S,b,hnef,hb,hri⟩ := R.refine_base hR i hk hu ⟨w,hw⟩
    (by rw [hO];exact Set.preimage_mono hrange)
  obtain ⟨c,C',E',L',ht',ho',hsp',hm',hu',hC',hδ,hre⟩ :=
    g.refinement_through_char hp hf d e he hL hh hv ht ho hsp hm A S hnef i b hb hri hw
  have hK : (i ≫ j) ≫ G.Z.toSpec = V.toSpec := by rw [Category.assoc,hj,hk]
  have him' : Set.range (i ≫ j) ⊆ D.V := by
    rintro _ ⟨x,rfl⟩
    exact hjV ⟨i x,rfl⟩
  have hw' : (i ≫ j) w = D.z := by rw [Scheme.Hom.comp_apply,hw,hz]
  refine D.second_through_char (s := ⟨S.T.φ.Y,c.f,c.projective,S.T.fac,S.T.K,S.T.B,C',S.T.pair⟩) hp
    input hzero ih r hr hx hu₀ hl₀ hi hK hw' him' c rfl hvN S.range S.dim ht' ho' hsp'
    ?_ v hv' hu' hC' hδ hre
  rw [openField_comp]
  exact hm'

end BCHM.Graphs.Generic.MarkedOpen
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.MarkedOpen
open Comparison Session1 Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {T W X U : Variety k}
    {Z : Chart T} {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F}
    {Ω₀ : Type u} [Field Ω₀] {χ : T.F → Ω₀} {D : MarkedOpen Z G χ} {B : Marks Z} {I : Finset T.F}
    {R : WeightedResolution D B I} {t : ℚ}
    {j : W.S ⟶ G.Z.S} {i : X.S ⟶ R.R.M.S} {a : Modification X W}
variable {p n l₀ : ℕ} [CharP k p] {z : W.S} {U₀ : Variety k}
set_option maxHeartbeats 5000000 in
theorem MarkedBoundary.initiate_through_char (M : MarkedBoundary R t) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ R.R.d.f = a.f ≫ j) (hj : Set.range j ⊆ D.V)
    (hi : i ≫ R.R.M.toSpec = X.toSpec)
    (hr : Set.range i = R.R.d.f ⁻¹' Set.range j) (hx : IsNormal X.S)
    (hjk : j ≫ G.Z.toSpec = W.toSpec) (hjz : j z = D.z) (hw : IsAffine W.S)
    (ht : 0 < t) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n)
    (hzero : ZeroFloorInput k (p+1) n) (ih : BCHM.Through.{u} p (n-1))
    (r₀ : Z.W.S ⟶ U₀.S) (hr₀ : r₀ ≫ U₀.toSpec = Z.W.toSpec) (hx₀ : r₀ Z.x = genericPoint U₀.S)
    (hu₀ : Regular U₀) (hl₀ : topologicalKrullDim U₀.S = l₀) (hlarger : LargerBases k n l₀)
    (hd : InRange (p+1) X) (hn : topologicalKrullDim X.S = n)
    (d : Modification X U) (e : Modification U W) (hde : d.f ≫ e.f = a.f)
    (hu : IsNormal U.S) (L : Divisor U) (hL : AmpleCartier e.f (-L))
    (hl : 0 ≤ L) (hsupp : BCHM.support L = e.f ⁻¹' closure {z})
    (htrim : ∀ P : Prime X, a.f P.val ∈ closure {z} → a.f P.val = z)
    (stop : Discard.FibreTermination e.f z (p+1) n) :
    D.Stalled (p+1) B I t M.g := by
  obtain ⟨hpair,hΩ,hpr,hEff,hFloor,hOrd,hSpan,J,hJ,hJ'⟩ := M.restrict he hj hi hr hx
  have hf := Open.factorial i R.factorial
  obtain ⟨H,hH,hHc⟩ := hL.1.pull hu d
  let v := 2*(n:ℝ)+1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨g⟩ := floor_start hp a hw hf hpair hΩ hpr hEff J hJ hJ' hHc
    (graph_free d e hw hx hu hL hH) v hv.le
  have hfloor (P : Prime X) (h : a.f P.val ∈ closure {z}) : Open.divisor i M.Ω P = 1 := by
    apply (hOrd P).mpr
    rw [htrim P h,hjz]
    exact D.over_higher_codimension
  have hneg : PullsTo d L (-H) := by simpa using pullsSmul d hH (-1)
  have hvertical (P) (h : (-H) P ≠ 0) : a.f P.val = z := by
    have hP := pull_support_subset hu hneg (support_of_coeff h)
    rw [hsupp] at hP
    apply htrim
    rw [← hde]
    exact hP
  have htrace : PointTrace a z (Open.divisor i M.K) g.G g.C g.E (-H) :=
    ⟨g.principal,g.nonneg,fun P => ((g.support P).trans (hFloor P)).trans (g.floors P).symm,
      by simpa using g.scaling,fun P => (hneg P).nonneg hu hl,
      fun P h => ⟨(g.floors P).mpr (hfloor P (subset_closure (hvertical _ h))),hvertical _ h⟩,g.rat,g.rc⟩
  have ho : G.OldFloor j a g.G := fun P => (g.floors P).trans (hOrd P)
  have hs : FloorSpan a g.G := by
    intro D'
    obtain ⟨A,ha,hb⟩ := hSpan D'
    exact ⟨A,ha,fun P hP => (g.floors P).mpr (hb P hP)⟩
  exact D.programs_through_char hjk hjz hj g hp input hzero ih r₀ hr₀ hx₀ hu₀ hl₀ hlarger d e hde hu hf hd hn
    (fun P => (hFloor P).mp) hfloor L hL hl hsupp hH (by unfold v;linarith) hv
    htrace ho hs (M.orders he hj ht hz hm g.base g.floors) stop

set_option maxHeartbeats 5000000 in
theorem MarkedBoundary.failure_through_char (M : MarkedBoundary R t)
    (ht : 0 < t) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (hp : p.Prime) [Fact (5 < p)] (input : GraphWallInput k (p+1) n)
    (hzero : ZeroFloorInput k (p+1) n) (ih : BCHM.Through.{u} p (n-1))
    (r₀ : Z.W.S ⟶ U₀.S) (hr₀ : r₀ ≫ U₀.toSpec = Z.W.toSpec) (hx₀ : r₀ Z.x = genericPoint U₀.S)
    (hu₀ : Regular U₀) (hl₀ : topologicalKrullDim U₀.S = l₀) (hlarger : LargerBases k n l₀)
    (hd : InRange (p+1) Z.Y) (hn : topologicalKrullDim Z.Y.S = n)
    (stop : ∀ {U W : Variety k} (f : U.S ⟶ W.S) (z : W.S), Discard.FibreTermination f z (p+1) n) :
    D.Stalled (p+1) B I t M.g := by
  obtain ⟨V,hzV,hV,hsub,htrim⟩ := M.neighbourhood
  let W := Open.openPart G.Z V ⟨D.z,hzV⟩
  let j : W.S ⟶ G.Z.S := V.ι
  have hjk : j ≫ G.Z.toSpec = W.toSpec := rfl
  let z : W.S := ⟨D.z,hzV⟩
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
      ((ExtraBase.dimension G.Z V ⟨D.z,hzV⟩).trans
        ((dimensionOfModification G.b).trans (dimensionOfModification Z.a).symm))
  let L := Open.divisor l R.H
  have hL : AmpleCartier e.f (-L) := by
    rw [show -L = Open.divisor l (-R.H) by ext;rfl]
    exact Open.ampleCartier l j hel hrl R.ample
  have hs : BCHM.support L = e.f ⁻¹' closure {z} := by
    rw [Open.support_divisor,R.locus]
    ext x
    change (l ≫ R.ρ.f) x ∈ closure {D.z} ↔ e.f x ∈ closure {z}
    rw [hel,Scheme.Hom.comp_apply,← hjz,← specializes_iff_mem_closure,
      ← specializes_iff_mem_closure]
    exact j.isOpenEmbedding.isInducing.specializes_iff
  have hpoint (P : Prime X) (h : a.f P.val ∈ closure {z}) : a.f P.val = z := by
    apply j.isOpenEmbedding.injective
    have h₀ : R.R.d.f (Open.prime i P).val = j (a.f P.val) :=
      congrArg (fun q : X.S ⟶ G.Z.S => q P.val) he
    rw [← h₀,hjz]
    apply htrim
    · rw [h₀]
      exact (a.f P.val).property
    rw [h₀,← hjz]
    exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h).map j.continuous)
  have hj : Set.range j ⊆ D.V := by unfold j;rw [V.range_ι];exact hsub
  exact M.initiate_through_char he hj hik hr hx hjk hjz hV ht hz hm hp input
    hzero ih r₀ hr₀ hx₀ hu₀ hl₀ hlarger ⟨hd.1,dim.trans_lt hd.2⟩ (dim.trans hn) d e rfl hu L hL
    (fun P => R.effective (Open.prime l P)) hs hpoint (stop e.f z)

end BCHM.Graphs.Generic.MarkedOpen
end
