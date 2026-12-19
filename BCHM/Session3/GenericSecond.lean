module
public import BCHM.Session3.GenericRestart
public import BCHM.Session3.GMainShrink
public import BCHM.Session3.PencilWindow
import BCHM.Session3.GMainHistory
import BCHM.Session3.GMainTransforms
import BCHM.Session3.GMainRestriction
import BCHM.Session3.NegativeOpen
import BCHM.Session3.OpenModel
import BCHM.Session3.LocalFlips
import BCHM.Session3.FlipPositivity
import BCHM.Session4.ExPullback
import BCHM.Session4.ExDimension
import BCHM.Session2.ResolutionProduct

/-! A nef endpoint of the first graph program produces a flip on
the retained open of the old target. -/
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
theorem GraphStart.over_refinement (g : GraphStart b M G H v)
    (hp : p.Prime) (input : GraphWallInput k p n)
    (hf : QFactorial Y)
    (d : Modification Y U) (e : Modification U W) (he : d.f ≫ e.f = b.f)
    {J : Divisor U} (hJ : AmpleCartier e.f J) (hh : PullsTo d J H)
    (hv : 2*((n:ℝ)-1) ≤ v) (hv' : 0 < v)
    (tr : GraphTrace b M g.G g.C H L)
    (D : Divisor Y) (A : Discard.History e.f z p n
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
  have hupper := tr''.upper (input.length A.dim A.range) n A.dim A.T.fac A.T.pair d' e' rfl
    A.normal hJ' hpull (by rw [hd']; exact hn) v hv
  obtain ⟨hc',hδ⟩ := transform_reserve A.T.φ ht hb' g'.effective g'.reserve
  exact graph_second hp (input.atDim ((dimensionOfModification c').symm.trans A.dim))
    a' ha A.range c' A.T.fac A.T.pair tr'' hm hpush v hv' hupper hc' hδ
    (g'.restart A.start.fac A.T.φ _ c' hdiag A.T.fac A.T.pair rfl hk' hb' hn' hC)

set_option maxHeartbeats 5000000 in
theorem GraphStart.no_nef_at (g : GraphStart b M G H v)
    (hp : p.Prime) (input : GraphWallInput k p n)
    (hf : QFactorial Y)
    (d : Modification Y U) (e : Modification U W) (he : d.f ≫ e.f = b.f)
    (hu : IsNormal U.S) {J : Divisor U} (hJ : AmpleCartier e.f J) (hh : PullsTo d J H)
    (hv : 2*((n:ℝ)-1) ≤ v) (hv' : 0 < v)
    (tr : GraphTrace b M g.G g.C H L)
    (ha : NegativeFloor a K S B) (hm : 0 < m) (hpush : PushesTo a (m • S.divisor) L)
    (hz : FailsAt a K (S.divisor+B) z)
    (D : Divisor Y) (A : Discard.History e.f z p n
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
    have restrict (R : Prime X) (hR : Open.prime J'.i P = R) :
        Open.divisor J'.i (m • R.divisor) = m • P.divisor := by
      rw [← hR]
      ext Q
      simp [Prime.divisor,Finsupp.single_apply,(Open.prime J'.i).injective.eq_iff]
    rw [← restrict S hP]
    exact push_over_open hpush J'.b J'.i J'.j J'.comm
  have hflip := g.over_refinement hp input hf d e he hJ hh hv hv' tr D A' hn' J'.j
    e' he' hr' J'.b hneg hm hpush'
  exact hfail ⊤ trivial (flip_on_top J'.b hneg.1 _ _ hflip)

end BCHM.Graphs
end
