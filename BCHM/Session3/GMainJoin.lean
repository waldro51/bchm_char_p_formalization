module
public import BCHM.Session3.GMainBaseChange
import BCHM.Session3.GraphSlope
import BCHM.Session3.FlipPositivity
import BCHM.Session3.GMainRestriction
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.ExDimension

/-! Restrict the first comparison to a prescribed open and restart
the program over that open with the original point polarization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L H : Divisor X} {v : ℝ}

theorem PointTrace.restrict (h : PointTrace a z K B C E L)
    (b : Modification Y V) (i : Y.S ⟶ X.S) (j : V.S ⟶ W.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ a.f = b.f ≫ j)
    {w : V.S} (hw : j w = z) :
    PointTrace b w (Open.divisor i K) (Open.divisor i B)
      (Open.divisor i C) (Open.divisor i E) (Open.divisor i L) := by
  refine ⟨?_,fun P => h.effective (Open.prime i P),fun P => h.floor (Open.prime i P),
    ?_,fun P => h.positive (Open.prime i P),?_,fun P => h.rat (Open.prime i P),
    fun P => h.rc (Open.prime i P)⟩
  · rw [show Open.divisor i K + Open.divisor i B - Open.divisor i E =
        Open.divisor i (K+B-E) by ext; rfl]
    exact qprincipal_open i h.adjoint
  · rw [show Open.divisor i C - (-Open.divisor i L) =
        Open.divisor i (C - (-L)) by ext; rfl]
    exact qprincipal_open i h.scaling
  · intro P hP
    obtain ⟨hB,hz⟩ := h.vertical (Open.prime i P) hP
    refine ⟨hB,j.isOpenEmbedding.injective ?_⟩
    change (b.f ≫ j) P.val = _
    rw [← he,hw]
    exact hz

variable {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ} {r : T.F ≃+* W.F}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S}

set_option maxHeartbeats 5000000 in
theorem FloorStart.refinement (g : FloorStart a K B H E v)
    (hp : p.Prime) (hf : QFactorial X)
    (d : Modification X U) (e : Modification U W) (he : d.f ≫ e.f = a.f)
    {J : Divisor U} (hJ : AmpleCartier e.f J) (hh : PullsTo d J H)
    (hv : 2*((n:ℝ)-1) ≤ v)
    (ht : PointTrace a z K g.G g.C g.E (-H)) (ho : G.OldFloor j a g.G)
    (hsp : FloorSpan a g.G) (hm : MarkOrders M I t f (r.trans a.pull) g.G)
    (D : Divisor X) (A : Discard.History e.f z p n
      ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩)
    (len : LengthOn A.T.φ.Y) (hn : Nef A.T.stage.π A.T.stage.D)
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
    g'.second A.start.fac A.b e' rfl A.normal hJ' hh' hv ht'
      A.T.φ c hφ len A.dim A.T.fac A.T.pair hk' hb' hn' hf'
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
