module
public import BCHM.Types.Induction
public import BCHM.Session3.GenericStalled
import BCHM.Session3.GMainStart
import BCHM.Session3.GMainDirection
import BCHM.Session3.GraphSlope
import BCHM.Session3.ZeroNeighbourhood
import BCHM.Session3.GStepsUpper
import BCHM.Session3.GMainJoin
import BCHM.Session3.GMainBaseChange
import BCHM.Session3.GMainPrograms
import BCHM.Session5.Vertices
import BCHM.Session4.ExPullback
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! Scale first over the point blowup and then over the original open,
preserving the specified prime throughout both programs. -/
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

theorem first_over {l : ℕ} {Z : Variety k} (g : FloorStart a K B H E v)
    (hp : p.Prime) (input : GraphWallInput k p n) (hzero : ZeroFloorInput k p n)
    (r : W.S ⟶ U.S) (hr : r ≫ U.toSpec = W.toSpec) (hx₀ : r z = genericPoint U.S)
    (hu₀ : Regular U) (hl : topologicalKrullDim U.S = l)
    (hi : LargerBases k n l) (d : Modification X Z) (e : Modification Z W)
    (he : d.f ≫ e.f = a.f) (hz : IsNormal Z.S)
    (hf : QFactorial X) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hs : ∀ P : Prime X, 0 < E P → B P = 1)
    (hfloor : ∀ P : Prime X, a.f P.val ∈ closure {z} → B P = 1)
    (L : Divisor Z) (hL : Cartier L) (hpos : 0 ≤ L) (hsupp : BCHM.support L = e.f ⁻¹' closure {z})
    (stop : Discard.FibreTermination e.f z p n) :
    ∃ (D : Divisor X) (A : Discard.History e.f z p n
      ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩), Nef A.T.stage.π A.T.stage.D := by
  have hx := g.pair.1.2.1.1
  have ha : AmpleFraction d.f g.G :=
    ⟨g.A,g.positive,graph_ample_over d e hx hf (by rw [he];exact g.ample),g.small⟩
  obtain ⟨D,u,hD,hD',hδ,hu,hupper⟩ := fractional_scaling_start d hx K g.G
    g.pair.1.2.1.2.2 g.rat ha
  let s : Stage Z := ⟨X,d.f,d.projective,hf,K,g.G,D,g.pair⟩
  have hrat : RationalDiv D := Session5.ratOfQC ⟨1,one_pos,by simpa using hD.1⟩
  refine ⟨D,Discard.marked_over (s := s) hp input hzero r hr hx₀ hu₀ hl hi e.projective
    (Resolution.surjective e z) g.rat hrat (g.form hf hs d.f) d rfl hz hd hn
    u hu hupper hD' hδ hD ha ?_ L hL hpos hsupp stop⟩
  intro P hP
  apply (g.floors P).mpr
  exact hfloor P (by rw [← he,Scheme.Hom.comp_apply]; exact hP)

set_option maxHeartbeats 5000000 in
theorem programs {l : ℕ} {U₀ : Variety k} (D : MarkedOpen Z G χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z) (hjV : Set.range j ⊆ D.V)
    (g : FloorStart a K B H E v) (hp : p.Prime) (input : GraphWallInput k p n)
    (hzero : ZeroFloorInput k p n) (ih : BCHM.Through.{u} p (n-1))
    (r : Z.W.S ⟶ U₀.S) (hr : r ≫ U₀.toSpec = Z.W.toSpec) (hx : r Z.x = genericPoint U₀.S)
    (hu₀ : Regular U₀) (hl₀ : topologicalKrullDim U₀.S = l) (hi : LargerBases k n l)
    (d : Modification X U) (e : Modification U W) (he : d.f ≫ e.f = a.f)
    (hu : IsNormal U.S) (hf : QFactorial X) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hs : ∀ P : Prime X, 0 < E P → B P = 1)
    (hfloor : ∀ P : Prime X, a.f P.val ∈ closure {z} → B P = 1)
    (L : Divisor U) (hL : AmpleCartier e.f (-L)) (hl : 0 ≤ L)
    (hsupp : BCHM.support L = e.f ⁻¹' closure {z}) (hh : PullsTo d (-L) H)
    (hv : 2*((n:ℝ)-1) ≤ v) (hv' : 0 < v)
    (ht : PointTrace a z K g.G g.C g.E (-H)) (ho : G.OldFloor j a g.G)
    (hsp : FloorSpan a g.G)
    (hm : MarkOrders M I t f ((G.fieldMap.trans (openField j)).trans a.pull) g.G)
    (stop : Discard.FibreTermination e.f z p n) :
    D.Stalled p M I t f := by
  have hbase : (j ≫ G.b.f ≫ r) ≫ U₀.toSpec = W.toSpec := by
    rw [Category.assoc,Category.assoc,hr,G.b.projective.2,hj]
  have hpt : (j ≫ G.b.f ≫ r) z = genericPoint U₀.S := by
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hz,D.image,hx]
  have hc : Cartier L := by simpa using Session1.cartier_neg hL.1
  obtain ⟨A,R,hR⟩ := first_over g hp input hzero _ hbase hpt hu₀ hl₀ hi d e he hu hf hd hn hs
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
    g.refinement hp hf d e he hL hh hv ht ho hsp hm A S (input.length S.dim S.range) hnef i b hb hri hw
  have hK : (i ≫ j) ≫ G.Z.toSpec = V.toSpec := by rw [Category.assoc,hj,hk]
  have him' : Set.range (i ≫ j) ⊆ D.V := by
    rintro _ ⟨x,rfl⟩
    exact hjV ⟨i x,rfl⟩
  have hw' : (i ≫ j) w = D.z := by rw [Scheme.Hom.comp_apply,hw,hz]
  refine D.second (s := ⟨S.T.φ.Y,c.f,c.projective,S.T.fac,S.T.K,S.T.B,C',S.T.pair⟩) hp
    input hzero ih r hr hx hu₀ hl₀ hi hK hw' him' c rfl hvN S.range S.dim ht' ho' hsp'
    ?_ v hv' hu' hC' hδ hre
  rw [openField_comp]
  exact hm'

end BCHM.Graphs.Generic.MarkedOpen
end
