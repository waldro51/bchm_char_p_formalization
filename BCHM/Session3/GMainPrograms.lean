module
import BCHM.Session4.ExDimension
public import BCHM.Session3.GMainJoin
import BCHM.Session3.OpenModel
import BCHM.Session3.GMainOpenWall
import BCHM.Session3.OpenDiscrepancy
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport

/-! The two programs on a neighbourhood of the chosen character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Graphs
open Session3 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W V T U : Variety k}
    {a : Modification X W} {z : W.S} {K B E H : Divisor X} {v : ℝ}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {m : ℕ} {f : Fin m → T.F} {t : ℚ}
    {p n : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {j : W.S ⟶ G.Z.S} {χ : T.F → k}

omit [IsAlgClosed k] in
theorem openField_comp {Y : Variety k} (i : V.S ⟶ W.S) (j : W.S ⟶ Y.S)
    [IsOpenImmersion i] [IsOpenImmersion j] :
    openField (i ≫ j) = (openField j).trans (openField i) := by
  have := Open.dominant i
  have := Open.dominant j
  ext f
  change dominantFunctionFieldMap (i ≫ j) f = ((dominantFunctionFieldMap i).comp
    (dominantFunctionFieldMap j)) f
  rw [dominantFunctionFieldMap_comp]

namespace CoordinateGraph

theorem MarkedOpen.smaller (D : G.MarkedOpen χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z)
    (O : W.S.Opens) (ho : z ∈ O) :
    ∃ (V : Variety k) (i : V.S ⟶ W.S) (_ : IsOpenImmersion i)
      (w : V.S) (s : Γ(G.Z.S,D.V)), i w = z ∧ Set.range i ⊆ O ∧
      i ≫ W.toSpec = V.toSpec ∧ IsNormal V.S ∧ IsAffine V.S ∧
      D.z ∈ G.Z.S.basicOpen s ∧ Set.range (i ≫ j) = (G.Z.S.basicOpen s : Set G.Z.S) := by
  let A : G.Z.S.Opens := ⟨j '' (O : Set W.S),j.isOpenEmbedding.isOpenMap _ O.isOpen⟩
  have ha : D.z ∈ A := ⟨z,ho,hz⟩
  obtain ⟨s,hs,hzs⟩ := D.affine.exists_basicOpen_le (V := A) ⟨D.z,ha⟩ D.mem
  let P := G.Z.S.basicOpen s
  let V := Open.openPart G.Z P ⟨D.z,hzs⟩
  have hsub : Set.range P.ι ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,_,he⟩ := hs x.property
    exact ⟨y,he⟩
  let i := IsOpenImmersion.lift j P.ι hsub
  have hi : i ≫ j = P.ι := IsOpenImmersion.lift_fac j P.ι hsub
  have : IsOpenImmersion (i ≫ j) := by rw [hi];infer_instance
  have : IsOpenImmersion i := IsOpenImmersion.of_comp i j
  let w : V.S := ⟨D.z,hzs⟩
  refine ⟨V,i,this,w,s,?_,?_,?_,Open.normalOpenPart G.Z G.normal P,
    D.affine.basicOpen s,hzs,?_⟩
  · apply j.isOpenEmbedding.injective
    change (i ≫ j) w = _
    rw [hi,hz]
    rfl
  · rintro _ ⟨x,rfl⟩
    have h : (i ≫ j) x ∈ A := by rw [hi];exact hs x.property
    obtain ⟨y,hy,he⟩ := h
    have hxy : y = i x := j.isOpenEmbedding.injective he
    rwa [← hxy]
  · rw [← hj,← Category.assoc,hi]
  · rw [hi];exact P.range_ι

def MarkedOpen.Stalled (D : G.MarkedOpen χ) (p : ℕ)
    (M : Marks Z) (I : Finset T.F) (t : ℚ) (f : Fin m → T.F) : Prop :=
  ∃ (V : Variety k) (u : V.S ⟶ G.Z.S) (_ : IsOpenImmersion u)
    (s : Stage V) (b : Modification s.X V) (w : GraphFailure s),
    IsNormal V.S ∧ IsAffine V.S ∧ u ≫ G.Z.toSpec = V.toSpec ∧
    Set.range u ⊆ D.V ∧ b.f = s.π ∧ InRange p s.X ∧ RationalDiv s.B ∧
    G.OldFloor u b s.B ∧
    MarkOrders M I t f ((G.fieldMap.trans (openField u)).trans b.pull) s.B ∧
    ∃ P : Prime s.X, s.B P = 1 ∧ u (b.f P.val) = D.z ∧ w.ray P.divisor < 0

set_option maxHeartbeats 5000000 in
theorem MarkedOpen.programs (D : G.MarkedOpen χ) [IsOpenImmersion j]
    (hj : j ≫ G.Z.toSpec = W.toSpec) (hz : j z = D.z) (hjV : Set.range j ⊆ D.V)
    (g : FloorStart a K B H E v) (hp : p.Prime) (input : GraphWallInput k p n)
    (hzero : ZeroFloorInput k p n) (hi : LargerBases k n 0)
    (d : Modification X U) (e : Modification U W) (he : d.f ≫ e.f = a.f)
    (hu : IsNormal U.S) (hf : QFactorial X) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (hs : ∀ P : Prime X, 0 < E P → B P = 1)
    (hfloor : ∀ P : Prime X, a.f P.val = z → B P = 1)
    (L : Divisor U) (hL : AmpleCartier e.f (-L)) (hl : 0 ≤ L)
    (hsupp : BCHM.support L = e.f ⁻¹' {z}) (hh : PullsTo d (-L) H)
    (hv : 2*((n:ℝ)-1) ≤ v) (hv' : 0 < v)
    (ht : PointTrace a z K g.G g.C g.E (-H)) (ho : G.OldFloor j a g.G)
    (hsp : FloorSpan a g.G)
    (hm : MarkOrders M I t f ((G.fieldMap.trans (openField j)).trans a.pull) g.G)
    (stop : Discard.Terminates e.f z p n) :
    D.Stalled p M I t f := by
  have hcl : IsClosed ({z} : Set W.S) := by
    rw [show ({z} : Set W.S) = j ⁻¹' {D.z} by
      ext x; rw [Set.mem_singleton_iff,Set.mem_preimage,Set.mem_singleton_iff,← hz,
        j.isOpenEmbedding.injective.eq_iff]]
    exact D.closed.preimage j.continuous
  have hc : Cartier L := by simpa using Session1.cartier_neg hL.1
  obtain ⟨A,R,hR⟩ := g.first hp input hzero hi d e he hu z hcl hf hd hn hs hfloor
    L hc hl hsupp stop
  obtain ⟨O,hO⟩ := R.base
  have hzO : z ∈ O := by
    obtain ⟨x,hx⟩ := Resolution.surjective e z
    have h := R.keeps (show x ∈ e.f ⁻¹' ({z} : Set W.S) from hx)
    rw [hO,Set.mem_preimage,hx] at h
    exact h
  obtain ⟨V,i,hi',w,s,hw,hr,hk,hvN,hvA,hs',him⟩ := D.smaller hj hz O hzO
  obtain ⟨S,b,hnef,hb,hri⟩ := R.refine_base hR i hk hu ⟨w,hw⟩
    (by rw [hO];exact Set.preimage_mono hr)
  obtain ⟨c,C',E',L',ht',ho',hsp',hm',hu',hC',hδ,hre⟩ :=
    g.refinement hp hf d e he hL hh hv ht ho hsp hm A S (input.length S.dim S.range) hnef i b hb hri hw
  have hK : (i ≫ j) ≫ G.Z.toSpec = V.toSpec := by rw [Category.assoc,hj,hk]
  obtain ⟨S',b',f',he',hd',hrat,ho'',hm'',P,hP,hz',hneg⟩ :=
    D.second_failure hp (input.atDim ((dimensionOfModification c).symm.trans S.dim)) s hs' hK him hvN hvA S.T.fac S.range S.T.pair ht' ho' hsp'
      hm' v hv' hu' hC' hδ hre
  refine ⟨V,i ≫ j,inferInstance,S',b',f',hvN,hvA,hK,?_,he',hd',hrat,ho'',?_,P,hP,?_,hneg⟩
  · rintro _ ⟨x,rfl⟩
    exact hjV ⟨i x,rfl⟩
  · rw [openField_comp]
    exact hm''
  · rw [Scheme.Hom.comp_apply,hz',hw,hz]

end CoordinateGraph
end BCHM.Graphs
end
