module
public import BCHM.Session3.GMainObstruction
public import BCHM.Session3.GMainPencilOrders
import BCHM.Session4.DirReplaced
import BCHM.Session4.ExDimension
import BCHM.DirectedSteps
import BCHM.Session3.GraphContract
import BCHM.Session3.GMainEndpoint
import BCHM.Session2.ResolutionProduct

/-! The second program can end only at a failed small contraction
with a negatively intersected floor over the specified point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session3 Session4
variable {k : Type u} [Field k] {X Y W V T : Variety k}
    {a : Modification X W} {z : W.S} {K B C E L : Divisor X}
    {Z : Chart T} {M : Marks Z} {I : Finset T.F}
    {n : ℕ} {g : Fin n → T.F} {t : ℚ} {e : T.F ≃+* W.F}

theorem MarkOrders.overBase (h : MarkOrders M I t g (e.trans a.pull) B)
    {π : X.S ⟶ V.S} (φ : BirationalContraction π) (hx : IsNormal X.S)
    (b : Modification φ.Y W) (he : φ.a.f ≫ a.f = φ.b.f ≫ b.f)
    {A : Divisor φ.Y} (hb : TransformsTo φ B A) :
    MarkOrders M I t g (e.trans b.pull) A := by
  have eq : ((e.trans a.pull).trans φ.a.pull).trans φ.b.pull.symm = e.trans b.pull := by
    ext f
    refine φ.b.pull.symm_apply_eq.mpr ?_
    exact (a.pull_comp φ.a (Resolution.compose b φ.b) he (e f)).trans
      (b.pull_comp φ.b (Resolution.compose b φ.b) rfl (e f)).symm
  rw [← eq]
  exact h.transform φ hx hb

namespace CoordinateGraph
variable [IsAlgClosed k] {p : ℕ} [CharP k p] {F : Finset Z.Y.F}
    {G : CoordinateGraph Z.a Z.D F} {χ : T.F → k} {j : W.S ⟶ G.Z.S}

theorem MarkedOpen.second_failure (D : G.MarkedOpen χ)
    (hp : p.Prime) (input : GraphWallInput k p (topologicalKrullDim W.S))
    (r : Γ(G.Z.S,D.V)) (hr : D.z ∈ G.Z.S.basicOpen r)
    [IsOpenImmersion j] (hj : j ≫ G.Z.toSpec = W.toSpec)
    (him : Set.range j = (G.Z.S.basicOpen r : Set G.Z.S))
    (hw : IsNormal W.S) (ha : IsAffine W.S) (hf : QFactorial X) (hd : InRange p X)
    (h : Dlt K B) (ht : PointTrace a z K B C E L) (ho : G.OldFloor j a B)
    (hsp : FloorSpan a B) (hm : MarkOrders M I t g (e.trans a.pull) B)
    (v : ℝ) (hv : 0 < v) (hu : Nef a.f (K+B+v • C))
    (hc : 0 ≤ C) (hδ : ∃ t : ℝ, 0 < t ∧ t • C ≤ Fraction B)
    (hre : Restart ⟨X,a.f,a.projective,hf,K,B,C,h⟩ v) :
    ∃ (s : Stage W) (b : Modification s.X W) (f : GraphFailure s), b.f = s.π ∧
      InRange p s.X ∧ RationalDiv s.B ∧ G.OldFloor j b s.B ∧
      MarkOrders M I t g (e.trans b.pull) s.B ∧
      ∃ P : Prime s.X, s.B P = 1 ∧ b.f P.val = z ∧ f.ray P.divisor < 0 := by
  let s : Stage W := ⟨X,a.f,a.projective,hf,K,B,C,h⟩
  have stop (r : Run W) (he : r.s 0 = s) (hle : r.u 0 ≤ v) : ¬∀ i, (r.w i).FloorNegative := by
    intro hn
    have hd' : InRange p (r.s 0).X := by rw [he];exact hd
    have hctl : r.Controlled := by rw [Run.Controlled,he];exact ⟨hc,hδ⟩
    have hr' : Restart (r.s 0) v := by rw [he];exact hre
    exact input.restart r (by rw [he];exact dimensionOfModification a) hd' hctl v hle hr' hn
  obtain ⟨A,hA⟩ := scaled_endpoint s v hv hu stop
  obtain ⟨b,he⟩ := A.modification a rfl
  have he' : A.φ.a.f ≫ a.f = A.φ.b.f ≫ b.f := by rw [he];exact A.φ.overBase
  have hx := h.1.2.1.1
  obtain ⟨E',heE,_⟩ := transformUnique hx A.φ E
  obtain ⟨L',heL,_⟩ := transformUnique hx A.φ L
  have ht' := ht.transform A.φ hx b he' A.canonical A.boundary A.scaling heE heL
  have ho' := ho.transform A.φ b he' A.boundary
  have hs' := hsp.transform A.φ hx b he' A.fac A.boundary
  have hdim : topologicalKrullDim A.φ.Y.S = topologicalKrullDim X.S :=
    (dimensionOfModification A.φ.b).symm.trans (dimensionOfModification A.φ.a)
  have hd' : InRange p A.stage.X := ⟨hd.1,hdim.trans_lt hd.2⟩
  have hn := D.obstruction r hr hj him hw ha A.φ.normal A.fac ht' ho' hs'
  have hform := ht'.form A.φ.normal A.fac
  rw [he] at hn hform
  obtain ⟨f,u,hu,_,_,hneg,hwall⟩ := graph_failure_wall hp input A.stage hd' b he ht'.rat
    ht'.rc hform A.upper A.positive A.nef hA hn
  exact ⟨A.stage,b,f,he,hd',ht'.rat,ho',hm.overBase A.φ hx b he' A.boundary,
    ht'.at_wall A.φ.normal A.fac (by rw [he]; exact f.extremal.1) hneg hu hwall⟩

end CoordinateGraph
end BCHM.Graphs
end
