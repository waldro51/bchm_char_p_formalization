module
public import BCHM.Types.Induction
public import BCHM.Session3.GenericInitiate
public import BCHM.Session3.GenericStalledPatch
public import BCHM.Session3.GenericTerminal
public import BCHM.Session3.GenericTreePoints
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.GMainRemembered
import BCHM.Session3.CoordinateConstruction
import BCHM.Session3.ValTransfer
import BCHM.Session3.GraphAvoid
import BCHM.Session3.GraphPrepare
import BCHM.Session3.OpenDiscrepancy
import BCHM.Session4.ExDimension

/-! A successor in the tree over a smooth base. Characters may acquire
new residue fields. Their contractions agree by closedness inside the
generic fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Comparison Session1 Session3 Session4 Session3.Zero
variable {k : Type u} [Field k] [IsAlgClosed k] {T U : Variety k}
    {p n b : ℕ} [CharP k p]

private theorem positive_min {Y Z : Chart T} (h : ∀ f ∈ Z.m, f ≠ 0 → 0 < Y.v f)
    {I : Finset T.F} (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m) :
    0 < idealOrder I Y.v := by
  obtain ⟨u,hu,hmin⟩ := I.exists_min_image Y.v hi
  have h₀ : u ≠ 0 := fun e => hz (e ▸ hu)
  refine (h u (hm hu) h₀).trans_le (le_csInf ⟨_,u,hu,h₀,rfl⟩ ?_)
  rintro _ ⟨g,hg,_,rfl⟩
  exact hmin g hg


set_option maxHeartbeats 5000000 in
theorem step (hp : p.Prime) (hd : InRange p T) (hn : topologicalKrullDim T.S = n)
    (ih : BCHM.Through.{u} p (n-1)) (R : ReductionData k p n)
    (A : Subring T.F) [IsAffine U.S] (hu : Regular U)
    (hb : topologicalKrullDim U.S = b) (large : LargerBases k n b) :
    Step (LiveOver U A) := by
  rintro Z ⟨_,⟨H⟩⟩ F hF B I hi hz hm t ht h
  have hd' : InRange p Z.Y := ⟨hd.1,(chart_dim hp hd Z.base).trans_lt hd.2⟩
  have d := Reduction.negative_data hp hd' Z.data
  have hneg := Z.data.2.2.2.2.2.2.2.2.1
  have desc := R.pencil.descend ((chart_dim hp hd Z.base).trans hn) d Z.S (by simp [Prime.divisor,Z.data.2.2.2.1]) hneg
  have hF' : (F.image Z.ι : Set Z.Y.F) ⊆ Complement Z.a Z.D := by
    intro g hg
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hg
    exact hF hu
  obtain ⟨J,hJ,hJ',⟨E⟩⟩ := slope_equations hp Z.affine Z.data Z.image desc _ hF'
  obtain ⟨G⟩ := coordinate_graph Z.affine Z.a d.contraction Z.D J hJ'
  obtain ⟨D⟩ := marked_open (Z := Z) G H.bad H.mark
  obtain ⟨P⟩ := D.weighted_resolution B hp hi hz hm
  obtain ⟨N⟩ := P.charged_boundary hp ht h hz
  have dim := (chart_dim hp hd Z.base).trans hn
  have fail := N.failure ht hz hm hp R.wall R.zero ih H.g H.overK H.generic hu hb large hd' dim R.stop
  have hw := (dimensionOfModification Z.a).symm.trans dim
  have red : Reduction.Input k p (topologicalKrullDim Z.W.S) := by rw [hw];exact R.pencil
  obtain ⟨X,W,a,K,B₀,S,⟨L,hL⟩,data,ha,hS,hanti⟩ :=
    MarkedOpen.Stalled.initial D fail H.g H.generic E
  obtain ⟨X',W',a',K',B',S',⟨L',hL'⟩,data',ha',hs',hneg',hone⟩ :=
    MarkedPatch.to_single hp red _ L data ha hL hS hanti le_rfl
  obtain ⟨Y,hY,⟨saved⟩,V,hV,hreg,hC⟩ :=
    L'.localized H R hp hd hu (chart_dim hp hd) hn hb large hL' data' ha' hs' hneg' hone desc
  have hcut : ∃ s ∈ Z.C, s ≠ 0 ∧ s ∈ Y.A ∧ s⁻¹ ∈ Y.A ∧ Y.C = Invert Z.C s := by
    change ∃ s ∈ Z.C, s ≠ 0 ∧ s ∈ Y.base.A ∧ s⁻¹ ∈ Y.base.A ∧ Y.base.C = Invert Z.C s
    rw [hV]
    exact CoordinateGraph.MarkedOpen.inverse_on_reindex (Z := Z.base) V hC
  have haY : Z.A ⊆ Y.A := saved.old_ring
  have hpY : ∀ g ∈ Z.m, g ≠ 0 → 0 < Y.v g := saved.positive
  have hmY : Z.m = Z.A ∩ Y.m := by
    obtain ⟨s,hs,hs0,_,_,he⟩ := hcut
    obtain ⟨H'⟩ := hY.2
    exact H.contracts H' hp hd' hu dim hb large hs hs0 he haY fun g hg =>
      Y.mem_of_positive (haY hg.1) (hpY g hg)
  have := Open.dominant saved.i
  have hbar := transfer_bare hp Z.base Y.base (Resolution.compose G.b saved.d)
    saved.normal saved.i saved.hi saved.field saved.ordinary
    (fun Q => G.not_pole Z.data.2.2.2.2.2.2.1.2.1 saved.d _ (saved.clear Q.val))
  obtain ⟨hv,hq,_⟩ := fixedDiscrepancy hp Y.base
  refine ⟨Y,hY,⟨haY,hmY,hcut,hpY,hbar⟩,
    MarkOrders.pair (Z := Z.base) (Y := Y.base) saved.orders saved.dlt saved.one saved.unique hi hq,
    ?_,positive_min (Z := Z) (Y := Y) hpY hi hz hm,h _ (hbar.1 _ hv) _ (hbar.2 _ _ hq)⟩
  intro g hg
  change g ∈ Y.base.A
  rw [hV]
  exact hreg (hJ (Finset.mem_image_of_mem Z.ι hg))

end BCHM.Graphs.Generic
end
