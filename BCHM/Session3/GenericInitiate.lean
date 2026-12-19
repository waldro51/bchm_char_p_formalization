module
public import BCHM.Types.Induction
public import BCHM.Session3.ValMarkedInitiate
public import BCHM.Session3.GenericPrograms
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

/-! Trim the coordinate open by removing proper specializations
among the images of the finitely many components of the charged boundary.
A prime of the resolution whose image is in the closure of the marked
point then maps to that point itself. -/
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

theorem MarkedBoundary.neighbourhood (M : MarkedBoundary R t) :
    ∃ V : G.Z.S.Opens, D.z ∈ V ∧ IsAffineOpen V ∧ V ≤ D.V ∧
      ∀ P : Prime R.R.M, R.R.d.f P.val ∈ V → R.R.d.f P.val ∈ closure {D.z} →
        R.R.d.f P.val = D.z := by
  let F := M.Ω.support.filter fun P => R.R.d.f P.val ∈ closure {D.z} ∧ R.R.d.f P.val ≠ D.z
  let A := ⋃ P ∈ F, closure ({R.R.d.f P.val} : Set G.Z.S)
  have hc : IsClosed A := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hz : D.z ∉ A := by
    intro h
    obtain ⟨P,hP,hy⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hP
    exact h₂ ((specializes_iff_mem_closure.mpr hy).antisymm (specializes_iff_mem_closure.mpr h₁)).eq
  let O : G.Z.S.Opens := D.V ⊓ ⟨Aᶜ,hc.isOpen_compl⟩
  obtain ⟨V,hV,hz',hO⟩ := exists_isAffineOpen_mem_and_subset (show D.z ∈ O from ⟨D.mem,hz⟩)
  refine ⟨V,hz',hV,fun _ h => (hO h).1,fun P hp hP => ?_⟩
  have hΩ : M.Ω P = 1 := (M.old P).mpr (D.higher_of_specialization _ hP)
  by_contra h
  apply (hO hp).2
  exact Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (hΩ.trans_ne one_ne_zero),hP,h⟩,subset_closure rfl⟩

set_option maxHeartbeats 5000000 in
theorem MarkedBoundary.initiate (M : MarkedBoundary R t) [IsOpenImmersion i] [IsOpenImmersion j]
    (he : i ≫ R.R.d.f = a.f ≫ j) (hj : Set.range j ⊆ D.V)
    (hi : i ≫ R.R.M.toSpec = X.toSpec)
    (hr : Set.range i = R.R.d.f ⁻¹' Set.range j) (hx : IsNormal X.S)
    (hjk : j ≫ G.Z.toSpec = W.toSpec) (hjz : j z = D.z) (hw : IsAffine W.S)
    (ht : 0 < t) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (hp : p.Prime) (input : GraphWallInput k p n)
    (hzero : ZeroFloorInput k p n) (ih : BCHM.Through.{u} p (n-1))
    (r₀ : Z.W.S ⟶ U₀.S) (hr₀ : r₀ ≫ U₀.toSpec = Z.W.toSpec) (hx₀ : r₀ Z.x = genericPoint U₀.S)
    (hu₀ : Regular U₀) (hl₀ : topologicalKrullDim U₀.S = l₀) (hlarger : LargerBases k n l₀)
    (hd : InRange p X) (hn : topologicalKrullDim X.S = n)
    (d : Modification X U) (e : Modification U W) (hde : d.f ≫ e.f = a.f)
    (hu : IsNormal U.S) (L : Divisor U) (hL : AmpleCartier e.f (-L))
    (hl : 0 ≤ L) (hsupp : BCHM.support L = e.f ⁻¹' closure {z})
    (htrim : ∀ P : Prime X, a.f P.val ∈ closure {z} → a.f P.val = z)
    (stop : Discard.FibreTermination e.f z p n) :
    D.Stalled p B I t M.g := by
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
  exact D.programs hjk hjz hj g hp input hzero ih r₀ hr₀ hx₀ hu₀ hl₀ hlarger d e hde hu hf hd hn
    (fun P => (hFloor P).mp) hfloor L hL hl hsupp hH (by unfold v;linarith) hv
    htrace ho hs (M.orders he hj ht hz hm g.base g.floors) stop

set_option maxHeartbeats 5000000 in
theorem MarkedBoundary.failure (M : MarkedBoundary R t)
    (ht : 0 < t) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
    (hp : p.Prime) (input : GraphWallInput k p n)
    (hzero : ZeroFloorInput k p n) (ih : BCHM.Through.{u} p (n-1))
    (r₀ : Z.W.S ⟶ U₀.S) (hr₀ : r₀ ≫ U₀.toSpec = Z.W.toSpec) (hx₀ : r₀ Z.x = genericPoint U₀.S)
    (hu₀ : Regular U₀) (hl₀ : topologicalKrullDim U₀.S = l₀) (hlarger : LargerBases k n l₀)
    (hd : InRange p Z.Y) (hn : topologicalKrullDim Z.Y.S = n)
    (stop : ∀ {U W : Variety k} (f : U.S ⟶ W.S) (z : W.S), Discard.FibreTermination f z p n) :
    D.Stalled p B I t M.g := by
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
  exact M.initiate he hj hik hr hx hjk hjz hV ht hz hm hp input
    hzero ih r₀ hr₀ hx₀ hu₀ hl₀ hlarger ⟨hd.1,dim.trans_lt hd.2⟩ (dim.trans hn) d e rfl hu L hL
    (fun P => R.effective (Open.prime l P)) hs hpoint (stop e.f z)

end BCHM.Graphs.Generic.MarkedOpen
end
