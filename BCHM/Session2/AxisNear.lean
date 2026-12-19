module

public import BCHM.Session2.WallRecords
import BCHM.Session2.FloorPrime
import BCHM.Session2.LocalOrders
import BCHM.Session2.WallFirst
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Regularity along the generic points of pairwise intersections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {m : ℕ} {F : Fan m} {C : Crossing D} {R U : FanModel F W} {p : Modification R.Y X}
  {L : Divisor U.Y}

theorem aboveCut (hc : Retained C) {v : X.S} (h : D.f.f v ⤳ D.f.f C.x) : v ⤳ C.x := by
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  have hi : D.f.f C.x ∈ D.f.f '' closure ({v} : Set X.S) := by
    rw [← D.f.f.isClosedMap.closure_image_eq_of_continuous D.f.f.continuous,Set.image_singleton]
    exact h.mem_closure
  obtain ⟨w,hw,he⟩ := hi
  rw [FloorInput.smallInjective D _ w (le_of_eq hc) he.symm]
  exact specializes_iff_mem_closure.mpr hw

theorem regularity (hc : Retained C) (hy : IsNormal U.Y.S)
    (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
    {y : U.Y.S} (he : U.f.f y = D.f.f C.x) {f : X.F} (hr : Reg C.x f) :
    y ∉ support L ∧ Reg y (image U D f) := by
  have center {P : Prime R.Y} {Q : Prime U.Y} (h : Match R U P Q) (hQ : Q.val ⤳ y) :
      p.f P.val ⤳ C.x := by
    apply aboveCut hc
    rw [← Scheme.Hom.comp_apply,a.comm,h.center,← he]
    exact hQ.map U.f.f.continuous
  constructor
  · intro hy
    obtain ⟨Q,hQ,hQ'⟩ := Set.mem_iUnion₂.mp hy
    apply Finsupp.mem_support_iff.mp hQ
    obtain ⟨P,h⟩ := tr.back Q
    by_cases hp : P ∈ Set.range R.E
    · obtain ⟨j,rfl⟩ := hp
      rw [← (h.labels j).mp rfl]
      exact hl.zero a tr _
    obtain ⟨V,hv,_,he,ho⟩ := a.outside _ hp
    rw [hl.off a h hp hv ho]
    exact avoidsAt C.avoids.1 (he ▸ center h (specializes_iff_mem_closure.mpr hQ'))
  obtain ⟨r,hr⟩ := hr
  apply regOfLocal hy
  refine .inr fun Q hQ => ?_
  obtain ⟨P,h⟩ := tr.back Q
  rw [Finsupp.zero_apply,add_zero,h.orderImage a,← hr]
  exact p.pull_germ_nonneg P (center h hQ) r

theorem cover (U : FanModel F W) (x : U.Y.S) (hx : x ∈ support U.total) :
    ∃ i : Fin m, (U.E i.castSucc).val ⤳ x := by
  obtain ⟨P,hP,hx'⟩ := Set.mem_iUnion₂.mp hx
  by_contra h
  apply Finsupp.mem_support_iff.mp hP
  rw [FanModel.total,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  induction j using Fin.lastCases with
  | last => simp [F.last]
  | cast i =>
    have hne : U.E i.castSucc ≠ P := by
      rintro rfl
      exact h ⟨i,specializes_iff_mem_closure.mpr hx'⟩
    simp [Prime.divisor,hne]

end BCHM.Comparison.Axis
end
