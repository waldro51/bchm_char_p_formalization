module
import BCHM.Session4.ExDimension
public import BCHM.Session3.GraphMissing
import BCHM.Session3.FailedComponent
import BCHM.Session3.ZeroCase
import BCHM.Session4.RealLength
import BCHM.Session4.ExPullback
import BCHM.Numerical
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Remove the zero floor components in a neighbourhood of a failure.
A polarization pulled back from the graph then vanishes as a divisor
on the entire inverse image of that neighbourhood. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4 Session3.Zero
variable {k : Type u} [Field k] [IsAlgClosed k] {X W Z : Variety k}
    {p : ℕ} [CharP k p] {a : Modification X W} {D : Prime W}
    {F : Finset X.F} {R : CoordinateGraph a D F} {s : Stage Z}

/-- The zero-sign two-floor input is used only to choose the open.
It belongs to the comparison step of the dimension induction. -/
def ZeroFloorInput (k : Type u) [Field k] (p : ℕ) (δ : WithBot ℕ∞) : Prop :=
  ∀ (Y T : Variety k), topologicalKrullDim Y.S = δ → InRange p Y → 3 ≤ topologicalKrullDim Y.S →
    ∀ d : Comparison.TwoFloors Y T, RankOne d.f.f →
      d.ρ = 0 → Comparison.OffSecond d → Comparison.HasFlip d

theorem ZeroFloorInput.atDim {δ δ' : WithBot ℕ∞} (h : ZeroFloorInput k p δ)
    (e : δ' = δ) : ZeroFloorInput k p δ' :=
  e.symm ▸ h

theorem GraphFailure.descend_num (f : GraphFailure s) (D : Divisor s.X)
    (hq : QCartier D) (ht : NumEq f.f.f D 0) : Descends f.f.f D := by
  have hx := s.pair.1.2.1.1
  have rc := realCartierOfFactorial s.fac
  obtain ⟨C,hv,hneg,_⟩ := negative_test f.f hx s.fac f.rank
  obtain ⟨t,_,ht'⟩ := f.curves C hv
  have deg (A : Divisor s.X) : degree C A = t * f.ray A := by
    simpa [Curve.cls,rc] using congrFun ht' A
  have hn := hneg _ f.negative
  rw [deg] at hn
  have ht0 : t ≠ 0 := fun he => by simp [he] at hn
  have hz := (degree_eq hx (rc _) (rc _) ht hv).trans (degreeZero hx C)
  exact f.descent D hq ((mul_eq_zero.mp ((deg D).symm.trans hz)).resolve_left ht0)

theorem GraphFailure.anti (f : GraphFailure s) (P : Prime s.X) (h : f.ray P.divisor < 0) :
    Ample f.f.f (-P.divisor) := by
  have hx := s.pair.1.2.1.1
  apply ample_on_ray f.f hx s.fac f.curves
  simpa using (show 0 < f.ray ((-1 : ℝ) • P.divisor) by
    rw [coneSmul hx (realCartierOfFactorial s.fac _) _ f.extremal.1,neg_one_mul]
    exact neg_pos.mpr h)

theorem GraphFailure.clean (hp : p.Prime) (hzero : ZeroFloorInput k p (topologicalKrullDim s.X.S)) (f : GraphFailure s)
    (hd : InRange p s.X) (hr : RationalDiv s.B) :
    ∃ (x : f.T.S) (O : f.T.S.Opens), FailsAt f.f s.K s.B x ∧ x ∈ O ∧
      ∀ (P : Prime s.X), s.B P = 1 → f.ray P.divisor = 0 →
        Disjoint (O : Set f.T.S) (f.f.f '' P.locus) := by
  obtain ⟨x,U,hx,hu,hgood⟩ :=
    failed_component f.f s.K s.B s.fac s.pair hr f.contraction.2.1 f.fails
  obtain ⟨S,hS,hneg⟩ := f.crosses
  have havoid (P : Prime s.X) (hP : s.B P = 1) (hz : f.ray P.divisor = 0) :
      x ∉ f.f.f '' P.locus := by
    intro h
    exact avoid_dimension hp hd f.f s.fac f.small f.contraction f.rank s.K s.B s.pair f.negative
      hr S P hS (f.anti S hneg) hP (trivial_on_ray f.f s.fac f.curves hz) x hx h U hu hgood
      f.descend_num hzero
  let A := s.B.support.filter fun P => s.B P = 1 ∧ f.ray P.divisor = 0
  have : IsProper f.f.f := isProper_of_isProjectiveMorphism _ f.f.projective.1
  let V := ⋃ P ∈ A, f.f.f '' P.locus
  have hv : IsClosed V := isClosed_biUnion_finset fun P _ =>
    f.f.f.isClosedMap _ isClosed_closure
  refine ⟨x,⟨Vᶜ,hv.isOpen_compl⟩,hx,fun hx => ?_,fun P hP hz => Set.disjoint_left.mpr ?_⟩
  · obtain ⟨P,hA,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨_,hP,hz⟩ := Finset.mem_filter.mp hA
    exact havoid P hP hz hx
  · intro y hy h
    exact hy (Set.mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (by rw [hP];exact one_ne_zero),hP,hz⟩,h⟩)

theorem MissingGraph.zero_degree (M : MissingGraph R p) : M.f.ray M.H = 0 := by
  have hx := M.s.pair.1.2.1.1
  have rc := realCartierOfFactorial M.s.fac
  have h (C : Curve M.s.X) (hv : C.Vertical M.s.π) : degree C M.H = degree C 0 := by
    rw [degreeZero hx]
    exact degreePullConstant M.d R.normal hx C (by rw [M.overBase];exact hv)
      (realCartier R.ample.1) M.pull
  rw [cone_eq (rc _) (rc _) h M.f.extremal.1]
  simpa using coneSmul hx (rc (0 : Divisor M.s.X)) 0 M.f.extremal.1

theorem MissingGraph.zero_floor (M : MissingGraph R p)
    (P : Prime M.s.X) (hp : M.H P ≠ 0) : M.f.ray P.divisor = 0 := by
  have hx := M.s.pair.1.2.1.1
  have hform : FloorForm M.s.π M.s.B M.H M.H :=
    ⟨M.effective,M.floor,realCartierOfFactorial M.s.fac _,
      fun C _ => by rw [sub_self,degreeZero hx]⟩
  refine le_antisymm (M.f.nonpos P (M.floor P hp)) (le_of_not_gt fun hn => hp ?_)
  exact hform.vanish hx M.s.fac M.f.extremal.1 M.zero_degree M.f.nonpos hn

theorem MissingGraph.clean (hp : p.Prime) (hz : ZeroFloorInput k p (topologicalKrullDim W.S)) (M : MissingGraph R p) :
    ∃ (x : M.f.T.S) (O : M.f.T.S.Opens), FailsAt M.f.f M.s.K M.s.B x ∧ x ∈ O ∧
      (∀ P : Prime M.s.X, M.f.f.f P.val ∈ O → M.H P = 0) ∧
      ∀ P : Prime M.s.X, M.f.f.f P.val ∈ O → M.s.B P = 1 → Ample M.f.f.f (-P.divisor) := by
  obtain ⟨x,O,hx,ho,hd⟩ := M.f.clean hp (hz.atDim (dimensionOfModification (Resolution.compose R.b M.d))) M.range M.rat
  have neg (P : Prime M.s.X) (hP : M.f.f.f P.val ∈ O) (hb : M.s.B P = 1) :
      M.f.ray P.divisor < 0 := by
    refine lt_of_le_of_ne (M.f.nonpos P hb) fun hz => ?_
    exact Set.disjoint_left.mp (hd P hb hz) hP ⟨P.val,subset_closure rfl,rfl⟩
  exact ⟨x,O,hx,ho,fun P hP => by_contra fun h =>
    (neg P hP (M.floor P h)).ne (M.zero_floor P h),fun P hP hb => M.f.anti P (neg P hP hb)⟩

end BCHM.Graphs
end
