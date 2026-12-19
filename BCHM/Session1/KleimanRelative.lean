module

public import BCHM.Session1.KleimanInduction
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.RelativelyAmpleNeighbourhood
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.RestrictBase
import StacksFrontier.AlgebraicGeometry.AmpleBridge.BaseChange
import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.Tactic.Positivity

/-! The relative criterion follows by applying the absolute result
over closed points. Their residue fields are the ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.RelativeAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
  (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S)

include hπ in
theorem closed_projective (y : U.S) (hy : IsClosed ({y} : Set U.S)) :
    IsHProjective (π.fiberι y ≫ X.toSpec) := by
  have := local_finite_type_base U
  let a := U.S.fromSpecResidueField y ≫ U.toSpec
  have : IsIso a := by
    unfold a
    rw [← SpecMap_residueFieldIsoBase_inv U.toSpec y hy]
    infer_instance
  have ha : IsHProjective a :=
    ⟨0,a ≫ (projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,by
      rw [Category.assoc,projectiveSpaceOver.zeroIsoBase_inv_comp_over,Category.comp_id]⟩
  rw [← hπ.2,← Category.assoc,Scheme.Hom.fiber_fac,Category.assoc]
  exact IsProjectiveMorphism.comp (IsProjectiveMorphism.baseChange hπ.1 _) ha

omit [IsAlgClosed k] in
theorem fibre_ample (L : X.S.Modules) [IsInvertibleModule X.S L] (y : U.S)
    (hl : IsRelativelyAmple π L) :
    Stacks.Ample.IsAmple (π.fiber y) (pullbackModule (π.fiberι y) L) := by
  apply (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple
    (π.fiberToSpecResidueField y) _).mp
  exact Stacks.AmpleBridge.isRelativelyAmple_pullbackModule_of_isPullback
    (IsPullback.of_hasPullback π (U.S.fromSpecResidueField y)) L hl

include hπ in
theorem over_closed (L : X.S.Modules) [IsInvertibleModule X.S L]
    (h : ∀ y : U.S, IsClosed ({y} : Set U.S) →
      Stacks.Ample.IsAmple (π.fiber y) (pullbackModule (π.fiberι y) L)) :
    IsRelativelyAmple π L := by
  have := local_finite_type_base U
  have := LocallyOfFiniteType.jacobsonSpace U.toSpec
  have := U.compact
  have : AlgebraicGeometry.IsNoetherian U.S := ⟨⟩
  have := isProper_of_isProjectiveMorphism π hπ.1
  refine Stacks.RelativeAmpleRestrictBase.isRelativelyAmple_of_forall_exists_isRelativelyAmple
    π L inferInstance fun x => ?_
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints (Z := closure ({x} : Set U.S))
    ⟨x,subset_closure (Set.mem_singleton x)⟩ isClosed_closure.isLocallyClosed
  obtain ⟨V,hv,ha⟩ :=
    Stacks.AmpleFibreNeighbourhood.exists_mem_isRelativelyAmple_of_isAmple_fibre π L y (h y hc)
  exact ⟨V,(specializes_iff_mem_closure.mpr hy).mem_open V.isOpen hv,ha⟩

include hπ hx in
theorem relative (D H : Divisor X) (hd : Cartier D) (hh : AmpleCartier π H)
    (ε : ℝ) (hε : 0 < ε)
    (h : ∀ C : Curve X, C.Vertical π → ε * degree C H ≤ degree C D) :
    AmpleCartier π D := by
  have : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
  have : IsInvertibleModule X.S (sheaf hx H) := invertible hx H hh.1
  refine (relatively_ample hx D hπ hd).mp (over_closed π hπ _ fun y hy => ?_)
  have : IsClosedImmersion (U.S.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsClosedImmersion (π.fiberι y) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst π (U.S.fromSpecResidueField y)))
  have hH := fibre_ample π _ y ((relatively_ample hx H hπ hh.1).mpr hh)
  obtain ⟨d,hd'⟩ := exists_nat_gt ε⁻¹
  have hp : 0 < d := Nat.cast_pos (α := ℝ) |>.mp ((inv_pos.mpr hε).trans hd')
  refine on_projective hx _ (closed_projective π hπ y hy) (π.fiberι y) rfl
    ⟨D,hd⟩ ⟨H,hh.1⟩ hH hp ?_ (fun V hn hv _ => absolute V hn hv)
  intro C _ hC
  have he (x : C.T.S) : π (C.f x) = y := by
    have hmem : C.f x ∈ Set.range (π.fiberι y) := by
      obtain ⟨z,hz⟩ := hC x
      exact ⟨z,hz.symm⟩
    rw [Scheme.Hom.range_fiberι] at hmem
    exact hmem
  have hv : C.Vertical π := fun x z => (he x).trans (he z).symm
  obtain ⟨s,hs,ht⟩ := test_degree C hx
  rw [weight_eq hx C hh.1,weight_eq hx C hd]
  apply le_of_mul_le_mul_left _ hs
  change s * (deg C (Stacks.Picard.schemePullbackClass C.f (pic hx ⟨H,hh.1⟩)) : ℝ) ≤
    s * ((d : ℝ) * (deg C (Stacks.Picard.schemePullbackClass C.f (pic hx ⟨D,hd⟩)) : ℝ))
  rw [mul_left_comm s (d : ℝ),← ht ⟨H,hh.1⟩,← ht ⟨D,hd⟩]
  calc
    degree C H ≤ ((d : ℝ)*ε)*degree C H :=
      le_mul_of_one_le_left (ample_degree hx hh hv).le ((inv_lt_iff_one_lt_mul₀ hε).mp hd').le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h C hv) (Nat.cast_nonneg d)

end BCHM.Session1.Kleiman
end
