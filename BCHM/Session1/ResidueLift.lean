module

public import BCHM.Session1.KleimanNormalization
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber

/-! A vertical test curve lifts through a base neighbourhood containing
its image. It suffices that the neighbourhood is locally of finite type.
This lets us read Picard divisibility on the curve from a single germ. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Stacks.Picard
universe u
namespace BCHM.Session1.Lattice

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    (hπ : ProjectiveOver π) {C : Curve X} (hv : C.Vertical π)

include hπ hv

theorem vertical_point :
    ∃ y : U.S, IsClosed ({y} : Set U.S) ∧ ∀ t, π (C.f t) = y := by
  have := local_finite_type_base U
  have := local_finite_type_base C.T
  have := LocallyOfFiniteType.jacobsonSpace C.T.toSpec
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set C.T.S))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  change IsClosed ({x} : Set C.T.S) at hx
  let p := pointOfClosedPoint C.T.toSpec x hx ≫ C.f ≫ π
  have e : p ≫ U.toSpec = 𝟙 _ := by
    simp only [p,Category.assoc,hπ.2,C.overK]
    exact pointOfClosedPoint_comp ..
  refine ⟨π (C.f x),?_,fun t => hv t x⟩
  have hp := ((pointEquivClosedPoint U.toSpec) ⟨p,e⟩).property
  change IsClosed ({p (IsLocalRing.closedPoint k)} : Set U.S) at hp
  change IsClosed ({π (C.f (pointOfClosedPoint C.T.toSpec x hx (IsLocalRing.closedPoint k)))} :
    Set U.S) at hp
  exact (congrArg (fun z => IsClosed ({π (C.f z)} : Set U.S))
    (pointOfClosedPoint_apply C.T.toSpec x hx (IsLocalRing.closedPoint k))).mp hp

omit hv in
theorem lift_vertical {y : U.S} (hy : IsClosed ({y} : Set U.S))
    (h : ∀ t, π (C.f t) = y) {V : Scheme.{u}} (v : V ⟶ U.S)
    [LocallyOfFiniteType v] (hv : y ∈ Set.range v) :
    ∃ g : C.T.S ⟶ pullback π v, g ≫ pullback.fst π v = C.f := by
  have := local_finite_type_base U
  have := local_finite_type_base C.T
  have : IsSeparated U.toSpec := by
    obtain ⟨n,i,_,_,he⟩ := U.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [← he]; infer_instance
  have := LocallyOfFiniteType.jacobsonSpace (v ≫ U.toSpec)
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints (Z := v ⁻¹' {y})
    (by obtain ⟨z,rfl⟩ := hv; exact ⟨z,rfl⟩) (hy.preimage v.continuous).isLocallyClosed
  let p := pointOfClosedPoint (v ≫ U.toSpec) z hc
  have he : (C.f ≫ π) ≫ U.toSpec = C.T.toSpec := by rw [Category.assoc,hπ.2,C.overK]
  have : LocallyOfFiniteType ((C.f ≫ π) ≫ U.toSpec) := by rw [he]; infer_instance
  have hw : C.f ≫ π = (C.T.toSpec ≫ p) ≫ v := by
    refine ext_of_apply_eq U.toSpec Set.univ isClosed_univ.isLocallyClosed dense_univ ?_ ?_
    · intro t _ _
      change π (C.f t) = v (p (C.T.toSpec t))
      have hp : p (C.T.toSpec t) = z := pointOfClosedPoint_apply ..
      rw [hp,h]
      exact (show v z = y from hz).symm
    rw [he,Category.assoc,Category.assoc,show p ≫ v ≫ U.toSpec = 𝟙 _ from
      pointOfClosedPoint_comp .., Category.comp_id]
  exact ⟨pullback.lift C.f _ hw,pullback.lift_fst ..⟩

theorem pullback_multiple (L M : ofScheme X.S) (n : ℕ)
    (h : ∀ y : U.S, IsClosed ({y} : Set U.S) →
      ∃ (V : Scheme.{u}) (v : V ⟶ U.S) (_ : LocallyOfFiniteType v), y ∈ Set.range v ∧
        ∃ N : ofScheme (pullback π v), schemePullbackClass (pullback.fst π v) (L - M) = n • N) :
    ∃ N : ofScheme C.T.S, schemePullbackClass C.f L = schemePullbackClass C.f M + n • N := by
  obtain ⟨y,hy,he⟩ := vertical_point hπ hv
  obtain ⟨V,v,hv',hyv,N,hN⟩ := h y hy
  obtain ⟨g,hg⟩ := lift_vertical hπ hy he v hyv
  refine ⟨schemePullbackClass g N,?_⟩
  have eq := congrArg (schemePullbackClassHom g) hN
  rw [map_nsmul] at eq
  change schemePullbackClass g (schemePullbackClass (pullback.fst π v) (L - M)) = _ at eq
  rw [schemePullbackClass_comp,hg] at eq
  apply sub_eq_iff_eq_add'.mp
  exact (map_sub (schemePullbackClassHom C.f) L M).symm.trans eq

end BCHM.Session1.Lattice
end
