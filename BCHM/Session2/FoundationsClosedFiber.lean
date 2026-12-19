module

public import BCHM.Session2.FoundationsLift
public import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Degree
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.GenericFibre
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-!
# Closed fibres and the normalization of their reduced components
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.HProjective Stacks.AlgebraicGeometry.ComponentDegrees
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

/-- A fibre over a closed point of a variety over an algebraically closed
field, with its scheme structure and its structure map to the ground field. -/
theorem closed_model [IsAlgClosed k] (hp : ProjectiveOver π)
    (y : U.S) (hy : IsClosed ({y} : Set U.S)) :
    ∃ (p : Spec (.of k) ⟶ U.S) (f : π.fiber y ⟶ Spec (.of k)),
      IsPullback (π.fiberι y) f π p ∧ p (IsLocalRing.closedPoint k) = y ∧
      IsHProjective f ∧ IsClosedImmersion (π.fiberι y) ∧ π.fiberι y ≫ X.toSpec = f := by
  obtain ⟨n,i,_,_,hi⟩ := U.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (.of k))
  have : LocallyOfFiniteType U.toSpec := by rw [← hi]; infer_instance
  let p := pointOfClosedPoint U.toSpec y hy
  let j := U.S.fromSpecResidueField y
  let b := j ≫ U.toSpec
  have : IsIso b := by
    unfold b j
    rw [← SpecMap_residueFieldIsoBase_inv U.toSpec y hy]
    infer_instance
  have : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp hy
  let g := π.fiberToSpecResidueField y
  have pb : IsPullback (π.fiberι y) g π j := IsPullback.of_hasPullback _ _
  refine ⟨p,g ≫ b,pb.of_iso (Iso.refl _) (Iso.refl _) (asIso b) (Iso.refl _)
    (by simp) (by simp) (by simp) ?_,pointOfClosedPoint_apply _ _ _ _,
    IsProjectiveMorphism.of_iso (Iso.refl _) (asIso b) (Category.id_comp (g ≫ b))
      (IsProjectiveMorphism.baseChange hp.1 j),?_,?_⟩
  · change j ≫ 𝟙 _ = (j ≫ U.toSpec) ≫ p
    rw [Category.comp_id]
    apply (cancel_epi (Spec.map (residueFieldIsoBase U.toSpec y hy).hom)).mp
    change p = _
    rw [← Category.assoc,← Category.assoc]
    change p = (p ≫ U.toSpec) ≫ p
    rw [show p ≫ U.toSpec = 𝟙 _ from pointOfClosedPoint_comp ..,Category.id_comp]
  · exact MorphismProperty.of_isPullback pb.flip inferInstance
  · unfold b g j
    rw [← hp.2,← Category.assoc,π.fiber_fac y,Category.assoc]

private theorem degree_modification {V W : Variety k} (a : Modification W V)
    [LocallyOfFiniteType a.f] [IsDominant a.f] : degreeOver a.f = 1 := by
  let e := a.f.stalkMap (genericPoint W.S)
  have h := (Resolution.birational a).isIso_stalkMap (genericPoint W.S)
    (by rw [genericPoints_eq_singleton]; exact rfl)
  have hη := apply_genericPoint_eq_genericPoint a.f
  letI := e.hom.toAlgebra
  have : IsField (V.S.presheaf.stalk (a.f (genericPoint W.S))) := by
    rw [hη]
    exact Field.toIsField V.F
  letI := this.toField
  rw [← finrank_stalk_genericPoint_eq_degreeOver a.f hη]
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (ConcreteCategory.bijective_of_isIso e)

/-- Normalize one one-dimensional reduced closed subscheme. Surjectivity
on stalks at the generic point gives the required birationality condition. -/
theorem normalize {V : Variety k} (j : V.S ⟶ X.S) [IsClosedImmersion j]
    (hj : j ≫ X.toSpec = V.toSpec) (hd : topologicalKrullDim V.S = 1)
    (hp : IsHProjective V.toSpec) [IsProper V.toSpec] :
    ∃ A : Curve X, AlgebraicGeometry.IsFinite A.f ∧
      A.f (genericPoint A.T.S) = j (genericPoint V.S) ∧
      (∀ z : A.T.F, ∃ t : X.F, RestrictsFunction A.f t z) ∧
      ∃ (a : A.T.S ⟶ V.S), a ≫ j = A.f ∧
        ∀ (M : V.S.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
          M 1] [IsProper A.T.toSpec],
          @AlgebraicGeometry.curveDegree k _ A.T.S A.T.toSpec _ A.dim.le
            ((Scheme.Modules.pullback a).obj M) 1 (isFiniteLocallyFreeOfRank_pullback a M 1) =
            AlgebraicGeometry.curveDegree k V.toSpec hd.le M 1 := by
  obtain ⟨W,a,hw,hf⟩ := Resolution.normalization V
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := (Resolution.birational a).isDominant
  have hη := apply_genericPoint_eq_genericPoint a.f
  have : Surjective a.f := ⟨Resolution.surjective a⟩
  have hw' : topologicalKrullDim W.S = 1 :=
    (topologicalKrullDim_eq_of_isIntegralHom_of_surjective a.f).trans hd
  have hw'' : IsHProjective W.toSpec := by
    rw [← a.projective.2]; exact IsProjectiveMorphism.comp a.projective.1 hp
  have hnc : ¬ ∃ y : V.S, ∀ x : W.S, a.f.base x = y := by
    rintro ⟨y,hy⟩
    have : Subsingleton V.S := by
      refine ⟨fun z w => ?_⟩
      obtain ⟨s,rfl⟩ := Resolution.surjective a z
      obtain ⟨t,rfl⟩ := Resolution.surjective a w
      exact (hy s).trans (hy t).symm
    exact zero_ne_one (topologicalKrullDim_eq_zero_of_subsingleton.symm.trans hd)
  have hh : ∃ x y, (a.f ≫ j) x ≠ (a.f ≫ j) y := by
    by_contra! hc
    exact hnc ⟨a.f (genericPoint W.S),fun x => j.isClosedEmbedding.injective (hc x _)⟩
  let A : Curve X := ⟨W,hw,hw',hw'',a.f ≫ j,by rw [Category.assoc,hj,a.projective.2],hh⟩
  refine ⟨A,inferInstanceAs (AlgebraicGeometry.IsFinite (a.f ≫ j)),
    congrArg j hη,fun z => ?_,a.f,rfl,fun M _ _ => ?_⟩
  · have hs : Function.Surjective ((a.f ≫ j).stalkMap (genericPoint W.S)) := by
      rw [Scheme.Hom.stalkMap_comp]
      have := (Resolution.birational a).isIso_stalkMap (genericPoint W.S)
        (by rw [genericPoints_eq_singleton]; exact rfl)
      exact (ConcreteCategory.bijective_of_isIso
        (a.f.stalkMap (genericPoint W.S))).surjective.comp
        (j.stalkMap_surjective (a.f (genericPoint W.S)))
    obtain ⟨s,hs'⟩ := hs z
    exact ⟨_,s,rfl,hs'⟩
  · have : IsProper W.toSpec := isProper_of_isProjectiveMorphism _ hw''
    have : IsCurve k W.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk,hw'⟩
    have : IsCurve k V.toSpec := (isCurve_iff _ _).mpr ⟨IsVariety.mk,hd⟩
    have h := curveDegree_pullback_eq_degreeOver_mul k W.toSpec V.toSpec a.f a.projective.2
      hnc M 1
    rw [degree_modification a,Nat.cast_one,one_mul] at h
    exact h

end BCHM.Foundations.FlatFamily
end
