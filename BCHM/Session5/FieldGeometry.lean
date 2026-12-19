module

public import BCHM.Types.Quotient
public import BCHM.Session5.Avoid
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
import StacksFrontier.AlgebraicGeometry.Variety.RationalMap.LocalRingDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.HProjectiveProper.Basic
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! Scalar extension for regular varieties and surjective projective maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.ScalarExtension
variable {k : Type u} [Field k] [IsAlgClosed k] (L : Type u) [Field L] [Algebra k L]
variable {X U : Variety k}

theorem quasiProjectivePull {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : Stacks.HProjective.IsHQuasiProjective f) (g : Z ⟶ Y) : Stacks.HProjective.IsHQuasiProjective (pullback.snd f g) := by
  obtain ⟨n,i,hi,hqc,rfl⟩ := hf
  let p := projectiveSpaceOver n Y ↘ Y
  let j := (pullbackRightPullbackFstIso p g i).inv ≫ pullback.snd i (pullback.fst p g)
  have hj : j ≫ pullback.snd p g = pullback.snd (i ≫ p) g :=
    pullbackRightPullbackFstIso_inv_snd_snd p g i
  rw [← hj]
  exact isHQuasiProjective_comp_of_isHProjective j
    (IsProjectiveMorphism.baseChange (isHProjective_over n Y) g) inferInstance

abbrev specMap : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))

def extend (X : Variety k) : Variety L := by
  let f := specMap (k:=k) L
  have := NR.varietyFiniteType X
  have := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X.S X.toSpec
  have := geometricallyReduced_of_isReduced X.toSpec
  have := GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible X.toSpec
  have : IsIntegral (pullback X.toSpec f) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback X.toSpec f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd X.toSpec f)
  exact ⟨_,pullback.snd X.toSpec f,quasiProjectivePull X.toSpec X.quasiProjective f⟩

abbrev proj (X : Variety k) : (extend L X).S ⟶ X.S := pullback.fst X.toSpec (specMap (k:=k) L)

theorem square (X : Variety k) :
    IsPullback (proj L X) (extend L X).toSpec X.toSpec (specMap (k:=k) L) :=
  .of_hasPullback _ _

theorem regularExtend (h : Regular X) : Regular (extend L X) := by
  have := NR.varietyFiniteType X
  have hreg := ((isRegular_tfae X.S).out 1 2 rfl rfl).mpr ⟨inferInstance,h⟩
  have : Smooth (extend L X).toSpec :=
    MorphismProperty.of_isPullback (square L X) (smooth_of_isRegular_over_perfectField X.toSpec hreg)
  exact (((isRegular_tfae (extend L X).S).out 1 2 rfl rfl).mp
    (isRegular_of_smooth_over_field (extend L X).toSpec)).2

theorem dimExtend (X : Variety k) :
    topologicalKrullDim (extend L X).S = topologicalKrullDim X.S := by
  have := NR.varietyFiniteType X
  have := NR.varietyFiniteType (extend L X)
  let y := genericPoint (extend L X).S
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible L _ (extend L X).toSpec y,
    topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k _ X.toSpec (proj L X y)]
  exact topologicalKrullDimAt_baseChange_eq k L X.S X.toSpec y

theorem projectiveExtend (π : X.S ⟶ U.S) (hp : ProjectiveOver π) (hs : Function.Surjective π) :
    ∃ q : (extend L X).S ⟶ (extend L U).S, ProjectiveOver q ∧ Function.Surjective q ∧
      IsPullback (proj L X) q π (proj L U) := by
  have sq : IsPullback (proj L X) (extend L X).toSpec (π ≫ U.toSpec) (specMap (k:=k) L) :=
    by rw [hp.2]; exact square L X
  let q := (square L U).lift (proj L X ≫ π) (extend L X).toSpec (by rw [Category.assoc,sq.w])
  have hq : IsPullback (proj L X) q π (proj L U) := sq.of_bot' (square L U)
  have : Surjective π := ⟨hs⟩
  have : Surjective q := MorphismProperty.of_isPullback hq inferInstance
  exact ⟨q,⟨IsProjectiveMorphism.of_iso hq.isoPullback.symm (Iso.refl _)
    (by simp) (IsProjectiveMorphism.baseChange hp.1 (proj L U)),
    (square L U).lift_snd _ _ _⟩,this.surj,hq⟩

end BCHM.NV.ScalarExtension
end
