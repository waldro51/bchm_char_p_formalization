module

public import BCHM.Session2.ResolutionGraph
public import BCHM.Session2.Sections
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase
import Mathlib.AlgebraicGeometry.Stalk

/-! The normalization of the closure of a field-valued projective point.
The field need not be finite over the base. When the homogeneous ratios
generate the field over the base the generic field marking is an isomorphism. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel

variable {k : Type u} [Field k] {S X T : Variety k} {N : Divisor S} {d : ℕ}

open Resolution Stacks.HProjective

abbrev η (X : Variety k) := X.S.fromSpecStalk (genericPoint X.S)

variable {L : Type u} [Field L] {n : ℕ}

abbrev marked (φ : X.F →+* L) := Spec.map (CommRingCat.ofHom φ) ≫ η X

theorem marked_generic (φ : X.F →+* L) (x : Spec (.of L)) :
    marked (X := X) φ x = genericPoint X.S := by
  unfold marked η
  rw [Scheme.Hom.comp_apply,show Spec.map (CommRingCat.ofHom φ) x =
    IsLocalRing.closedPoint X.S.functionField from
      Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _]
  exact Scheme.fromSpecStalk_closedPoint

private theorem genericLift (f : Spec (.of L) ⟶ X.S)
    (h : f (IsLocalRing.closedPoint L) = genericPoint X.S) :
    ∃ φ : X.F →+* L, marked (X := X) φ = f := by
  have hr : ∃ r : X.S.presheaf.stalk (f (IsLocalRing.closedPoint L)) ⟶ CommRingCat.of L,
      Spec.map r ≫ X.S.fromSpecStalk _ = f :=
    ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩
  rw [h] at hr
  obtain ⟨r,hr⟩ := hr
  exact ⟨r.hom, hr⟩

private theorem projectiveImage (S : Variety k) (f : Spec (.of L) ⟶ projectiveSpaceOver n S.S) :
    ∃ (T : Variety k) (j : T.S ⟶ projectiveSpaceOver n S.S) (φ : T.F →+* L),
      IsNormal T.S ∧ AlgebraicGeometry.IsFinite j ∧
      ProjectiveOver (j ≫ (projectiveSpaceOver n S.S ↘ S.S)) ∧ marked (X := T) φ ≫ j = f := by
  let π := projectiveSpaceOver n S.S ↘ S.S
  have := isProper_projectiveSpaceOver n S.S
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : QuasiCompact f := inferInstance
  have : IrreducibleSpace f.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set f.image)
    rw [← f.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ _).image f.toImage
        f.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral f.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let p := f.imageι ≫ π
  have hp : IsProjectiveMorphism p :=
    IsHProjective.comp_isClosedImmersion f.imageι (isHProjective_over n S.S)
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let Y : Variety k := ⟨f.image,p ≫ S.toSpec,quasiProjective_comp (X := S) p hp⟩
  obtain ⟨T,a,hn,hf⟩ := normalization Y
  obtain ⟨ρ,hρ⟩ := genericLift (X := Y) f.toImage (by
    rw [show IsLocalRing.closedPoint L = genericPoint (Spec (.of L)) from
      Subsingleton.elim (α := PrimeSpectrum L) _ _]
    refine IsGenericPoint.eq ?_ (genericPoint_spec f.image)
    simpa only [Set.image_univ, f.toImage.denseRange.closure_range] using
      (genericPoint_spec (Spec (.of L))).image f.toImage.continuous)
  let φ := ρ.comp a.pull.symm.toRingHom
  have he : marked (X := T) φ ≫ a.f = f.toImage := by
    unfold marked η
    rw [Category.assoc,a.generic,← Category.assoc,← Spec.map_comp]
    have h : CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom φ = CommRingCat.ofHom ρ :=
      CommRingCat.hom_ext (RingHom.ext fun t => congrArg ρ (a.pull.symm_apply_apply t))
    rw [h]
    exact hρ
  refine ⟨T, a.f ≫ f.imageι, φ, hn, inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    exact ⟨IsProjectiveMorphism.comp a.projective.1 hp,by rw [Category.assoc];exact a.projective.2⟩
  rw [← Category.assoc,he,f.toImage_imageι]

private theorem scalar (π : T.S ⟶ S.S) (φ : T.F →+* L) (α : S.F →+* L)
    (h : marked (X := T) φ ≫ π = marked (X := S) α) :
    ∃ ι : S.F →+* T.F, π (genericPoint T.S) = genericPoint S.S ∧
      (∀ f, RestrictsFunction π f (ι f)) ∧ φ.comp ι = α := by
  have hd : π (genericPoint T.S) = genericPoint S.S := by
    have e := congrArg (fun g : Spec (.of L) ⟶ S.S => g (IsLocalRing.closedPoint L)) h
    change (marked (X := T) φ ≫ π) _ = _ at e
    erw [Scheme.Hom.comp_apply,marked_generic,marked_generic] at e
    exact e
  obtain ⟨ι,hι⟩ := genericLift (X := S) (L := T.F) (η T ≫ π)
    (by erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint];exact hd)
  refine ⟨ι,hd,?_,?_⟩
  · have hh : π.stalkMap (genericPoint T.S) =
        S.S.presheaf.stalkSpecializes (specializes_of_eq hd.symm) ≫ CommRingCat.ofHom ι := by
      apply Spec.map_injective
      erw [← cancel_mono (S.S.fromSpecStalk (π (genericPoint T.S))),
        Scheme.SpecMap_stalkMap_fromSpecStalk, ← hι, Spec.map_comp, Category.assoc]
      exact congrArg (Spec.map (CommRingCat.ofHom ι) ≫ ·)
        (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hd.symm)).symm
    intro f
    obtain ⟨b,hb⟩ : ∃ b : S.S.presheaf.stalk (π (genericPoint T.S)),
        algebraMap _ S.S.functionField b = f := by
      rw [hd]
      refine ⟨f, ?_⟩
      change S.S.presheaf.stalkSpecializes (specializes_refl (genericPoint S.S)) f = f
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    exact ⟨b,hb,by rw [hh,← hb];rfl⟩
  · have eh : CommRingCat.ofHom ι ≫ CommRingCat.ofHom φ = CommRingCat.ofHom α := by
      apply Spec.map_injective
      apply (cancel_mono (η S)).mp
      rw [Spec.map_comp,Category.assoc,show Spec.map (CommRingCat.ofHom ι) ≫ η S =
        η T ≫ π from hι,← Category.assoc]
      exact h
    exact congrArg CommRingCat.Hom.hom eh

open Stacks.AlgebraicGeometry.ProjectiveSpaceCharts Stacks.SectionsToProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

theorem image (S : Variety k) (α : S.F →+* L)
    (t : Fin (n+1) → Γ(Spec (.of L), ⊤)) (ht : Ideal.span (Set.range t) = ⊤) :
    ∃ (T : Variety k) (π : T.S ⟶ S.S) (ι : S.F →+* T.F)
      (g : T.S ⟶ projectiveSpaceAtUniverse.{u} n) (φ : T.F →+* L),
      IsNormal T.S ∧ ProjectiveOver π ∧ π (genericPoint T.S) = genericPoint S.S ∧
      (∀ f, RestrictsFunction π f (ι f)) ∧ φ.comp ι = α ∧
      marked (X := T) φ ≫ g = toProjectiveSpaceAtUniverse t ht ∧
      ∀ i : Fin (n+1), ∀ V : S.S.affineOpens,
        IsAffineOpen ((g ⁻¹ᵁ Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i)) ⊓ π ⁻¹ᵁ V.val) := by
  let f := toProjectiveSpaceOver t ht (marked (X := S) α)
  obtain ⟨T,j,φ,hn,hj,hp,hf⟩ := projectiveImage S f
  let p := projectiveSpaceOver n S.S ↘ S.S
  let π := j ≫ p
  let g := j ≫ projectiveSpaceOver.toIntegralAtUniverse n S.S
  obtain ⟨ι,hd,hi,he⟩ := scalar (T := T) (S := S) π φ α (by
    unfold π
    rw [← Category.assoc,hf]
    exact toProjectiveSpaceOver_fst _ _ _)
  refine ⟨T,π,ι,g,φ,hn,hp,hd,hi,he,?_,fun i V => ?_⟩
  · unfold g
    rw [← Category.assoc,hf]
    exact toProjectiveSpaceOver_snd _ _ _
  have := isAffineHom_coordChart_structureMorphism n S.S i
  have ha := (V.property.preimage ((coordChart n S.S i).ι ≫ p)).image_of_isOpenImmersion
    (coordChart n S.S i).ι
  rw [Scheme.Hom.comp_preimage,Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at ha
  exact ha.preimage j

end BCHM.Comparison.BundleModel
end
