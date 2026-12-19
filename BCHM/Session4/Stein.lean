module

public import BCHM.Session2.ResolutionGraph
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.StructureSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4

private theorem preimageNonempty {S T : Scheme.{u}} (f : S ⟶ T)
    (hs : Function.Surjective f) (V : T.Opens) [h : Nonempty V] : Nonempty (f ⁻¹ᵁ V) := by
  obtain ⟨y,hy⟩ := h.some
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨⟨x,hy⟩⟩

/-- The Stein base is integral and normal because it has the rings of
sections on the inverse images, which are nonempty over nonempty opens. -/
theorem normalTarget {S T : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] [IsNormal S]
    (f : S ⟶ T) (hs : Function.Surjective f) (hi : ∀ V, IsIso (f.app V)) :
    AlgebraicGeometry.IsIntegral T ∧ IsNormal T := by
  have ht : AlgebraicGeometry.IsIntegral T := by
    refine ⟨⟨f (Nonempty.some inferInstance)⟩, fun V hv => ?_⟩
    have := preimageNonempty f hs V
    have := hi V
    let e := (asIso (f.app V)).commRingCatIsoToRingEquiv
    exact e.injective.isDomain e
  refine ⟨ht, (isNormal_iff_forall_affineOpen_normal T).mpr fun V hv => ?_⟩
  let W := f ⁻¹ᵁ V.val
  have : Nonempty W := preimageNonempty f hs V.val
  have : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have := hi V.val
  have := normal_globalSections W.toScheme
  exact IsIntegrallyClosed.of_equiv
    (W.topIso ≪≫ (asIso (f.app V.val)).symm).commRingCatIsoToRingEquiv

variable {k : Type u} [Field k] {X U : Variety k}

theorem stein (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S) (g : Y.S ⟶ U.S),
      Contraction f ∧ ProjectiveOver g ∧ AlgebraicGeometry.IsFinite g ∧ f ≫ g = π := by
  have := isProper_of_isProjectiveMorphism π hπ.1
  have : LocallyOfFiniteType U.toSpec := by
    obtain ⟨n,i,hi,_,he⟩ := U.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
    rw [← he]
    infer_instance
  have hg := isFinite_fromNormalization_of_locallyOfFiniteType π
    (isNagataScheme_of_locallyOfFiniteType_over_field k U.toSpec)
  let f := π.toNormalization
  let g := π.fromNormalization
  have he : f ≫ g = π := Scheme.Hom.toNormalization_fromNormalization π
  have hs : Function.Surjective f := (Stacks.SteinFactorization.surjective_toNormalization π).surj
  have hi (V : π.normalization.Opens) : IsIso (f.app V) := by
    have : IsIso f.c := Stacks.SteinFactorization.isIso_c_toNormalization_of_isProper π
    change IsIso (f.c.app (Opposite.op V))
    infer_instance
  obtain ⟨hint, hnormal⟩ := normalTarget f hs hi
  have : AlgebraicGeometry.IsFinite g := hg
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have hp := Resolution.finiteProjective (X := U) g
  let Y : Variety k := ⟨π.normalization, g ≫ U.toSpec, Resolution.quasiProjective_comp (X := U) g hp⟩
  refine ⟨Y,f,g,⟨⟨IsProjectiveMorphism.of_comp f g (by rw [he]; exact hπ.1), ?_⟩,
    hnormal, hs, hi⟩,⟨hp,rfl⟩,hg,he⟩
  change f ≫ g ≫ U.toSpec = X.toSpec
  rw [← Category.assoc,he,hπ.2]

end BCHM.Session4
end
end
