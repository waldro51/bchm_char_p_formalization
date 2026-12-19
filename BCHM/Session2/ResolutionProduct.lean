module

public import BCHM.Session2.ResolutionGraph
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

/-! The reduced closure of the generic graph gives a common projective model. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y W T : Variety k}

def compose (a : Modification W X) (b : Modification T W) : Modification T X where
  f := b.f ≫ a.f
  projective := ⟨IsProjectiveMorphism.comp b.projective.1 a.projective.1, by
    rw [Category.assoc, a.projective.2, b.projective.2]⟩
  pull := a.pull.trans b.pull
  generic := by
    rw [← Category.assoc, b.generic, Category.assoc, a.generic, ← Category.assoc,
      ← Spec.map_comp]
    rfl

/-- The inverse field isomorphism defines a lift of the generic point. -/
private def liftGeneric (a : Modification W X) : Spec X.S.functionField ⟶ W.S :=
  Spec.map (CommRingCat.ofHom a.pull.symm.toRingHom) ≫ W.S.fromSpecStalk (genericPoint W.S)

private theorem liftGeneric_comp (a : Modification W X) :
    liftGeneric a ≫ a.f = X.S.fromSpecStalk (genericPoint X.S) := by
  have h : (CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom a.pull.symm.toRingHom) =
      𝟙 X.S.functionField := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => a.pull.symm_apply_apply x
  erw [liftGeneric, Category.assoc, a.generic, ← Category.assoc, ← Spec.map_comp, h,
    Spec.map_id, Category.id_comp]

theorem generic_birational {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B] (j : A ⟶ B)
    (h : j (genericPoint A) = genericPoint B)
    (he : IsIso (j.stalkMap (genericPoint A))) : IsBirational j := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
    exact Set.bijOn_singleton.mpr h
  · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
    subst x
    exact he

private theorem birational_liftGeneric (a : Modification W X) : IsBirational (liftGeneric a) := by
  let i := Spec.map (CommRingCat.ofHom a.pull.symm.toRingHom)
  have : IsIso (CommRingCat.ofHom a.pull.symm.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr a.pull.symm.bijective
  have : IsIso i := by unfold i; infer_instance
  have hi : i (genericPoint (Spec X.S.functionField)) = IsLocalRing.closedPoint W.S.functionField :=
    Subsingleton.elim (α := PrimeSpectrum W.S.functionField) _ _
  apply generic_birational
  · change W.S.fromSpecStalk _ (i _) = _
    rw [hi]
    exact Scheme.fromSpecStalk_closedPoint
  · change IsIso ((i ≫ W.S.fromSpecStalk (genericPoint W.S)).stalkMap _)
    rw [Scheme.Hom.stalkMap_comp]
    have hi' : IsIso ((W.S.fromSpecStalk (genericPoint W.S)).stalkMap
        (i (genericPoint (Spec X.S.functionField)))) := by
      rw [hi]
      exact isIso_stalkMap_fromSpecStalk_closedPoint _ _
    exact IsIso.comp_isIso' hi' inferInstance

/-- A factor of a birational generic section is birational if the section is
dense.  On stalks the composition is an isomorphism and both maps are
injections of fields. -/
theorem birational_of_section {A B C : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral C] (i : A ⟶ B)
    [IsDominant i] (j : B ⟶ C) (h : IsBirational (i ≫ j)) : IsBirational j := by
  have hi : i (genericPoint A) = genericPoint B := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec B)
    simpa only [Set.image_univ, i.denseRange.closure_range] using
      (genericPoint_spec A).image i.continuous
  have hA : genericPoint A ∈ genericPoints A := by rw [genericPoints_eq_singleton]; rfl
  apply generic_birational
  · have hmap := h.bijOn.mapsTo hA
    rwa [genericPoints_eq_singleton, Set.mem_singleton_iff, Scheme.Hom.comp_apply, hi] at hmap
  · have hcomp := h.isIso_stalkMap _ hA
    rw [Scheme.Hom.stalkMap_comp] at hcomp
    have hmono : Function.Injective (i.stalkMap (genericPoint A)).hom := by
      have hf : IsField (B.presheaf.stalk (i (genericPoint A))) := by
        rw [hi]
        exact Field.toIsField B.functionField
      let _ := hf.toField
      exact RingHom.injective _
    have : IsIso (i.stalkMap (genericPoint A)) := by
      refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hmono, fun z => ?_⟩
      obtain ⟨x, hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hcomp).surjective z
      exact ⟨j.stalkMap (i (genericPoint A)) x, hx⟩
    rw [← hi]
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (j.stalkMap (i (genericPoint A)))
      (i.stalkMap (genericPoint A)) inferInstance hcomp

theorem birational (a : Modification W X) : IsBirational a.f := by
  have := (birational_liftGeneric a).isDominant
  apply birational_of_section (liftGeneric a)
  rw [liftGeneric_comp]
  have h : genericPoint (Spec X.S.functionField) = IsLocalRing.closedPoint X.S.functionField :=
    Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _
  apply generic_birational
  · rw [h]
    exact Scheme.fromSpecStalk_closedPoint
  · rw [h]
    exact isIso_stalkMap_fromSpecStalk_closedPoint _ _

private theorem integral_image {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    (i : A ⟶ B) [QuasiCompact i] : AlgebraicGeometry.IsIntegral i.image := by
  have : IrreducibleSpace i.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set i.image)
    rw [← i.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ A).image i.toImage
        i.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem graph (a : Modification W X) (b : Modification Y X) :
    ∃ (U : Variety k) (c : Modification U W) (d : Modification U Y),
      ∃ h : c.f ≫ a.f = d.f ≫ b.f, IsClosedImmersion (pullback.lift c.f d.f h) := by
  let i := pullback.lift (liftGeneric a) (liftGeneric b)
    ((liftGeneric_comp a).trans (liftGeneric_comp b).symm)
  have hfst : IsProjectiveMorphism (pullback.fst a.f b.f) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry b.f a.f) (Iso.refl W.S) (by simp)
      (IsProjectiveMorphism.baseChange b.projective.1 a.f)
  have hsnd' : IsProjectiveMorphism (pullback.snd a.f b.f) :=
    IsProjectiveMorphism.baseChange a.projective.1 b.f
  have := isProper_of_isProjectiveMorphism _ hfst
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst a.f b.f)
  have : QuasiCompact i := inferInstance
  have := integral_image i
  let c := i.imageι ≫ pullback.fst a.f b.f
  let d := i.imageι ≫ pullback.snd a.f b.f
  have hc : IsProjectiveMorphism c :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hfst
  have hd : IsProjectiveMorphism d :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hsnd'
  have := isProper_of_isProjectiveMorphism _ hc
  have := LocallyOfFiniteType.isLocallyNoetherian c
  let U : Variety k := ⟨i.image, c ≫ W.toSpec, quasiProjective_comp (X := W) c hc⟩
  have h : c ≫ a.f = d ≫ b.f := by
    simp only [c, d, Category.assoc, pullback.condition]
  have hd' : d ≫ Y.toSpec = c ≫ W.toSpec := by
    rw [← b.projective.2, ← Category.assoc, ← h, Category.assoc, a.projective.2]
  obtain ⟨c', hc'⟩ := modification_of_birational (T := U) (X := W) c ⟨hc, rfl⟩
    (birational_of_section i.toImage c (by
      rw [show i.toImage ≫ c = liftGeneric a by simp [c, i]]
      exact birational_liftGeneric a))
  obtain ⟨d', hd''⟩ := modification_of_birational (T := U) (X := Y) d ⟨hd, hd'⟩
    (birational_of_section i.toImage d (by
      rw [show i.toImage ≫ d = liftGeneric b by simp [d, i]]
      exact birational_liftGeneric b))
  have h' : c'.f ≫ a.f = d'.f ≫ b.f := by rw [hc', hd'']; exact h
  refine ⟨U, c', d', h', ?_⟩
  have e : pullback.lift c'.f d'.f h' = i.imageι := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, hc']
    · rw [pullback.lift_snd, hd'']
  rw [e]
  infer_instance

end BCHM.Resolution
end
end

