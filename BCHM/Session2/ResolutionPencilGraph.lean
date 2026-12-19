module

public import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Common normal graph with prescribed field marking. The two projective
morphisms may have positive relative dimension. Only the birationality
of the correspondence is required. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilGraph
open Resolution
variable {k : Type u} [Field k] {X Y Z W : Variety k}

abbrev generic (X : Variety k) := X.S.fromSpecStalk (genericPoint X.S)

private theorem lift (e : Y.F ≃+* X.F) :
    IsBirational (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ generic Y) := by
  let q : Y.S.functionField ⟶ X.S.functionField := CommRingCat.ofHom e.toRingHom
  let i := Spec.map q
  have : IsIso q :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso i := by unfold i; infer_instance
  have hi : i (genericPoint (Spec X.S.functionField)) = IsLocalRing.closedPoint Y.S.functionField :=
    Subsingleton.elim (α := PrimeSpectrum Y.S.functionField) _ _
  change IsBirational (i ≫ generic Y)
  apply generic_birational
  · change Y.S.fromSpecStalk _ (i (genericPoint (Spec X.S.functionField))) = _
    rw [hi]
    exact Scheme.fromSpecStalk_closedPoint
  · change IsIso ((i ≫ Y.S.fromSpecStalk (genericPoint Y.S)).stalkMap _)
    rw [Scheme.Hom.stalkMap_comp]
    have hi' : IsIso ((Y.S.fromSpecStalk (genericPoint Y.S)).stalkMap
        (i (genericPoint (Spec X.S.functionField)))) := by
      rw [hi]
      exact isIso_stalkMap_fromSpecStalk_closedPoint _ _
    exact IsIso.comp_isIso' hi' inferInstance

private theorem mark (e : Y.F ≃+* X.F) (a : Modification W X) (b : Modification W Y)
    (i : Spec X.S.functionField ⟶ W.S) [IsDominant i]
    (ha : i ≫ a.f = generic X)
    (hb : i ≫ b.f = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ generic Y) (t : Y.F) :
    a.pull (e t) = b.pull t := by
  have hi : i (IsLocalRing.closedPoint X.S.functionField) = genericPoint W.S := by
    rw [show IsLocalRing.closedPoint X.S.functionField = genericPoint (Spec X.S.functionField)
      from Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _]
    refine IsGenericPoint.eq ?_ (genericPoint_spec W.S)
    simpa only [Set.image_univ,i.denseRange.closure_range] using
      (genericPoint_spec (Spec X.S.functionField)).image i.continuous
  have hr : ∃ r : W.S.presheaf.stalk (i (IsLocalRing.closedPoint X.S.functionField)) ⟶
      X.S.functionField, Spec.map r ≫ W.S.fromSpecStalk _ = i :=
    ⟨_,Scheme.Spec_stalkClosedPointTo_fromSpecStalk i⟩
  rw [hi] at hr
  obtain ⟨r,hr⟩ := hr
  have h1 : CommRingCat.ofHom a.pull.toRingHom ≫ r = 𝟙 X.S.functionField := by
    apply Spec.map_injective
    apply (cancel_mono (generic X)).mp
    erw [Spec.map_comp,Category.assoc,Spec.map_id,Category.id_comp,← a.generic,← Category.assoc,hr]
    exact ha
  have h2 : CommRingCat.ofHom b.pull.toRingHom ≫ r = CommRingCat.ofHom e.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (generic Y)).mp
    rw [Spec.map_comp,Category.assoc,← b.generic,← Category.assoc,hr]
    exact hb
  apply r.hom.injective
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) (e t)).trans
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h2) t).symm

theorem common (f : X.S ⟶ Z.S) (g : Y.S ⟶ Z.S)
    (hf : ProjectiveOver f) (hg : ProjectiveOver g)
    (e : Y.F ≃+* X.F)
    (he : generic X ≫ f = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ generic Y ≫ g) :
    ∃ (T : Variety k) (a : Modification T X) (b : Modification T Y),
      IsNormal T.S ∧ a.f ≫ f = b.f ≫ g ∧ ∀ t, a.pull (e t) = b.pull t := by
  let h := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ generic Y
  let i := pullback.lift (generic X) h (show generic X ≫ f = h ≫ g by rw [he];simp [h])
  have hfst : IsProjectiveMorphism (pullback.fst f g) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry g f) (Iso.refl X.S) (by simp)
      (IsProjectiveMorphism.baseChange hg.1 f)
  have hsnd : IsProjectiveMorphism (pullback.snd f g) := IsProjectiveMorphism.baseChange hf.1 g
  have := isProper_of_isProjectiveMorphism _ hfst
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f g)
  have : QuasiCompact i := inferInstance
  have : IrreducibleSpace i.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set i.image)
    rw [← i.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ (Spec X.S.functionField)).image i.toImage
        i.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral i.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let c := i.imageι ≫ pullback.fst f g
  let d := i.imageι ≫ pullback.snd f g
  have hc : IsProjectiveMorphism c :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hfst
  have hd : IsProjectiveMorphism d :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hsnd
  have := isProper_of_isProjectiveMorphism _ hc
  have := LocallyOfFiniteType.isLocallyNoetherian c
  let U : Variety k := ⟨i.image, c ≫ X.toSpec, quasiProjective_comp (X := X) c hc⟩
  have hcd : c ≫ f = d ≫ g := by simp only [c,d,Category.assoc,pullback.condition]
  have hd' : d ≫ Y.toSpec = c ≫ X.toSpec := by
    rw [← hg.2,← Category.assoc,← hcd,Category.assoc,hf.2]
  have hci : i.toImage ≫ c = generic X := by simp [c,i]
  have hdi : i.toImage ≫ d = h := by simp [d,i]
  obtain ⟨a,ha⟩ := modification_of_birational (T := U) (X := X) c ⟨hc,rfl⟩
    (birational_of_section i.toImage c (by
      rw [hci]
      have h := lift (X := X) (Y := X) (RingEquiv.refl _)
      change IsBirational (Spec.map (𝟙 X.S.functionField) ≫ generic X) at h
      simpa using h))
  obtain ⟨b,hb⟩ := modification_of_birational (T := U) (X := Y) d ⟨hd,hd'⟩
    (birational_of_section i.toImage d (by rw [hdi]; exact lift e))
  obtain ⟨T,p,ht,_⟩ := normalization U
  refine ⟨T,compose a p,compose b p,ht,?_,fun t => ?_⟩
  · change (p.f ≫ a.f) ≫ f = (p.f ≫ b.f) ≫ g
    rw [ha,hb,Category.assoc p.f c,Category.assoc p.f d,hcd]
  · exact congrArg p.pull (mark e a b i.toImage (by rw [ha,hci]) (by rw [hb,hdi]) t)

end BCHM.Comparison.PencilGraph
end
end
