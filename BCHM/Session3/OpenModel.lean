module

public import BCHM.Session3.SpreadGeometry
public import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

/-! Ordinary restriction of models and projective extension of a
modification defined over an open. The latter keeps all prime divisors
on the given normal source, for testing log discrepancies. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Open
variable {k : Type u} [Field k] {X Y W T B U : Variety k}

-- Restriction of contractions, following the construction for incidence families.
abbrev openPart (X : Variety k) (V : X.S.Opens) (hV : (V : Set X.S).Nonempty) : Variety k := by
  have : Nonempty V := Set.nonempty_coe_sort.mpr hV
  have : AlgebraicGeometry.IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have := LocallyOfFiniteType.isLocallyNoetherian V.ι
  refine ⟨V.toScheme,V.ι ≫ X.toSpec,?_⟩
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have : NoetherianSpace V.toScheme := NoetherianSpace.set (V : Set X.S)
  obtain ⟨n,i,hi,hq,he⟩ := X.quasiProjective
  have : QuasiCompact V.ι := quasiCompact_of_compactSpace _
  exact ⟨n,V.ι ≫ i,inferInstance,inferInstance,
    by rw [Category.assoc,he]⟩

theorem normalOpenPart (X : Variety k) (hx : IsNormal X.S)
    (V : X.S.Opens) : IsNormal V.toScheme := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro y
  let e := (asIso (V.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have : IsDomain (V.toScheme.presheaf.stalk y) :=
    Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, @IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩

theorem contractionOpen {f : T.S ⟶ B.S} (hf : Contraction f)
    (V : B.S.Opens) (hV : (V : Set B.S).Nonempty)
    (ht : ((f ⁻¹ᵁ V) : Set T.S).Nonempty) :
    Contraction (X := openPart T _ ht) (U := openPart B V hV) (f ∣_ V) := by
  refine ⟨⟨?_,?_⟩,normalOpenPart B hf.2.1 V,?_,?_⟩
  · change IsProjectiveMorphism (f ∣_ V)
    exact IsProjectiveMorphism.of_iso (pullbackRestrictIsoRestrict f V) (Iso.refl _)
      (by simp) (IsProjectiveMorphism.baseChange hf.1.1 V.ι)
  · change (f ∣_ V) ≫ V.ι ≫ B.toSpec = (f ⁻¹ᵁ V).ι ≫ T.toSpec
    rw [morphismRestrict_ι_assoc,hf.1.2]
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hf.2.2.1 y
    exact ⟨⟨x,hy⟩,Subtype.ext (morphismRestrict_base_coe f V _)⟩
  · change ∀ W : V.toScheme.Opens, IsIso ((f ∣_ V).app W)
    intro W
    rw [morphismRestrict_app]
    refine IsIso.comp_isIso' (hf.2.2.2 (V.ι ''ᵁ W)) ?_
    exact Functor.map_isIso _ _

theorem openModel (a : Modification W X) (V : X.S.Opens) (hv : (V : Set X.S).Nonempty)
    (hw : ((a.f ⁻¹ᵁ V) : Set W.S).Nonempty) :
    ∃ b : Modification (openPart W _ hw) (openPart X _ hv), b.f = a.f ∣_ V := by
  have hp : IsProjectiveMorphism (a.f ∣_ V) :=
    IsHProjective.comp_isClosedImmersion (pullbackRestrictIsoRestrict a.f V).inv
      (IsProjectiveMorphism.baseChange a.projective.1 V.ι)
  have ho : ProjectiveOver (X := openPart W _ hw) (U := openPart X _ hv) (a.f ∣_ V) :=
    ⟨hp,by
      change (a.f ∣_ V) ≫ V.ι ≫ X.toSpec = (a.f ⁻¹ᵁ V).ι ≫ W.toSpec
      rw [morphismRestrict_ι_assoc,a.projective.2]⟩
  exact Resolution.modification_of_birational _ ho (a.birational.morphismRestrict V)

theorem birational (i : Y.S ⟶ X.S) [IsOpenImmersion i] : IsBirational i := by
  refine ⟨?_,fun _ _ => inferInstance⟩
  rw [genericPoints_eq_singleton,genericPoints_eq_singleton]
  exact Set.bijOn_singleton.mpr (genericPoint_eq_of_isOpenImmersion i)

theorem lift_normalization (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hy : IsNormal Y.S)
    (b : Modification W X) [AlgebraicGeometry.IsFinite b.f] :
    ∃ j : Y.S ⟶ W.S, IsOpenImmersion j ∧ j ≫ b.f = i := by
  let U := i.opensRange
  have : Nonempty U.toScheme := ⟨i.isoOpensRange.hom (genericPoint Y.S)⟩
  have : Nonempty (b.f ⁻¹ᵁ U).toScheme := by
    obtain ⟨w,hw⟩ := Resolution.surjective b (i (genericPoint Y.S))
    exact ⟨⟨w,show b.f w ∈ U from hw.symm ▸ Set.mem_range_self _⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have := isIntegral_of_isOpenImmersion (b.f ⁻¹ᵁ U).ι
  have : IsNormal U.toScheme := by
    apply (isNormal_iff_stalk_normal _).mpr
    intro y
    let e := (asIso (i.isoOpensRange.inv.stalkMap y)).commRingCatIsoToRingEquiv
    have : IsDomain (U.toScheme.presheaf.stalk y) :=
      Function.Injective.isDomain e.symm e.symm.injective
    exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hy.stalk_normal _)⟩
  have : AlgebraicGeometry.IsFinite (b.f ∣_ U) := inferInstance
  have hi := isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (b.birational.morphismRestrict U)
  refine ⟨i.isoOpensRange.hom ≫ inv (b.f ∣_ U) ≫ (b.f ⁻¹ᵁ U).ι,inferInstance,?_⟩
  rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
  exact i.isoOpensRange_hom_ι

theorem extend (i : Y.S ⟶ X.S) [IsOpenImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (a : Modification T Y) (ht : IsNormal T.S) :
    ∃ (W : Variety k) (b : Modification W X) (j : T.S ⟶ W.S),
      IsNormal W.S ∧ IsOpenImmersion j ∧ j ≫ b.f = a.f ≫ i := by
  obtain ⟨n,u,hu,_,eu⟩ := T.quasiProjective
  let p := projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)
  have h : (a.f ≫ i) ≫ X.toSpec = u ≫ p := by
    rw [Category.assoc,hi,a.projective.2]; exact eu.symm
  let r := pullback.lift u (a.f ≫ i) h.symm
  have : IsImmersion r := by
    have : IsImmersion (r ≫ pullback.fst p X.toSpec) := by
      rw [show r ≫ pullback.fst p X.toSpec = u from pullback.lift_fst _ _ _]
      exact hu
    exact IsImmersion.of_comp r (pullback.fst p X.toSpec)
  have : QuasiCompact r := by
    have := T.compact
    have : AlgebraicGeometry.IsNoetherian T.S := {}
    exact quasiCompact_of_compactSpace _
  let q := r.imageι ≫ pullback.snd p X.toSpec
  have hp : IsProjectiveMorphism p := ⟨n,𝟙 _,inferInstance,Category.id_comp _⟩
  have hq : IsProjectiveMorphism q :=
    IsHProjective.comp_isClosedImmersion r.imageι (IsProjectiveMorphism.baseChange hp X.toSpec)
  have := isProper_of_isProjectiveMorphism q hq
  have : IsLocallyNoetherian r.image := LocallyOfFiniteType.isLocallyNoetherian q
  have : IrreducibleSpace r.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set r.image)
    rw [← r.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ T.S).image r.toImage r.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral r.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let Z : Variety k := ⟨r.image,q ≫ X.toSpec,Resolution.quasiProjective_comp (X := X) q hq⟩
  have he : r.toImage ≫ q = a.f ≫ i := by
    unfold q
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact pullback.lift_snd _ _ _
  have hb : IsBirational q := Resolution.birational_of_section r.toImage q
    (by rw [he]; exact a.birational.comp (birational i))
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational (T := Z) (X := X) q ⟨hq,rfl⟩ hb
  obtain ⟨W,b,hw,hb⟩ := Resolution.normalization Z
  have : IsOpenImmersion r.toImage := isOpenImmersion_toImage r (Or.inl inferInstance)
  obtain ⟨j,hj,ej⟩ := lift_normalization (X := Z) r.toImage ht b
  refine ⟨W,Resolution.compose c b,j,hw,hj,?_⟩
  change j ≫ b.f ≫ c.f = _
  rw [← Category.assoc,ej,hc]
  exact he

end BCHM.Session3.Open
end
