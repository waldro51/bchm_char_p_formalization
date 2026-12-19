module

public import BCHM.Session5.FieldModel
public import BCHM.Session5.ParameterMember

/-! The closure of the compositum point in a product over the parameter space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {T B Y : Variety k}
attribute [local instance] Variety.scalars

theorem pointUniqueField {L : Type u} [Field L] [Algebra k L]
    {a b : T.F →ₐ[k] L} (h : fieldPoint a = fieldPoint b) : a = b := by
  have h' : CommRingCat.ofHom a.toRingHom = CommRingCat.ofHom b.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (T.S.fromSpecStalk (genericPoint T.S))).mp
    exact h
  exact AlgHom.ext fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') t

private theorem pointClosure {L : Type u} [Field L] {D : Scheme.{u}}
    (q : D ⟶ Y.S) (hq : IsProjectiveMorphism q) (b : Spec (.of L) ⟶ D) :
    ∃ (W : Variety k) (i : W.S ⟶ D) (δ : Spec (.of L) ⟶ W.S), IsClosedImmersion i ∧
      ProjectiveOver (i ≫ q) ∧ DenseRange δ ∧ δ ≫ i = b := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range b))
  let i := I.subschemeι
  have hi : Set.range i = closure (Set.range b) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have hir : IsIrreducible (Set.range i) := by
    rw [hi,← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ _).image _ b.continuous.continuousOn).closure
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ hir
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hp := IsHProjective.comp_isClosedImmersion i hq
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ q)
  let W : Variety k := ⟨I.subscheme,(i ≫ q) ≫ Y.toSpec,
    Resolution.quasiProjective_comp (X := Y) (i ≫ q) hp⟩
  obtain ⟨δ,hδ⟩ := factorReduced i b (subset_closure.trans hi.ge)
  refine ⟨W,i,δ,inferInstance,⟨hp,rfl⟩,?_,hδ⟩
  intro w
  rw [i.isClosedEmbedding.isEmbedding.isInducing.closure_eq_preimage_closure_image,← Set.range_comp]
  change i w ∈ closure (Set.range (δ ≫ i))
  rw [hδ,← hi]
  exact Set.mem_range_self _

set_option maxHeartbeats 1200000 in
theorem memberClosure {g : T.S ⟶ B.S} (hg : ProjectiveOver g)
    {d : Y.S ⟶ B.S} (hd : ProjectiveOver d)
    {p : B.F →ₐ[k] T.F} (hp : FieldMap g p) {u : B.F →ₐ[k] Y.F} (hu : FieldMap d u)
    (e : T.F →ₐ[k] Ω) (b : Y.F →ₐ[k] Ω) (he : b.comp u = e.comp p) :
    ∃ (W : Variety k) (i : W.S ⟶ pullback g d) (a : W.F →ₐ[k] Ω)
      (j : T.F →ₐ[k] W.F) (r : Y.F →ₐ[k] W.F),
      IsClosedImmersion i ∧ ProjectiveOver (i ≫ pullback.snd g d) ∧
      (i ≫ pullback.fst g d) ≫ T.toSpec = W.toSpec ∧
      FieldMap (i ≫ pullback.fst g d) j ∧ FieldMap (i ≫ pullback.snd g d) r ∧
      a.comp j = e ∧ a.comp r = b ∧
      ∀ w, a w ∈ IntermediateField.adjoin b.fieldRange (Set.range e) := by
  let N := (IntermediateField.adjoin b.fieldRange (Set.range e)).restrictScalars k
  let c : T.F →ₐ[k] N := e.codRestrict N.toSubalgebra fun t =>
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self t)
  let l : Y.F →ₐ[k] N := b.codRestrict N.toSubalgebra fun y =>
    (IntermediateField.adjoin b.fieldRange (Set.range e)).algebraMap_mem
      (⟨_,AlgHom.mem_fieldRange.mpr ⟨y,rfl⟩⟩ : b.fieldRange)
  have h : c.comp p = l.comp u := AlgHom.ext fun z => Subtype.ext
    (DFunLike.congr_fun he.symm z)
  let m := pullback.lift (fieldPoint c) (fieldPoint l)
    (by rw [fieldPoint_comp c hp,fieldPoint_comp l hu,h] :
      fieldPoint c ≫ g = fieldPoint l ≫ d)
  obtain ⟨W,i,δ,hi,hq,hδ,hm⟩ := pointClosure (Y := Y) (pullback.snd g d)
    (IsProjectiveMorphism.baseChange hg.1 d) m
  have hk : (i ≫ pullback.fst g d) ≫ T.toSpec = W.toSpec := by
    rw [← hg.2,← Category.assoc,Category.assoc i,pullback.condition,Category.assoc,
      Category.assoc,hd.2,← Category.assoc,hq.2]
  have h₁ : δ ≫ i ≫ pullback.fst g d = fieldPoint c := by
    rw [← Category.assoc,hm]
    exact pullback.lift_fst _ _ _
  have h₂ : δ ≫ i ≫ pullback.snd g d = fieldPoint l := by
    rw [← Category.assoc,hm]
    exact pullback.lift_snd _ _ _
  obtain ⟨a,j,ha,hj,hc⟩ := pointProjects δ hδ _ hk c h₁
  obtain ⟨a',r,ha',hr,hl⟩ := pointProjects δ hδ _ hq.2 l h₂
  have := pointUniqueField (ha.trans ha'.symm)
  subst a'
  refine ⟨W,i,N.val.comp a,j,r,hi,hq,hk,hj,hr,?_,?_,fun w => (a w).property⟩
  · change N.val.comp (a.comp j) = e
    rw [hc]
    rfl
  · change N.val.comp (a.comp r) = b
    rw [hl]
    rfl

end BCHM.NR
end
