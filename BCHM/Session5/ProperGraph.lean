module

public import BCHM.Types.Nonvanishing
public import BCHM.Session5.Avoid
public import BCHM.Applications
public import BCHM.Session2.ResolutionProduct
public import BCHM.Session5.FinitePair
public import BCHM.Session5.GraphOpen
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Criteria

/-! The correspondence cut out by the fibres of the first projection is
diagonal on a dense open of the second base. On a component dominating
both copies of the base we can avoid the two countable families at once. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
variable {X U : Variety k} {π : X.S ⟶ U.S}

private theorem eqOnDense {Y : Variety k} {T : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral T] (f g : T ⟶ Y.S)
    [LocallyOfFiniteType (f ≫ Y.toSpec)] (he : f ≫ Y.toSpec = g ≫ Y.toSpec)
    (A : ℕ → Set Y.S) (ha : ∀ i, IsClosed (A i) ∧ A i ≠ Set.univ)
    (hf : DenseRange f) (hg : DenseRange g)
    (h : ∀ x : T, IsClosed ({x} : Set T) →
      (∀ i, f x ∉ A i ∧ g x ∉ A i) → f x = g x) : f = g := by
  let D (i) := f ⁻¹' A i ∪ g ⁻¹' A i
  have hp (q : T ⟶ Y.S) (hq : DenseRange q) (i) : q ⁻¹' A i ≠ Set.univ := by
    intro e
    have hr : Set.range q ⊆ A i := by
      rintro _ ⟨x,rfl⟩
      exact e.ge (Set.mem_univ x)
    exact (ha i).2 (Set.eq_univ_of_forall fun y => closure_minimal hr (ha i).1 (hq y))
  have hd (i) : IsClosed (D i) ∧ D i ≠ Set.univ := by
    have h₁ := (ha i).1.preimage f.continuous
    have h₂ := (ha i).1.preimage g.continuous
    refine ⟨h₁.union h₂,fun e => ?_⟩
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp
      (PreirreducibleSpace.isPreirreducible_univ : IsPreirreducible (Set.univ : Set T))
      _ _ h₁ h₂ e.ge with h'|h'
    · exact hp f hf i (Set.univ_subset_iff.mp h')
    · exact hp g hg i (Set.univ_subset_iff.mp h')
  have := NR.varietyFiniteType Y
  have := Y.quasiProjective.isSeparated
  let S := {x : T | IsClosed ({x} : Set T) ∧ ∀ i, x ∉ D i}
  refine ext_of_fromSpecResidueField_eq f g Y.toSpec S ?_ ?_ he
  · apply dense_iff_inter_open.mpr
    intro V hv hv'
    obtain ⟨x,hx,hc,hu⟩ := NR.avoidClosedScheme (f ≫ Y.toSpec) D hd ⟨V,hv⟩ hv'
    exact ⟨x,hx,hc,hu⟩
  · rintro x ⟨hc,hx⟩
    have h' := h x hc (fun i => ⟨fun m => hx i (.inl m),fun m => hx i (.inr m)⟩)
    rw [← cancel_epi (Spec.map (residueFieldIsoBase (f ≫ Y.toSpec) x hc).hom)]
    have h₀ := T.fromSpecResidueField_apply x
      (Spec.map (residueFieldIsoBase (f ≫ Y.toSpec) x hc).hom (IsLocalRing.closedPoint k))
    refine ext_of_apply_closedPoint_eq Y.toSpec ?_ ?_
      ((congrArg f h₀).trans (h'.trans (congrArg g h₀).symm)) <;>
      simp only [Category.assoc, ← SpecMap_residueFieldIsoBase_inv (f ≫ Y.toSpec) x hc,
        ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, ← he]

private theorem componentDiagonal {T : Scheme.{u}} [AlgebraicGeometry.IsIntegral T]
    (Q : MapGraph π) (hc : Contraction Q.b) (hd : DisjointFibres Q)
    (f g : T ⟶ Q.W.S) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (he : f ≫ Q.a.f = g ≫ Q.a.f) :
    ∃ O : Q.Y.S.Opens, genericPoint Q.Y.S ∈ O ∧
      ∀ x : T, Q.b (f x) ∈ O → Q.b (g x) ∈ O → Q.b (f x) = Q.b (g x) := by
  by_cases hf : DenseRange (f ≫ Q.b)
  · by_cases hg : DenseRange (g ≫ Q.b)
    · have h₁ := isProper_of_isProjectiveMorphism Q.b hc.1.1
      have := NR.varietyFiniteType Q.Y
      have := LocallyOfFiniteType.jacobsonSpace Q.Y.toSpec
      have hfg : (f ≫ Q.b) ≫ Q.Y.toSpec = (g ≫ Q.b) ≫ Q.Y.toSpec := by
        rw [Category.assoc,Category.assoc,hc.1.2,← Q.a.projective.2,
          ← Category.assoc,← Category.assoc,he]
      obtain ⟨A,hA,h⟩ := hd
      have hh : f ≫ Q.b = g ≫ Q.b := by
        refine eqOnDense _ _ hfg A hA hf hg fun x hx hu => ?_
        by_contra hn
        have hs := h _ _ hn ((f ≫ Q.b).closedPoints_subset_preimage_closedPoints hx)
          ((g ≫ Q.b).closedPoints_subset_preimage_closedPoints hx) hu
        exact Set.disjoint_left.mp hs ⟨f x,rfl,rfl⟩ ⟨g x,rfl,
          congrArg (fun m : T ⟶ X.S => m x) he.symm⟩
      exact ⟨⊤,trivial,fun x _ _ => congrArg (fun m : T ⟶ Q.Y.S => m x) hh⟩
    · exact ⟨⟨_,(isClosed_closure (s := Set.range (g ≫ Q.b))).isOpen_compl⟩,
        fun hη => hg (fun x => (genericPoint_specializes x).mem_closed isClosed_closure hη),
        fun x _ h => (h (subset_closure (Set.mem_range_self x))).elim⟩
  · exact ⟨⟨_,(isClosed_closure (s := Set.range (f ≫ Q.b))).isOpen_compl⟩,
      fun hη => hf (fun x => (genericPoint_specializes x).mem_closed isClosed_closure hη),
      fun x h _ => (h (subset_closure (Set.mem_range_self x))).elim⟩

theorem fibresAgreeOnOpen (Q : MapGraph π) (hc : Contraction Q.b) (hd : DisjointFibres Q) :
    ∃ O : Q.Y.S.Opens, genericPoint Q.Y.S ∈ O ∧
      ∀ x y : Q.W.S, Q.b x ∈ O → Q.b y ∈ O → Q.a.f x = Q.a.f y → Q.b x = Q.b y := by
  have := isProper_of_isProjectiveMorphism _ Q.a.projective.1
  have := Q.W.compact
  let T := pullback Q.a.f Q.a.f
  let f := pullback.fst Q.a.f Q.a.f
  let g := pullback.snd Q.a.f Q.a.f
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian T := {}
  have hdiag (C : irreducibleComponents T) :
      ∃ O : Q.Y.S.Opens, genericPoint Q.Y.S ∈ O ∧
        ∀ z ∈ C.val, Q.b (f z) ∈ O → Q.b (g z) ∈ O → Q.b (f z) = Q.b (g z) := by
    let V : Closeds T := ⟨C.val,isClosed_of_mem_irreducibleComponents _ C.property⟩
    let I := Scheme.IdealSheafData.vanishingIdeal V
    let j := I.subschemeι
    have hj : Set.range j = C.val := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal V
    have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme
      _ _ (hj.symm ▸ C.property.1)
    have : AlgebraicGeometry.IsIntegral I.subscheme :=
      isIntegral_of_irreducibleSpace_of_isReduced _
    have he : (j ≫ f) ≫ Q.a.f = (j ≫ g) ≫ Q.a.f := by
      simp only [f,g,Category.assoc,pullback.condition]
    obtain ⟨O,ho,h⟩ := componentDiagonal Q hc hd _ _ he
    refine ⟨O,ho,fun z hz => ?_⟩
    obtain ⟨x,rfl⟩ := show z ∈ Set.range j from hj.symm ▸ hz
    exact h x
  choose O ho h using hdiag
  have : Finite (irreducibleComponents T) := NoetherianSpace.finite_irreducibleComponents
  let V : Q.Y.S.Opens := ⟨⋂ i, (O i : Set Q.Y.S),isOpen_iInter_of_finite fun i => (O i).isOpen⟩
  refine ⟨V,Set.mem_iInter.mpr ho,fun x y hx hy hxy => ?_⟩
  obtain ⟨z,rfl,rfl⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  exact h ⟨_,irreducibleComponent_mem_irreducibleComponents z⟩ z mem_irreducibleComponent
    (Set.mem_iInter.mp hx _) (Set.mem_iInter.mp hy _)

end BCHM.NV

end

/-! Replace a resolution of a rational quotient by a normal model finite
over the graph. Use the Stein factor of the map to its integral image. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U W V : Variety k} {π : X.S ⟶ U.S}

theorem graphProjective (Q : MapGraph π) (hc : Contraction Q.b) : ProjectiveOver π := by
  have : Surjective Q.a.f := ⟨Resolution.surjective Q.a⟩
  have he : π ≫ U.toSpec = X.toSpec := by
    apply ext_of_isDominant Q.a.f
    rw [← Category.assoc,← Q.compatible,Category.assoc,Q.projective.2,hc.1.2,Q.a.projective.2]
  have : UniversallyClosed (Q.a.f ≫ π) := by
    rw [← Q.compatible]
    exact (isProper_of_isProjectiveMorphism _
      (IsProjectiveMorphism.comp hc.1.1 Q.projective.1)).toUniversallyClosed
  have := UniversallyClosed.of_comp_surjective Q.a.f π
  obtain ⟨T,i,p,hi,hp,e⟩ :=
    exists_isOpenImmersion_isProjectiveMorphism_of_isHQuasiProjective X.quasiProjective
  have := isProper_of_isProjectiveMorphism p hp
  have : IsSeparated (π ≫ U.toSpec) := he.symm ▸ X.quasiProjective.isSeparated
  have := IsSeparated.of_comp π U.toSpec
  have : LocallyOfFiniteType (π ≫ U.toSpec) := by rw [he,← e]; infer_instance
  have := locallyOfFiniteType_of_comp π U.toSpec
  have : IsProper π := {}
  let j := pullback.lift i π (e.trans he.symm)
  have : IsImmersion (j ≫ pullback.fst p U.toSpec) := by
    unfold j
    rw [pullback.lift_fst]
    infer_instance
  have := IsImmersion.of_comp j (pullback.fst p U.toSpec)
  have hcomp : j ≫ pullback.snd p U.toSpec = π := pullback.lift_snd _ _ _
  have : IsProper (j ≫ pullback.snd p U.toSpec) := hcomp.symm ▸ (inferInstance : IsProper π)
  have := IsProper.of_comp j (pullback.snd p U.toSpec)
  have := IsClosedImmersion.of_isPreimmersion j j.isClosedMap.isClosed_range
  exact ⟨hcomp ▸ Stacks.HProjective.IsHProjective.comp_isClosedImmersion j
    (IsProjectiveMorphism.baseChange hp U.toSpec),he⟩

private theorem graphBirational (f : W.S ⟶ V.S) (g : V.S ⟶ X.S) (hs : Function.Surjective f)
    (h : IsBirational (f ≫ g)) : IsBirational f ∧ IsBirational g := by
  have : Surjective f := ⟨hs⟩
  have hf := ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hw : genericPoint W.S ∈ genericPoints W.S := by rw [genericPoints_eq_singleton]; rfl
  have hb := h.bijOn.mapsTo hw
  rw [genericPoints_eq_singleton,Set.mem_singleton_iff,Scheme.Hom.comp_apply,hf] at hb
  have hi := h.isIso_stalkMap _ hw
  rw [Scheme.Hom.stalkMap_comp] at hi
  have hmono : Function.Injective (f.stalkMap (genericPoint W.S)).hom := by
    have hfield : IsField (V.S.presheaf.stalk (f (genericPoint W.S))) := by
      rw [hf]
      exact Field.toIsField V.S.functionField
    let _ := hfield.toField
    exact RingHom.injective _
  have hfi : IsIso (f.stalkMap (genericPoint W.S)) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hmono,fun y => ?_⟩
    obtain ⟨x,hx⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hi).surjective y
    exact ⟨g.stalkMap _ x,hx⟩
  have hgi : IsIso (g.stalkMap (genericPoint V.S)) := by
    rw [← hf]
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (g.stalkMap (f (genericPoint W.S)))
      (f.stalkMap (genericPoint W.S)) hfi hi
  refine ⟨⟨?_,fun x hx => ?_⟩,⟨?_,fun x hx => ?_⟩⟩
  · rw [genericPoints_eq_singleton,genericPoints_eq_singleton]
    exact Set.bijOn_singleton.mpr hf
  · rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at hx
    exact hx.symm ▸ hfi
  · rw [genericPoints_eq_singleton,genericPoints_eq_singleton]
    exact Set.bijOn_singleton.mpr hb
  · rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at hx
    exact hx.symm ▸ hgi

theorem finiteGraph (Q : MapGraph π) (hc : Contraction Q.b) :
    ∃ (R : MapGraph π) (a : Modification Q.W R.W) (u : R.Y.S ≅ Q.Y.S),
      Contraction R.b ∧ AlgebraicGeometry.IsFinite (pullback.lift R.a.f R.b R.compatible.symm) ∧
      Q.a.f = a.f ≫ R.a.f ∧ Q.b = a.f ≫ R.b ≫ u.hom ∧ u.hom ≫ Q.ρ = R.ρ ∧
      (DisjointFibres Q → DisjointFibres R) := by
  have hp := graphProjective Q hc
  let i := pullback.lift Q.a.f Q.b Q.compatible.symm
  let p := pullback.fst π Q.ρ
  let q := pullback.snd π Q.ρ
  have hfst : IsProjectiveMorphism p :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry Q.ρ π) (Iso.refl X.S) (by simp [p])
      (IsProjectiveMorphism.baseChange Q.projective.1 π)
  have hsnd : IsProjectiveMorphism q := IsProjectiveMorphism.baseChange hp.1 Q.ρ
  have := isProper_of_isProjectiveMorphism _ hfst
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hi : IsProjectiveMorphism i := IsProjectiveMorphism.of_comp i p
    (by unfold i p; rw [pullback.lift_fst]; exact Q.a.projective.1)
  have := isProper_of_isProjectiveMorphism _ hi
  have : IrreducibleSpace i.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set i.image)
    rw [← i.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ Q.W.S).image i.toImage
        i.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral i.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let j := i.imageι ≫ p
  have hj : IsProjectiveMorphism j :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hfst
  have := LocallyOfFiniteType.isLocallyNoetherian j
  let T : Variety k := ⟨i.image,j ≫ X.toSpec,Resolution.quasiProjective_comp (X := X) j hj⟩
  have he : i.toImage ≫ j = Q.a.f := by
    unfold j
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact pullback.lift_fst _ _ _
  have ht : ProjectiveOver (X := Q.W) (U := T) i.toImage :=
    ⟨IsProjectiveMorphism.of_comp i.toImage j (by rw [he]; exact Q.a.projective.1),
      by change i.toImage ≫ j ≫ X.toSpec = Q.W.toSpec
         rw [← Category.assoc,he,Q.a.projective.2]⟩
  obtain ⟨Z,h,b,hh,hb,hfin,hcomp⟩ := Applications.projectiveStein _ ht Q.normal
  let c := b ≫ j
  let d := b ≫ i.imageι ≫ q
  have h₁ : h ≫ c = Q.a.f := by unfold c; rw [← Category.assoc,hcomp,he]
  have h₂ : h ≫ d = Q.b := by
    unfold d
    rw [← Category.assoc,hcomp,← Category.assoc,Scheme.Hom.toImage_imageι]
    exact pullback.lift_snd _ _ _
  have h₃ : d ≫ Q.ρ = c ≫ π := by
    simp only [c,d,j,p,q,Category.assoc,pullback.condition]
  have hcp : ProjectiveOver (X := Z) (U := X) c :=
    ⟨IsProjectiveMorphism.comp hb.1 hj,by unfold c; rw [Category.assoc]; exact hb.2⟩
  have hdp : ProjectiveOver (X := Z) (U := Q.Y) d := by
    refine ⟨IsProjectiveMorphism.comp hb.1
      (Stacks.HProjective.IsHProjective.comp_isClosedImmersion i.imageι hsnd),?_⟩
    rw [← Q.projective.2,← Category.assoc,h₃,Category.assoc,hp.2,hcp.2]
  obtain ⟨hh',hc'⟩ := graphBirational h c hh.2.2.1 (h₁.symm ▸ Q.a.birational)
  obtain ⟨a,ha⟩ := Resolution.modification_of_birational h hh.1 hh'
  obtain ⟨e,he'⟩ := Resolution.modification_of_birational c hcp hc'
  let R : MapGraph π := ⟨Z,hh.2.1,e,Q.Y,Q.normalY,Q.ρ,Q.projective,d,by rw [he']; exact h₃⟩
  refine ⟨R,a,Iso.refl _,?_,?_,?_,?_,Category.id_comp _,?_⟩
  · change Contraction d
    have hc' : Contraction (h ≫ d) := h₂.symm ▸ hc
    refine ⟨hdp,hc.2.1,fun y => ?_,fun O => ?_⟩
    · obtain ⟨x,hx⟩ := hc'.2.2.1 y
      exact ⟨h x,hx⟩
    · have hu := hc'.2.2.2 O
      rw [Scheme.Hom.comp_app] at hu
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (d.app O) (h.app (d ⁻¹ᵁ O)) (hh.2.2.2 _) hu
  · have heq : pullback.lift R.a.f R.b R.compatible.symm = b ≫ i.imageι := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact he'.trans (Category.assoc _ _ _).symm
      · rw [pullback.lift_snd]
        exact (Category.assoc _ _ _).symm
    rw [heq]
    infer_instance
  · change Q.a.f = a.f ≫ e.f
    rw [ha,he',h₁]
  · change Q.b = a.f ≫ d ≫ 𝟙 _
    rw [ha,Category.comp_id,h₂]
  · rintro ⟨A,hA,hdis⟩
    have hsub (y : Q.Y.S) : e.f '' (d ⁻¹' {y}) ⊆ Q.a.f '' (Q.b ⁻¹' {y}) := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨x,rfl⟩ := hh.2.2.1 z
      refine ⟨x,?_,?_⟩
      · rw [← h₂]; exact hz
      · rw [he',← h₁]; rfl
    exact ⟨A,hA,fun v w hv hw hw' hvw => (hdis v w hv hw hw' hvw).mono (hsub v) (hsub w)⟩

end BCHM.NV

end

/-! Over the open where the correspondence is diagonal, a specialization
in a fibre of the first projection is also a specialization in a finite
fibre of the graph map. Zariski's main theorem then applies. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
variable {X U : Variety k} {π : X.S ⟶ U.S}

private theorem isolatedClosedPoint (R : MapGraph π) (hc : Contraction R.b)
    (hfin : AlgebraicGeometry.IsFinite (pullback.lift R.a.f R.b R.compatible.symm))
    (O : R.Y.S.Opens)
    (ho : ∀ x y : R.W.S, R.b x ∈ O → R.b y ∈ O → R.a.f x = R.a.f y → R.b x = R.b y)
    (w : R.W.S) (hw : IsClosed ({w} : Set R.W.S)) (hv : R.b w ∈ O) :
    R.a.f.QuasiFiniteAt w := by
  have := isProper_of_isProjectiveMorphism _ R.a.projective.1
  have := NR.varietyFiniteType R.W
  have := LocallyOfFiniteType.jacobsonSpace R.W.toSpec
  let S := (R.a.f ⁻¹' {R.a.f w}) ∩ (R.b ⁻¹' {R.b w})
  have hp := NR.closedImage R.a.f R.a.projective.2 w hw
  have hq := NR.closedImage R.b hc.1.2 w hw
  have hs : IsClosed S := (hp.preimage R.a.f.continuous).inter (hq.preimage R.b.continuous)
  have hsf : S.Finite := NR.finitePair (graphProjective R hc).2 R.compatible.symm hfin _ hp _
  have : Finite S := hsf
  have : JacobsonSpace S := JacobsonSpace.of_isClosedEmbedding hs.isClosedEmbedding_subtypeVal
  have hno (y : R.W.S) (hy : y ⤳ w) (he : R.a.f y = R.a.f w) : y = w := by
    have hy' := (hy.map R.b.continuous).mem_open O.isOpen hv
    let z : S := ⟨y,he,ho y w hy' hv he⟩
    let t : S := ⟨w,rfl,rfl⟩
    have ht : z ⤳ t := hs.isClosedEmbedding_subtypeVal.isEmbedding.isInducing.specializes_iff.mp hy
    exact congrArg Subtype.val (show z = t from
      (ht.mem_closed (isClosed_discrete _) (Set.mem_singleton _)).symm)
  suffices h : quasiFiniteAt R.a.f w from h.2
  apply ((quasiFiniteAt_tfae R.a.f w).out 1 3).mpr
  have hw' : R.a.f.fiberι (R.a.f w) (R.a.f.asFiber w) = w := by
    exact congrArg Subtype.val ((R.a.f.fiberHomeo _).apply_symm_apply ⟨w,rfl⟩)
  refine ⟨?_,?_⟩
  · convert hw.preimage (R.a.f.fiberι (R.a.f w)).continuous using 1
    ext z
    change z = R.a.f.asFiber w ↔ R.a.f.fiberι _ z = w
    exact ⟨fun h => by rw [h,hw'],fun h =>
      (R.a.f.fiberι _).isEmbedding.injective (h.trans hw'.symm)⟩
  · rintro ⟨z,hz,hzw⟩
    have h := hzw.map (R.a.f.fiberι _).continuous
    rw [hw'] at h
    exact hz ((R.a.f.fiberι _).isEmbedding.injective
      ((hno _ h (R.a.f.fiberHomeo _ z).property).trans hw'.symm))

theorem properFiniteGraph (hx : IsNormal X.S) (R : MapGraph π) (hc : Contraction R.b)
    (hfin : AlgebraicGeometry.IsFinite (pullback.lift R.a.f R.b R.compatible.symm))
    (hd : DisjointFibres R) : ProperOverOpen R := by
  obtain ⟨O,hO,ho⟩ := fibresAgreeOnOpen R hc hd
  have := isProper_of_isProjectiveMorphism _ R.a.projective.1
  have := NR.varietyFiniteType R.W
  have := LocallyOfFiniteType.jacobsonSpace R.W.toSpec
  let A := R.a.f.quasiFiniteLocus
  have hi (w : R.W.S) (hw : R.b w ∈ O) : IsoAt R.a.f (R.a.f w) := by
    apply NR.isoAtOfQuasiFinite R.a hx
    by_contra hn
    obtain ⟨z,⟨hz,hz'⟩,hc'⟩ := nonempty_inter_closedPoints
      (Z := (R.b ⁻¹' (O : Set R.Y.S)) ∩ (A : Set R.W.S)ᶜ) ⟨w,hw,hn⟩
      ⟨_,_,(R.b ⁻¹ᵁ O).isOpen,A.isOpen.isClosed_compl,rfl⟩
    exact hz' (isolatedClosedPoint R hc hfin O ho z hc' hz)
  let V : X.S.Opens := ⟨_,
    (R.a.f.isClosedMap _ (R.b ⁻¹ᵁ O).isOpen.isClosed_compl).isOpen_compl⟩
  have he : R.a.f ⁻¹ᵁ V = R.b ⁻¹ᵁ O := by
    ext z
    constructor
    · exact fun h => by_contra fun hn => h ⟨z,hn,rfl⟩
    rintro h ⟨t,ht,he⟩
    exact ht ((NR.pointUnique (a := R.a.f) (hi z h) he).symm ▸ h)
  refine ⟨O,fun h => (show genericPoint _ ∈ (⊥ : R.Y.S.Opens) from h ▸ hO),
    V,he.symm,Resolution.iso_of_local _ _ ?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := Resolution.surjective R.a x
  exact hi z (show z ∈ R.b ⁻¹ᵁ O from he ▸ (show z ∈ R.a.f ⁻¹ᵁ V from hx))

end BCHM.NV
