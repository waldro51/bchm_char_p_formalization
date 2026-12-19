module

public import BCHM.Session5.Universal
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! An irreducible incidence family out of a prescribed closed locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Filter Topology
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U B T : Variety k} {π : X.S ⟶ U.S}

theorem VeryGeneral.denseSet [Uncountable k] {P : B.S → Prop} (h : VeryGeneral B P) :
    Dense {b | P b} := by
  obtain ⟨D,hD,h⟩ := h
  refine dense_iff_inter_open.mpr fun O ho hne => ?_
  obtain ⟨x,hx,hc,hm⟩ := NR.avoidClosed D hD ⟨O,ho⟩ hne
  exact ⟨x,hx,h x hc hm⟩

private theorem ofGenericNeighbourhood {S : Set B.S} (hs : S ∈ 𝓝 (genericPoint B.S)) :
    VeryGeneral B (fun b => b ∈ S) := by
  have h := mem_interior_iff_mem_nhds.mpr hs
  exact ⟨fun _ => (interior S)ᶜ,fun _ => ⟨isOpen_interior.isClosed_compl,
    fun e => e.ge (Set.mem_univ _) h⟩,fun _ _ hu => interior_subset (not_not.mp (hu 0))⟩

private theorem wholeGeneralFibre {Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y]
    (q : Y ⟶ B.S) [LocallyOfFiniteType q] (Z : Set Y) (hz : IsClosed Z)
    (V : Set Y) (hv : IsClosed V) :
    VeryGeneral B (fun b => Z ∩ q ⁻¹' {b} ⊆ V) ∨
      VeryGeneral B (fun b => ¬ Z ∩ q ⁻¹' {b} ⊆ V) := by
  have := B.compact
  have : AlgebraicGeometry.IsNoetherian B.S := {}
  have hcon : IsConstructible (q '' (Z \ V)) := by
    apply q.isConstructible_image
    exact ((NoetherianSpace.isCompact Zᶜ).isConstructible hz.isOpen_compl).of_compl.sdiff
      ((NoetherianSpace.isCompact Vᶜ).isConstructible hv.isOpen_compl).of_compl
  rcases genericNeighbourhood (Y := B) hcon with h|h
  · refine Or.inr ((ofGenericNeighbourhood (B := B) h).imp ?_)
    rintro _ ⟨x,⟨hx,hv'⟩,rfl⟩ he
    exact hv' (he ⟨hx,rfl⟩)
  · exact Or.inl ((ofGenericNeighbourhood (B := B) h).imp fun _ he x hx =>
      by_contra fun hn => he ⟨x,⟨hx.1,hn⟩,hx.2⟩)

theorem componentOfGeneralFibre [Uncountable k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian Y] (q : Y ⟶ B.S) [LocallyOfFiniteType q]
    (Z : Set Y) (hz : IsClosed Z) (h : VeryGeneral B (fun b => IsIrreducible (Z ∩ q ⁻¹' {b}))) :
    ∃ R : Set Y, IsClosed R ∧ IsIrreducible R ∧ R ⊆ Z ∧
      VeryGeneral B (fun b => Z ∩ q ⁻¹' {b} ⊆ R) := by
  suffices aux : ∀ W : Closeds Y, (W : Set Y) ⊆ Z →
      VeryGeneral B (fun b => Z ∩ q ⁻¹' {b} ⊆ W) →
      ∃ R : Set Y, IsClosed R ∧ IsIrreducible R ∧ R ⊆ Z ∧
        VeryGeneral B (fun b => Z ∩ q ⁻¹' {b} ⊆ R) from
    aux ⟨Z,hz⟩ Set.Subset.rfl (h.imp fun _ _ => Set.inter_subset_left)
  intro W
  apply wellFounded_lt.induction W
  clear W
  intro W ih hw hw'
  by_cases hi : IsPreirreducible (W : Set Y)
  · obtain ⟨b,hb,hsub⟩ := (h.inter hw').denseSet.nonempty
    exact ⟨W,W.isClosed,⟨hb.1.mono hsub,hi⟩,hw,hw'⟩
  simp only [isPreirreducible_iff_isClosed_union_isClosed,not_forall,not_or] at hi
  obtain ⟨A,D,ha,hd,hu,ha',hd'⟩ := hi
  lift A to Closeds Y using ha
  lift D to Closeds Y using hd
  rcases wholeGeneralFibre q Z hz A A.isClosed with hA|hA
  · exact ih (W ⊓ A) (inf_lt_left.mpr ha') (Set.Subset.trans Set.inter_subset_left hw)
      ((hw'.inter hA).imp fun _ h₁ x hx => ⟨h₁.1 hx,h₁.2 hx⟩)
  refine ih (W ⊓ D) (inf_lt_left.mpr hd') (Set.Subset.trans Set.inter_subset_left hw)
    (((h.inter hw').inter hA).imp ?_)
  rintro b ⟨⟨hb,hW⟩,hA'⟩
  have hD := (isPreirreducible_iff_isClosed_union_isClosed.mp hb.2 _ _
    A.isClosed D.isClosed (hW.trans hu)).resolve_left hA'
  exact fun x hx => ⟨hW hx,hD hx⟩

private theorem flatFamily [Uncountable k] (g : T.S ⟶ B.S) (hg : ProjectiveOver g)
    (h : T.S ⟶ X.S) (hk : h ≫ X.toSpec = T.toSpec)
    (β : B.S ⟶ U.S) (he : h ≫ π = g ≫ β)
    (P : Curve X → Prop) (x : B.S ⟶ X.S) (hd : DenseRange x)
    (hm : VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
      Set.range j = g ⁻¹' {b} ∧ j ≫ h = C.f ∧ Meets C (x b) ∧ P C)) :
    ∃ (B T : Variety k) (g : T.S ⟶ B.S) (h : T.S ⟶ X.S) (β : B.S ⟶ U.S),
      ProjectiveOver g ∧ Flat g ∧ h ≫ X.toSpec = T.toSpec ∧ h ≫ π = g ≫ β ∧ DenseRange h ∧
      VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
        Set.range j = g ⁻¹' {b} ∧ j ≫ h = C.f ∧ P C) := by
  have := isProper_of_isProjectiveMorphism g hg.1
  have hdom : DenseRange h := by
    refine hd.dense_of_mapsTo x.continuous hm.denseSet ?_
    rintro b ⟨C,j,_,hj,⟨t,ht⟩,_⟩
    exact ⟨j t,(congrArg (fun l : C.T.S ⟶ X.S => l t) hj).trans ht⟩
  obtain ⟨V,hV,hflat,_⟩ := exists_dense_open_flat_finitePresentation_structureSheaf g
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat
  have hv : ((g ⁻¹ᵁ V) : Set T.S).Nonempty := by
    obtain ⟨b,hb,⟨C,j,hj,_⟩⟩ := dense_iff_inter_open.mp hm.denseSet _ V.isOpen hV.nonempty
    let t := genericPoint C.T.S
    have hgt : g (j t) = b := hj.le (Set.mem_range_self t)
    exact ⟨j t,show g (j t) ∈ V from hgt.symm ▸ hb⟩
  let B' := NR.openPart B V hV.nonempty
  let T' := NR.openPart T (g ⁻¹ᵁ V) hv
  have hdV : DenseRange V.ι := by
    rw [DenseRange,Scheme.Opens.range_ι]
    exact hV
  have hdt : DenseRange (g ⁻¹ᵁ V).ι := by
    rw [DenseRange,Scheme.Opens.range_ι]
    exact (g ⁻¹ᵁ V).isOpen.dense hv
  refine ⟨B',T',g ∣_ V,(g ⁻¹ᵁ V).ι ≫ h,V.ι ≫ β,⟨?_,?_⟩,hflat,?_,?_,
    hdom.comp hdt h.continuous,?_⟩
  · change IsProjectiveMorphism (g ∣_ V)
    exact IsProjectiveMorphism.of_iso (pullbackRestrictIsoRestrict g V) (Iso.refl _)
      (by simp) (IsProjectiveMorphism.baseChange hg.1 V.ι)
  · change (g ∣_ V) ≫ V.ι ≫ B.toSpec = (g ⁻¹ᵁ V).ι ≫ T.toSpec
    rw [morphismRestrict_ι_assoc,hg.2]
  · change ((g ⁻¹ᵁ V).ι ≫ h) ≫ X.toSpec = (g ⁻¹ᵁ V).ι ≫ T.toSpec
    rw [Category.assoc,hk]
  · change ((g ⁻¹ᵁ V).ι ≫ h) ≫ π = (g ∣_ V) ≫ V.ι ≫ β
    rw [Category.assoc,he,morphismRestrict_ι_assoc]
  · refine (hm.pull (X := B') V.ι rfl hdV).imp ?_
    rintro y ⟨C,j,hj,he',_,hp⟩
    obtain ⟨l,hl,hl'⟩ := NR.liftMemberToOpen g V y C j hj
    refine ⟨C,l,hl',?_,hp⟩
    change l ≫ (g ⁻¹ᵁ V).ι ≫ h = C.f
    rw [← Category.assoc,hl,he']

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem familyOfLocus [IsAlgClosed k] [Uncountable k] (hπ : ProjectiveOver π)
    (β : B.S ⟶ U.S) (hk : β ≫ U.toSpec = B.toSpec)
    (Z : Set (pullback π β : Scheme.{u})) (hz : IsClosed Z) (P : Curve X → Prop)
    (x : B.S ⟶ X.S) (hd : DenseRange x)
    (h : VeryGeneral B (fun b => ∃ C : Curve X, P C ∧ Meets C (x b) ∧
      Set.range C.f = pullback.fst π β '' (Z ∩ (pullback.snd π β ⁻¹' {b})))) :
    ∃ (B T : Variety k) (g : T.S ⟶ B.S) (h : T.S ⟶ X.S) (β : B.S ⟶ U.S),
      ProjectiveOver g ∧ Flat g ∧ h ≫ X.toSpec = T.toSpec ∧ h ≫ π = g ≫ β ∧ DenseRange h ∧
      VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ T.S),
        Set.range j = g ⁻¹' {b} ∧ j ≫ h = C.f ∧ P C) := by
  let Y : Scheme.{u} := pullback π β
  let f := pullback.fst π β
  let q := pullback.snd π β
  have hq := IsProjectiveMorphism.baseChange hπ.1 β
  have : IsProper q := isProper_of_isProjectiveMorphism _ hq
  have := B.compact
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : AlgebraicGeometry.IsNoetherian Y := {}
  have hh : VeryGeneral B (fun b => ∃ (C : Curve X) (j : C.T.S ⟶ Y),
      Set.range j = Z ∩ q ⁻¹' {b} ∧ j ≫ f = C.f ∧ Meets C (x b) ∧ P C) := by
    obtain ⟨D,hD,hD'⟩ := h
    refine ⟨D,hD,fun b hb hb' => ?_⟩
    obtain ⟨C,hP,hm,hC⟩ := hD' b hb hb'
    obtain ⟨j,hj,he⟩ := overClosedParameter hπ β hk Z b hb C hC
    exact ⟨C,j,he,hj,hm,hP⟩
  obtain ⟨R,hR,hir,hr,hm⟩ := componentOfGeneralFibre q Z hz (hh.imp (by
    rintro b ⟨C,j,hj,_⟩
    rw [← hj,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn))
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨R,hR⟩ : Closeds Y)
  let i := I.subschemeι
  have hi : Set.range i = R := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ (hi.symm ▸ hir)
  have : AlgebraicGeometry.IsIntegral I.subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have := LocallyOfFiniteType.isLocallyNoetherian i
  have hproj := IsHProjective.comp_isClosedImmersion i hq
  let T : Variety k := ⟨I.subscheme,(i ≫ q) ≫ B.toSpec,
    Resolution.quasiProjective_comp (X := B) (i ≫ q) hproj⟩
  have he : (i ≫ f) ≫ π = (i ≫ q) ≫ β := by
    unfold q f
    rw [Category.assoc,pullback.condition,Category.assoc]
  have hk' : (i ≫ f) ≫ X.toSpec = T.toSpec := by
    change (i ≫ f) ≫ X.toSpec = (i ≫ q) ≫ B.toSpec
    rw [← hπ.2,← hk,← Category.assoc,he,Category.assoc]
  refine flatFamily (T := T) (i ≫ q) ⟨hproj,rfl⟩ (i ≫ f) hk' β he P x hd
    ((hh.inter hm).imp ?_)
  rintro b ⟨⟨C,j,hj,hj',hx,hP⟩,hb⟩
  obtain ⟨u,hu⟩ := factorReduced i j (hj.le.trans (hb.trans hi.ge))
  have hu' (t : C.T.S) : i (u t) = j t := congrArg (fun l : C.T.S ⟶ Y => l t) hu
  refine ⟨C,u,Set.Subset.antisymm ?_ ?_,?_,hx,hP⟩
  · rintro _ ⟨t,rfl⟩
    change q (i (u t)) = b
    rw [hu']
    exact (hj.le (Set.mem_range_self t)).2
  · intro t ht
    obtain ⟨s,hs⟩ := hj.ge (show i t ∈ Z ∩ q ⁻¹' {b} from
      ⟨hr (hi.le (Set.mem_range_self _)),ht⟩)
    exact ⟨s,i.isClosedEmbedding.injective ((hu' s).trans hs)⟩
  · change u ≫ i ≫ f = C.f
    rw [← Category.assoc,hu,hj']

end BCHM.NV
end
