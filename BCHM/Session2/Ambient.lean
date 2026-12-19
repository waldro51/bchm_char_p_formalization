module

public import BCHM.Session2.ResolutionProduct
public import BCHM.Types.Comparison
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Realizing a projective model of the normalized prime as a strict
transform. Lift the affine coordinates in a single standard chart through
the quotient of the local ring at the prime. Normalize the closure of
the generic section and use finiteness to lift the prescribed model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.HProjective Stacks.AlgebraicGeometry.ProjectiveSpaceCharts
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Resolution
variable {k : Type u} [Field k] {X Z Y : Variety k} {n : ℕ}

theorem coordinates {S : Scheme.{u}} {R : CommRingCat.{u}}
    (φ : R ⟶ Z.S.functionField) (hφ : Function.Surjective φ)
    (q : Spec R ⟶ S) (f : Spec Z.S.functionField ⟶ projectiveSpaceOver n S)
    (hf : f ≫ (projectiveSpaceOver n S ↘ S) = Spec.map φ ≫ q) :
    ∃ t : Spec R ⟶ projectiveSpaceOver n S,
      t ≫ (projectiveSpaceOver n S ↘ S) = q ∧ Spec.map φ ≫ t = f := by
  have : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective _ hφ
  have htop : Function.Surjective (Spec.map φ).appTop :=
    (Spec.map φ).app_surjective ⊤ (isAffineOpen_top _)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp ((iSup_coordChart_eq_top n S).ge
    (show f (genericPoint (Spec Z.S.functionField)) ∈ (⊤ : (projectiveSpaceOver n S).Opens) from trivial))
  let e := Equiv.ulift.{u}.trans (finSuccAboveEquiv i)
  let j := projectiveSpaceOver.affineChart n i e S
  have hsub : Set.range (⇑f) ⊆ Set.range (⇑j) := by
    rintro _ ⟨x,rfl⟩
    rw [show x = genericPoint (Spec Z.S.functionField) from Subsingleton.elim (α := PrimeSpectrum Z.S.functionField) _ _]
    change f _ ∈ Set.range (projectiveSpaceOver.affineChart n i e S).base
    rw [projectiveSpaceOver.range_affineChart]
    exact hi
  let g := IsOpenImmersion.lift j f hsub
  have hgf : g ≫ j = f := IsOpenImmersion.lift_fac _ _ _
  have hj : j ≫ (projectiveSpaceOver n S ↘ S) = 𝔸(ULift.{u} (Fin n); S) ↘ S :=
    projectiveSpaceOver.affineChart_over _ _ _ _
  choose v hv using fun l : ULift.{u} (Fin n) => htop (g.appTop (AffineSpace.coord S l))
  refine ⟨AffineSpace.homOfVector q v ≫ j,by rw [Category.assoc,hj,AffineSpace.homOfVector_over],?_⟩
  rw [← Category.assoc,← hgf]
  congr 1
  apply AffineSpace.hom_ext
  · rw [Category.assoc,AffineSpace.homOfVector_over,← hj,← Category.assoc,hgf,hf]
  · intro l
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.homOfVector_appTop_coord]
    exact hv l

theorem integralImage {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    (i : A ⟶ B) [QuasiCompact i] : AlgebraicGeometry.IsIntegral i.image := by
  have : IrreducibleSpace i.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set i.image)
    rw [← i.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ A).image i.toImage
        i.toImage.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem genericBirational (X : Variety k) :
    IsBirational (X.S.fromSpecStalk (genericPoint X.S)) := by
  have h : genericPoint (Spec X.S.functionField) = IsLocalRing.closedPoint X.S.functionField :=
    Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _
  apply generic_birational
  · rw [h]; exact Scheme.fromSpecStalk_closedPoint
  · rw [h]; exact isIso_stalkMap_fromSpecStalk_closedPoint _ _

theorem extendFinite {P : Scheme.{u}} [IsLocallyNoetherian P]
    (hz : IsNormal Z.S) (i : Z.S ⟶ P) [IsClosedImmersion i] (j : Y.S ⟶ P)
    [AlgebraicGeometry.IsFinite j] (g : Spec Z.S.functionField ⟶ Y.S)
    (h : g ≫ j = Z.S.fromSpecStalk (genericPoint Z.S) ≫ i) :
    ∃ a : Z.S ⟶ Y.S, IsClosedImmersion a ∧ a ≫ j = i := by
  let e := pullback.lift g (Z.S.fromSpecStalk (genericPoint Z.S)) h
  have := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd j i)
  have : QuasiCompact e := inferInstance
  have := integralImage e
  let b := e.imageι ≫ pullback.snd j i
  have hb : AlgebraicGeometry.IsFinite b := by unfold b; infer_instance
  have hbir : IsBirational b := birational_of_section e.toImage b (by
    rw [show e.toImage ≫ b = Z.S.fromSpecStalk (genericPoint Z.S) by simp [b,e]]
    exact genericBirational Z)
  have := isIso_of_isIntegralHom_of_isBirational_of_isNormal b hbir
  refine ⟨inv b ≫ e.imageι ≫ pullback.fst j i,by infer_instance,?_⟩
  rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc e.imageι]
  exact IsIso.inv_hom_id_assoc b i

theorem uniqueGeneric {T : Scheme.{u}} [AlgebraicGeometry.IsIntegral T] (f : T ⟶ X.S)
    (hb : IsBirational f) (i j : Spec X.S.functionField ⟶ T)
    (hi : i ≫ f = X.S.fromSpecStalk (genericPoint X.S))
    (hj : j ≫ f = X.S.fromSpecStalk (genericPoint X.S)) : i = j := by
  let q := X.S.fromSpecStalk (genericPoint X.S)
  have : Finite (irreducibleComponents T) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents X.S) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have := isIso_pullback_snd_fromSpecStalk_of_isBirational f hb (genericPoint X.S)
    (by rw [genericPoints_eq_singleton]; rfl)
  let a := pullback.lift i (𝟙 _) (hi.trans (Category.id_comp q).symm)
  let b := pullback.lift j (𝟙 _) (hj.trans (Category.id_comp q).symm)
  have he : a = b := (cancel_mono (pullback.snd f q)).mp (by simp [a,b])
  simpa only [a,b,pullback.lift_fst] using congrArg (fun u => u ≫ pullback.fst f q) he

theorem liftStalk (a : Modification Y X) (hx : IsNormal X.S) (x : X.S)
    (hc : Order.coheight x = 1) :
    ∃ t : Spec (X.S.presheaf.stalk x) ⟶ Y.S, t ≫ a.f = X.S.fromSpecStalk x := by
  obtain ⟨E,he⟩ := (a.primeOver hx ⟨x,hc⟩).exists
  change a.f E.val = x at he
  subst x
  have : IsIso (a.f.stalkMap E.val) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_stalkMap a hx _ hc)
  refine ⟨Spec.map (inv (a.f.stalkMap E.val)) ≫ Y.S.fromSpecStalk E.val,?_⟩
  rw [Category.assoc,← Scheme.SpecMap_stalkMap_fromSpecStalk,← Spec.map_comp_assoc,
    IsIso.hom_inv_id,Spec.map_id,Category.id_comp]

theorem normalizedGraph (hx : IsNormal X.S) (x : X.S) (hc : Order.coheight x = 1)
    (t : Spec (X.S.presheaf.stalk x) ⟶ projectiveSpaceOver n X.S)
    (ht : t ≫ (projectiveSpaceOver n X.S ↘ X.S) = X.S.fromSpecStalk x) :
    ∃ (Y : Variety k) (_ : IsNormal Y.S) (g : Modification Y X)
      (j : Y.S ⟶ projectiveSpaceOver n X.S), AlgebraicGeometry.IsFinite j ∧
        j ≫ (projectiveSpaceOver n X.S ↘ X.S) = g.f ∧
        ∃ u : Spec (X.S.presheaf.stalk x) ⟶ Y.S, u ≫ j = t := by
  let π := projectiveSpaceOver n X.S ↘ X.S
  have hπ := isHProjective_over n X.S
  have := isProper_projectiveSpaceOver n X.S
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let e := Spec.map (X.S.presheaf.stalkSpecializes (genericPoint_specializes x))
  have hd : IsDominant e := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap (X.S.presheaf.stalk x) X.S.functionField))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective _ _)]
    exact bot_le
  let i := e ≫ t
  have hi : i ≫ π = X.S.fromSpecStalk (genericPoint X.S) := by
    unfold i π; rw [Category.assoc,ht]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  have : QuasiCompact i := inferInstance
  have := integralImage i
  let c := i.imageι ≫ π
  have hc' : IsProjectiveMorphism c := IsHProjective.comp_isClosedImmersion i.imageι hπ
  have := isProper_of_isProjectiveMorphism _ hc'
  have := LocallyOfFiniteType.isLocallyNoetherian c
  let T : Variety k := ⟨i.image,c ≫ X.toSpec,quasiProjective_comp (X := X) c hc'⟩
  have he : i.toImage ≫ c = X.S.fromSpecStalk (genericPoint X.S) := by
    unfold c; rw [← Category.assoc,i.toImage_imageι,hi]
  have hb := birational_of_section i.toImage c (by rw [he]; exact genericBirational X)
  obtain ⟨a,ha⟩ := modification_of_birational (T := T) (X := X) c ⟨hc',rfl⟩ hb
  obtain ⟨Y,b,hy,hb'⟩ := normalization T
  let g := compose a b
  let j := b.f ≫ i.imageι
  have hj : j ≫ π = g.f := by
    change (b.f ≫ i.imageι) ≫ π = b.f ≫ a.f
    rw [ha,Category.assoc]
  obtain ⟨u,hu⟩ := liftStalk g hx x hc
  refine ⟨Y,hy,g,j,by unfold j; infer_instance,hj,u,?_⟩
  have h' : (e ≫ u ≫ b.f) ≫ c = X.S.fromSpecStalk (genericPoint X.S) := by
    rw [Category.assoc,Category.assoc,← ha]
    change e ≫ u ≫ g.f = _
    rw [hu]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  have hg := uniqueGeneric c hb (e ≫ u ≫ b.f) i.toImage h' he
  refine ext_of_isDominant_of_isSeparated π (by rw [Category.assoc,hj,hu,ht]) e ?_
  change e ≫ u ≫ b.f ≫ i.imageι = i
  rw [← Category.assoc u,← Category.assoc e,hg,i.toImage_imageι]

theorem ambient (hx : IsNormal X.S) (hz : IsNormal Z.S) (f : Z.S ⟶ X.S)
    (hf : IsProjectiveMorphism f) (hk : f ≫ X.toSpec = Z.toSpec)
    (hc : Order.coheight (f (genericPoint Z.S)) = 1)
    (hs : Function.Surjective (f.stalkMap (genericPoint Z.S))) :
    ∃ (Y : Variety k) (_ : IsNormal Y.S) (g : Modification Y X)
      (L' : Prime Y) (ν : Normalization L' Z),
      g.f L'.val = f (genericPoint Z.S) ∧ IsClosedImmersion ν.ι ∧ ν.ι ≫ g.f = f := by
  obtain ⟨n,i,hi,he⟩ := hf
  let x := f (genericPoint Z.S)
  let φ := f.stalkMap (genericPoint Z.S)
  let q := Z.S.fromSpecStalk (genericPoint Z.S)
  have := isProper_projectiveSpaceOver n X.S
  have := LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceOver n X.S ↘ X.S)
  obtain ⟨t,ht,ht'⟩ := coordinates (Z := Z) φ hs (X.S.fromSpecStalk x) (q ≫ i)
    (by rw [Category.assoc,he,Scheme.SpecMap_stalkMap_fromSpecStalk])
  obtain ⟨Y,hy,g,j,hj,hgj,u,hu⟩ := normalizedGraph hx x hc t ht
  obtain ⟨a,ha,haj⟩ := extendFinite (Z := Z) (Y := Y) hz i j (Spec.map φ ≫ u)
    (by rw [Category.assoc,hu,ht'])
  have hag : a ≫ g.f = f := by rw [← hgj,← Category.assoc,haj,he]
  have hga : g.f (a (genericPoint Z.S)) = f (genericPoint Z.S) := by
    rw [← Scheme.Hom.comp_apply,hag]
  let L : Prime Y := ⟨a (genericPoint Z.S),coheight_one g hx _
    (by rw [hga]; exact hc)⟩
  have hak : a ≫ Y.toSpec = Z.toSpec := by
    rw [← g.projective.2,← Category.assoc,hag,hk]
  have hbir (s : Z.F) : ∃ b : Y.F, RestrictsFunction a b s := by
    obtain ⟨v,hv⟩ := a.stalkMap_surjective (genericPoint Z.S) s
    exact ⟨_,v,rfl,hv⟩
  exact ⟨Y,hy,g,L,⟨a,inferInstance,hz,hak,rfl,hbir⟩,hga,ha,hag⟩

theorem onPrime {S : Variety k} {L : Prime X} (ν : Normalization L S) (hx : IsNormal X.S)
    (hz : IsNormal Z.S) (r : Modification Z S) :
    ∃ (Y : Variety k) (_ : IsNormal Y.S) (g : Modification Y X)
      (L' : Prime Y) (ν' : Normalization L' Z),
      g.f L'.val = L.val ∧ IsClosedImmersion ν'.ι ∧ ν'.ι ≫ g.f = r.f ≫ ν.ι := by
  have hη : genericPoint Z.S ∈ genericPoints Z.S := by rw [genericPoints_eq_singleton]; rfl
  have hr := (birational r).bijOn.mapsTo hη
  rw [genericPoints_eq_singleton,Set.mem_singleton_iff] at hr
  have he : (r.f ≫ ν.ι) (genericPoint Z.S) = L.val := by
    rw [Scheme.Hom.comp_apply,hr,ν.generic]
  have := ν.finite
  have hp := IsProjectiveMorphism.comp r.projective.1 (finiteProjective (X := X) ν.ι)
  have hs : Function.Surjective ((r.f ≫ ν.ι).stalkMap (genericPoint Z.S)) := by
    rw [Scheme.Hom.stalkMap_comp]
    have hi := (birational r).isIso_stalkMap _ hη
    have ht : Function.Surjective (ν.ι.stalkMap (r.f (genericPoint Z.S))) := by
      rw [hr]
      intro b
      obtain ⟨_,t,_,ht⟩ := ν.birational b
      exact ⟨t,ht⟩
    exact (ConcreteCategory.bijective_of_isIso (r.f.stalkMap (genericPoint Z.S))).2.comp ht
  simpa only [he] using ambient hx hz (r.f ≫ ν.ι) hp
    (by rw [Category.assoc,ν.overK,r.projective.2]) (by rw [he]; exact L.property) hs

end BCHM.Comparison.Ambient
end
