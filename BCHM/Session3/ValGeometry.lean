module

public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SmoothClosedImmersionCoordinates
public import StacksFrontier.FieldTheory.PBasisRank
public import Mathlib.RingTheory.PowerSeries.Basic
public import BCHM.Session3.ValPrime
public import BCHM.Session3.ValMonomial
import StacksFrontier.FieldTheory.Separable.PerfectField
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FibreRegularity
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.HypersurfaceStalkRegular
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GoingDownNormal
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import StacksFrontier.RingTheory.Etale.MvPolynomialCriterion
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import BCHM.Session3.Lattices

/-! The reduced prime is smooth, and its map on stalks is the quotient by
any local equation for its prime divisor. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {J : Prime X}
open Bounded Bounded.Parameters

lemma Regular.smooth [PerfectField k] (hx : Regular X) : Smooth X.toSpec := by
  have := X.locallyFiniteType
  apply InfinitesimalLifting.smooth_of_forall_smoothAt
  intro x
  exact (smoothAt_iff_isRegularLocalRing_stalk X.toSpec x
    (by
      letI : Algebra k (X.S.residueField x) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
      exact Algebra.isTranscendentalSeparable_of_perfectField _ _)).mpr (hx x)

lemma prime_stalk_zero_iff (i : Y.S ⟶ X.S) (hx : Regular X)
    (hi : i (genericPoint Y.S) = J.val) (y : Y.S)
    (a : X.S.presheaf.stalk (i y)) (ha : a ≠ 0) :
    i.stalkMap y a = 0 ↔ 1 ≤ ord J (germ X _ a) := by
  obtain ⟨b,hb,he⟩ := Session1.restrict_germ i y a
  have hb' : b ≠ 0 := fun h => Scheme.algebraMap_functionField_ne_zero ha
    (hb.symm.trans (by rw [h,map_zero]))
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (i (genericPoint Y.S))) :=
    hi.symm ▸ primeStalkDVR hx.normal J
  rw [ord,← hi,← hb,← Scheme.mem_maximalIdeal_iff_one_le_ord hb',
    IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    ← isUnit_map_iff (i.stalkMap (genericPoint Y.S)).hom,he,isUnit_iff_ne_zero,not_not,
    map_eq_zero_iff _ (IsFractionRing.injective _ _)]

lemma prime_stalk_kernel (i : Y.S ⟶ X.S) (hx : Regular X)
    (hi : i (genericPoint Y.S) = J.val) (y : Y.S)
    (t : X.S.presheaf.stalk (i y)) (ht : LocalEquation J.divisor (i y) (germ X _ t)) :
    RingHom.ker (i.stalkMap y).hom = Ideal.span {t} := by
  obtain ⟨V,hV,ht',he⟩ := ht
  have hs : J.val ⤳ i y := hi ▸ (genericPoint_specializes y).map i.continuous
  have ho : ord J (germ X _ t) = 1 := by
    have h := he J (hs.mem_open V.isOpen hV)
    simpa [Prime.divisor] using h.symm
  apply le_antisymm
  · intro a ha
    by_cases ha0 : a = 0
    · rw [ha0];exact Ideal.zero_mem _
    have hf := Scheme.algebraMap_functionField_ne_zero ha0
    have hr : Tube.AtPoint X (i y) (germ X _ a / germ X _ t) := by
      apply Tube.atPoint_of_generizations hx.normal
      intro E hE
      rw [ord,Scheme.ord_div _ hf ht',sub_nonneg]
      by_cases h : J = E
      · subst E
        exact ho.trans_le ((prime_stalk_zero_iff i hx hi y a ha0).mp ha)
      have hzero : ord E (germ X _ t) = 0 := by
        simpa [Prime.divisor,h] using (he E (hE.mem_open V.isOpen hV)).symm
      obtain ⟨U,hU,hu⟩ := Tube.atPoint_open (i y) (germ X _ a) ⟨_,rfl⟩
      have := primeStalkDVR hx.normal E
      exact hzero.trans_le ((Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
        (hu _ (hE.mem_open U.isOpen hU)))
    obtain ⟨b,hb⟩ := hr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b,IsFractionRing.injective _ X.S.functionField ?_⟩
    exact (by rw [map_mul,mul_comm]; exact ((div_eq_iff ht').mp hb.symm))
  · rw [Ideal.span_singleton_le_iff_mem]
    have ht0 : t ≠ 0 := fun h => ht' (by rw [h,map_zero])
    exact (prime_stalk_zero_iff i hx hi y t ht0).mpr ho.ge

lemma parameter_not_sq {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {r : ℕ} (t : Fin r → R) (hr : ringKrullDim R = r)
    (ht : Ideal.span (Set.range t) = maximalIdeal R) (i : Fin r) :
    t i ∉ maximalIdeal R ^ 2 := by
  let d := fun _ : Fin r => 1
  have hd : ∀ i, 0 < d i := fun _ => one_pos
  have hh := (Filtered.parameter_order ht hr hd i)
  intro h
  rw [sq,← Filtered.one ht hd] at h
  have hh' : 2 ≤ Filtered.order t d (t i) :=
    (Filtered.order_iff ht _ hh.1).mpr
      ((show heavier t d 1 * heavier t d 1 ≤ heavier t d 2 from Ideal.mul_le.mpr
        fun _ h₁ _ h₂ => Filtered.mul h₁ h₂) h)
  rw [hh.2] at hh'
  exact (show ¬2 ≤ d i by decide) hh'

abbrev reducedPrime (J : Prime X) : Variety k where
  S := (PrimeDivisor.ofCoheightOne J.val J.property).idealSheaf.subscheme
  toSpec := (PrimeDivisor.ofCoheightOne J.val J.property).idealSheaf.subschemeι ≫ X.toSpec
  integral := (PrimeDivisor.ofCoheightOne J.val J.property).integral
  noetherian := LocallyOfFiniteType.isLocallyNoetherian
    (PrimeDivisor.ofCoheightOne J.val J.property).idealSheaf.subschemeι
  quasiProjective := by
    obtain ⟨n,i,hi,hq,he⟩ := X.quasiProjective
    let h := (PrimeDivisor.ofCoheightOne J.val J.property).idealSheaf.subschemeι
    exact ⟨n,h ≫ i,inferInstance,inferInstance,by rw [Category.assoc,he]⟩

abbrev primeInclusion (J : Prime X) : (reducedPrime J).S ⟶ X.S :=
  (PrimeDivisor.ofCoheightOne J.val J.property).idealSheaf.subschemeι

lemma primeInclusion_range (J : Prime X) : Set.range (primeInclusion J) = J.locus := by
  unfold primeInclusion
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Stacks.Chow.coe_support_integralComponentAt J.val

lemma SmoothPrime.regular (hx : Regular X) (hj : SmoothPrime J) : Regular (reducedPrime J) := by
  let i := primeInclusion J
  have := (reducedPrime J).integral
  have : IsClosedImmersion i := by unfold i primeInclusion; infer_instance
  have hi : i (genericPoint (reducedPrime J).S) = J.val :=
    PrimeDivisor.genericPoint_ofCoheightOne J.val J.property
  intro y
  have := hx (i y)
  have hy : i y ∈ J.locus := by rw [← primeInclusion_range];exact Set.mem_range_self y
  obtain ⟨hr,n,t,hd,hs,j,_,he⟩ := hj _ hy
  let P : {P : Prime X // J.divisor P ≠ 0 ∧ i y ∈ P.locus} :=
    ⟨J,by simp [Prime.divisor],hy⟩
  have hmem : t (j P) ∈ maximalIdeal (X.S.presheaf.stalk (i y)) :=
    hs ▸ Ideal.subset_span (Set.mem_range_self _)
  exact isRegularLocalRing_stalk_of_ker_stalkMap_eq_span_singleton i y hmem
    (parameter_not_sq t hd hs (j P)) (prime_stalk_kernel i hx hi y _ (he P))

end BCHM.Graphs
end
end

/-! Étale neighbourhoods of smooth closed subschemes. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {J : Prime X}

namespace LocalChart

abbrev pr₁ (S : Scheme.{u}) (m n : ℕ) :=
  AffineSpace.reindex (fun i : ULift.{u} (Fin m) => ULift.up (Fin.castAdd n i.down)) S

abbrev pr₂ (S : Scheme.{u}) (m n : ℕ) :=
  AffineSpace.reindex (fun i : ULift.{u} (Fin n) => ULift.up (Fin.natAdd m i.down)) S

theorem smooth_pr₁ (S : Scheme.{u}) (m n : ℕ) : Smooth (pr₁ S m n) := by
  have pb : IsPullback (pr₁ S m n) (pr₂ S m n)
      (AffineSpace (ULift.{u} (Fin m)) S ↘ S)
      (AffineSpace (ULift.{u} (Fin n)) S ↘ S) := by
    apply IsPullback.mk' (by simp [pr₁, pr₂, AffineSpace.reindex_over])
    · intro T f g h₁ h₂
      apply AffineSpace.hom_ext
      · have h := congrArg (fun l => l ≫ (AffineSpace (ULift.{u} (Fin m)) S ↘ S)) h₁
        simpa [pr₁,AffineSpace.reindex_over] using h
      · rintro ⟨i⟩
        refine Fin.addCases (m := m) (n := n) ?_ ?_ i
        · intro j
          have h := congrArg (fun l => l.appTop (AffineSpace.coord S
            (ULift.up j : ULift.{u} (Fin m)))) h₁
          simpa only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,pr₁,AffineSpace.reindex_appTop_coord] using h
        · intro j
          have h := congrArg (fun l => l.appTop (AffineSpace.coord S
            (ULift.up j : ULift.{u} (Fin n)))) h₂
          simpa only [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,pr₂,AffineSpace.reindex_appTop_coord] using h
    · intro T f g h
      let u := f ≫ (AffineSpace (ULift.{u} (Fin m)) S ↘ S)
      let a (i : ULift.{u} (Fin (m+n))) : Γ(T, ⊤) :=
        Fin.addCases (fun j => f.appTop (AffineSpace.coord S (ULift.up j)))
          (fun j => g.appTop (AffineSpace.coord S (ULift.up j))) i.down
      refine ⟨AffineSpace.homOfVector u a, ?_, ?_⟩
      · apply AffineSpace.hom_ext
        · simp [u,pr₁,AffineSpace.reindex_over]
        · intro i
          rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
          simp only [a,pr₁,AffineSpace.reindex_appTop_coord,AffineSpace.homOfVector_appTop_coord]
          simp
      · apply AffineSpace.hom_ext
        · simpa [u,pr₂,AffineSpace.reindex_over] using h
        · intro i
          rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply]
          simp only [a,pr₂,AffineSpace.reindex_appTop_coord,AffineSpace.homOfVector_appTop_coord]
          simp
  exact MorphismProperty.of_isPullback pb.flip (smooth_affineSpace_over _ _)

theorem subspace_pr₁ (S : Scheme.{u}) (m n : ℕ) :
    coordinateSubspaceEmbedding S m n ≫ pr₁ S m n = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · simp [coordinateSubspaceEmbedding,pr₁,AffineSpace.reindex_over]
    rfl
  · intro i
    unfold pr₁
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
      AffineSpace.reindex_appTop_coord,coordinateSubspaceEmbedding_firstCoordinate]
    rfl

theorem projection {S X Y : Scheme.{u}} (f : X ⟶ S) (i : Y ⟶ X)
    [IsClosedImmersion i] [Smooth f] [Smooth (i ≫ f)] (y : Y) :
    ∃ (V : X.Opens) (_ : i y ∈ V) (B : Scheme.{u}) (p : V.toScheme ⟶ B)
      (q : B ⟶ S), Smooth p ∧ Etale ((i ∣_ V) ≫ p) ∧ p ≫ q = V.ι ≫ f := by
  obtain ⟨m,n,V,hy,π,q,hπ,he,hpb⟩ :=
    exists_etale_coordinateSubspaceEmbedding_isPullback f i y
  have := smooth_pr₁ S m n
  refine ⟨V,hy,_,π ≫ pr₁ S m n,(AffineSpace (ULift.{u} (Fin m)) S ↘ S),
    inferInstance,?_,?_⟩
  · have hq : Etale q := MorphismProperty.of_isPullback hpb hπ
    rw [← Scheme.Hom.resLE_eq_morphismRestrict]
    rw [← Category.assoc,hpb.w,Category.assoc,subspace_pr₁,Category.comp_id]
    exact hq
  · unfold pr₁
    rw [Category.assoc,AffineSpace.reindex_over]
    exact he

theorem remove_complement {X Y M : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (φ : M ⟶ X) [Etale φ] (j : Y ⟶ M) (hj : j ≫ φ = i) :
    ∃ V : M.Opens, Set.range j = (φ ⁻¹' Set.range i) ∩ (V : Set M) := by
  let e := pullback.lift j (𝟙 Y) (show j ≫ φ = 𝟙 _ ≫ i by simpa using hj)
  have he : e ≫ pullback.snd φ i = 𝟙 _ := pullback.lift_snd _ _ _
  have : Etale (e ≫ pullback.snd φ i) := by rw [he]; infer_instance
  have := Etale.of_comp e (pullback.snd φ i)
  have hc := (pullback.fst φ i).isClosedEmbedding.isClosedMap _
    e.isOpenMap.isOpen_range.isClosed_compl
  refine ⟨⟨_,hc.isOpen_compl⟩,?_⟩
  ext z
  have h : ∀ y, pullback.fst φ i (e y) = j y := by
    intro y
    rw [← Scheme.Hom.comp_apply,show e ≫ _ = j from pullback.lift_fst _ _ _]
  constructor
  · rintro ⟨y,rfl⟩
    constructor
    · exact ⟨y,by rw [← Scheme.Hom.comp_apply,hj]⟩
    · rintro ⟨t,ht,ht'⟩
      exact ht ⟨y,(pullback.fst φ i).isClosedEmbedding.injective ((h y).trans ht'.symm)⟩
  · rintro ⟨⟨y,hy⟩,hz⟩
    obtain ⟨w,hw,-⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := φ) (g := i) z y hy.symm
    obtain ⟨v,rfl⟩ : w ∈ Set.range e := by
      by_contra hv
      exact hz ⟨w,hv,hw⟩
    exact ⟨v,(h v).symm.trans hw⟩

end LocalChart
end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {J : Prime X}

namespace LocalChart

lemma affine_neighbourhood {M : Scheme.{u}} (f : M ⟶ Spec (.of k)) [Smooth f] (x : M) :
    ∃ (Z : Variety k) (m : Z.S ⟶ M) (_ : IsOpenImmersion m),
      m ≫ f = Z.toSpec ∧ x ∈ Set.range m ∧ Regular Z := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNormal M := by
    refine ⟨fun y => ?_,fun y => ?_⟩
    · have := isRegularLocalRing_stalk_of_smooth_over_field f y
      exact IsRegularLocalRing.isDomain _
    · have := isRegularLocalRing_stalk_of_smooth_over_field f y
      have := IsRegularLocalRing.isDomain (M.presheaf.stalk y)
      have := IsRegularLocalRing.uniqueFactorizationMonoid (M.presheaf.stalk y)
      infer_instance
  obtain ⟨ι, W, _, hW, ⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct_integral_normal M).mp
    inferInstance
  obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk W).surjective (e.hom.base x)
  let g := Sigma.ι W i ≫ e.inv
  have hg : g z = x := by
    change e.inv.base ((Sigma.ι W i).base z) = x
    rw [← sigmaMk_mk, hz]
    change (e.hom ≫ e.inv).base x = x
    rw [e.hom_inv_id]
    rfl
  obtain ⟨U, hzU⟩ := (W i).isBasis_affineOpens.isOpenCover.exists_mem z
  let T : (W i).Opens := U.val
  let m := T.ι ≫ g
  have := hW i
  have : IsAffine T.toScheme := U.property
  have : Nonempty T.toScheme := ⟨⟨z,hzU⟩⟩
  have : IsIntegral T.toScheme := isIntegral_of_isOpenImmersion T.ι
  have := LocallyOfFiniteType.isLocallyNoetherian (m ≫ f)
  have hq : Stacks.HProjective.IsHQuasiProjective (m ≫ f) := by
    apply isHQuasiProjective_of_isQuasiProjective_of_isAffineBase
    apply (isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mpr
    exact Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom _ inferInstance
  let Z : Variety k := ⟨T.toScheme,m ≫ f,hq⟩
  exact ⟨Z,m,inferInstance,rfl,⟨⟨z,hzU⟩,hg⟩,
    isRegularLocalRing_stalk_of_smooth_over_field (m ≫ f)⟩

lemma induced_etale (f : Y.S ⟶ X.S) [Etale f] :
    ∃ a : X.F →+* Y.F, InducedField f a := by
  apply induced_generic
  have hg : genericPoint X.S ∈ Set.range f :=
    ((genericPoint_spec X.S).mem_open_set_iff f.isOpenMap.isOpen_range).mpr
      ⟨_,Set.mem_univ _,Set.mem_range_self (genericPoint Y.S)⟩
  obtain ⟨z,hz⟩ := hg
  have hs := (genericPoint_specializes z).map f.continuous
  rw [hz] at hs
  exact (hs.antisymm (genericPoint_specializes _)).eq

/-- Restriction of a smooth retraction to a pointed integral étale neighbourhood. -/
lemma shrink {M : Scheme.{u}} (Y : Variety k) (x : Y.S)
    (i : Y.S ⟶ X.S) [IsImmersion i] (hi : i ≫ X.toSpec = Y.toSpec)
    (V : X.S.Opens) (hV : Set.range i = J.locus ∩ (V : Set X.S))
    (hr : Regular Y) (φ : M ⟶ X.S) [Etale φ] (π : M ⟶ Y.S) [Smooth π]
    (hb : π ≫ Y.toSpec = φ ≫ X.toSpec) (j : Y.S ⟶ M)
    (hs : j ≫ π = 𝟙 _) (hl : j ≫ φ = i)
    (R : M.Opens) (hR : Set.range j = (φ ⁻¹' J.locus) ∩ (R : Set M))
    [Smooth X.toSpec] (hx : Regular X) :
    ∃ U : PrimeChart J, i x ∈ Set.range U.i ∧ Nonempty (Tube U) := by
  obtain ⟨Z,m,hm,hk,hmx,hrz⟩ := affine_neighbourhood (φ ≫ X.toSpec) (j x)
  obtain ⟨W,t,hW,ht⟩ := hx.primeCartier J (i x)
  let T : Y.S.Opens := (j ⁻¹ᵁ (R ⊓ m.opensRange)) ⊓ (i ⁻¹ᵁ W)
  have hxT : x ∈ T :=
    ⟨⟨((Set.ext_iff.mp hR _).mp ⟨x,rfl⟩).2,hmx⟩,hW⟩
  obtain ⟨_,⟨S₀,hS,rfl⟩,hy,hsub⟩ := Y.S.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
  let S : Y.S.Opens := S₀
  have : Nonempty S := ⟨⟨x,hy⟩⟩
  obtain ⟨B,hB,hS'⟩ := i.isEmbedding.isInducing.isOpen_iff.mp S.isOpen
  let V' := V ⊓ W ⊓ (⟨B,hB⟩ : X.S.Opens)
  have hV' : Set.range (S.ι ≫ i) = J.locus ∩ (V' : Set X.S) := by
    ext z
    constructor
    · rintro ⟨s,rfl⟩
      have h : i s.val ∈ J.locus ∩ (V : Set X.S) := by rw [← hV];exact Set.mem_range_self _
      exact ⟨h.1,⟨h.2,(hsub s.property).2⟩,(Set.ext_iff.mp hS' _).mpr s.property⟩
    · rintro ⟨hz,⟨hv,_⟩,hb⟩
      obtain ⟨s,rfl⟩ := (show z ∈ Set.range i by rw [hV];exact ⟨hz,hv⟩)
      exact ⟨⟨s,(Set.ext_iff.mp hS' s).mp hb⟩,rfl⟩
  let U : PrimeChart J := {
    S := openPart Y S
    regular := openPart_regular hr S
    affine := hS
    i := S.ι ≫ i
    immersion := by infer_instance
    overK := by rw [Category.assoc,hi]
    V := V'
    image := hV'
    t := t
    cuts := ⟨ht.1,fun P h => ht.2 P h.1.2⟩ }
  let O := (m ⁻¹ᵁ R) ⊓ ((m ≫ π) ⁻¹ᵁ S)
  let u := O.ι ≫ m
  let p := (m ≫ π).resLE S O inf_le_right
  have hp : p ≫ S.ι = u ≫ π := by
    unfold u p
    rw [Category.assoc,Scheme.Hom.resLE_comp_ι]
  have : Smooth p := by unfold p;infer_instance
  have hj : Set.range (S.ι ≫ j) ⊆ Set.range u := by
    rintro z ⟨s,rfl⟩
    obtain ⟨w,hw⟩ : j s.val ∈ Set.range m := (hsub s.property).1.2
    have hw' : w ∈ O := by
      change m w ∈ R ∧ π (m w) ∈ S
      rw [hw,← Scheme.Hom.comp_apply,hs]
      exact ⟨(hsub s.property).1.1,s.property⟩
    exact ⟨⟨w,hw'⟩,hw⟩
  let l := IsOpenImmersion.lift u (S.ι ≫ j) hj
  have hcomp : l ≫ u = S.ι ≫ j := IsOpenImmersion.lift_fac _ _ _
  have hsec : l ≫ p = 𝟙 _ := by
    rw [← cancel_mono S.ι,Category.assoc,hp,← Category.assoc,hcomp,Category.assoc,hs]
    simp
  have : Nonempty O := ⟨l ⟨x,hy⟩⟩
  let Z' := openPart Z O
  obtain ⟨a,ha⟩ := induced_etale (Y := Z') (X := X) (u ≫ φ)
  obtain ⟨b,hb'⟩ := induced_generic (W := Z') (X := U.S) p (by
    have h : genericPoint O.toScheme ⤳ l (genericPoint S.toScheme) := genericPoint_specializes _
    have h' := h.map p.continuous
    rw [← Scheme.Hom.comp_apply,hsec] at h'
    exact (h'.antisymm (genericPoint_specializes _)).eq)
  have hK : (u ≫ φ) ≫ X.toSpec = Z'.toSpec := by
    change ((O.ι ≫ m) ≫ φ) ≫ X.toSpec = O.ι ≫ Z.toSpec
    rw [Category.assoc,Category.assoc,hk]
  refine ⟨U,⟨⟨x,hy⟩,rfl⟩,⟨⟨Z',openPart_regular hrz O,u ≫ φ,hK,inferInstance,p,
    inferInstance,?_,l,hsec,?_,?_,a,b,ha,hb'⟩⟩⟩
  · change p ≫ S.ι ≫ Y.toSpec = _
    rw [← Category.assoc,hp,Category.assoc,hb,← Category.assoc,hK]
  · rw [← Category.assoc,hcomp,Category.assoc,hl]
  · ext z
    have hcomp' (s : S.toScheme) : u (l s) = j s.val := by
      rw [← Scheme.Hom.comp_apply,hcomp]
      rfl
    constructor
    · rintro ⟨s,rfl⟩
      change φ (u (l s)) ∈ J.locus
      rw [hcomp',← Scheme.Hom.comp_apply,hl]
      exact ((Set.ext_iff.mp hV _).mp ⟨_,rfl⟩).1
    · intro hz
      obtain ⟨y,hy⟩ : u z ∈ Set.range j := (Set.ext_iff.mp hR _).mpr ⟨hz,z.property.1⟩
      have hy' : y ∈ S := by
        have hh : π (u z) ∈ S := z.property.2
        rw [← hy,← Scheme.Hom.comp_apply,hs] at hh
        exact hh
      exact ⟨⟨y,hy'⟩,u.isOpenEmbedding.injective ((hcomp' _).trans hy)⟩

end LocalChart
end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k} {J : Prime X}

namespace LocalChart
lemma on_prime [PerfectField k] (hx : Regular X) (hj : SmoothPrime J)
    (x : X.S) (h : x ∈ J.locus) :
    ∃ U : PrimeChart J, x ∈ Set.range U.i ∧ Nonempty (Tube U) := by
  let i := primeInclusion J
  obtain ⟨y,rfl⟩ := (show x ∈ Set.range i by rw [primeInclusion_range]; exact h)
  have := hx.smooth
  have : Smooth (i ≫ X.toSpec) := (hj.regular hx).smooth
  obtain ⟨V,hy,B,p,q,hp,he,hpq⟩ := projection X.toSpec i y
  let W := i ⁻¹ᵁ V
  have : Nonempty W := ⟨⟨y,hy⟩⟩
  let Z := openPart (reducedPrime J) W
  let j : Z.S ⟶ V.toScheme := i ∣_ V
  have : IsClosedImmersion j := MorphismProperty.of_isPullback
    (isPullback_morphismRestrict i V).flip (inferInstance : IsClosedImmersion i)
  have hj' : j ≫ V.ι = W.ι ≫ i := morphismRestrict_ι i V
  let f := j ≫ p
  have hf : f ≫ q = Z.toSpec := by
    change (j ≫ p) ≫ q = W.ι ≫ i ≫ X.toSpec
    rw [Category.assoc,hpq,← Category.assoc,hj',Category.assoc]
  let M := pullback p f
  let g : M ⟶ V.toScheme := pullback.fst _ _
  let π : M ⟶ Z.S := pullback.snd _ _
  let s := pullback.lift j (𝟙 Z.S) (show j ≫ p = 𝟙 Z.S ≫ f by simp [f])
  have hs : s ≫ π = 𝟙 _ := pullback.lift_snd _ _ _
  have hl : s ≫ g = j := pullback.lift_fst _ _ _
  obtain ⟨R,hR⟩ := remove_complement j g s hl
  have hJ : Set.range (j ≫ V.ι) = J.locus ∩ (V : Set X.S) := by
    rw [hj']
    ext t
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(Set.ext_iff.mp (primeInclusion_range J) _).mp ⟨_,rfl⟩,z.property⟩
    · rintro ⟨ht,hv⟩
      obtain ⟨z,rfl⟩ := (Set.ext_iff.mp (primeInclusion_range J) _).mpr ht
      exact ⟨⟨z,hv⟩,rfl⟩
  have hj'' : Set.range j = V.ι ⁻¹' J.locus := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ((Set.ext_iff.mp hJ _).mp ⟨w,rfl⟩).1
    · intro hz
      obtain ⟨y,hy⟩ := (Set.ext_iff.mp hJ _).mpr ⟨hz,z.property⟩
      exact ⟨y,V.ι.isOpenEmbedding.injective hy⟩
  rw [hj''] at hR
  have hb : π ≫ Z.toSpec = (g ≫ V.ι) ≫ X.toSpec := by
    have hpg : g ≫ p = π ≫ f := pullback.condition
    rw [← hf,← Category.assoc,← hpg,Category.assoc,hpq,Category.assoc]
  have hi : (j ≫ V.ι) ≫ X.toSpec = Z.toSpec := by
    rw [hj',Category.assoc]
  have hxy : (j ≫ V.ι) (⟨y,hy⟩ : Z.S) = i y := by rw [hj'];rfl
  rw [← hxy]
  exact shrink Z ⟨y,hy⟩ (j ≫ V.ι) hi V hJ
    (openPart_regular (hj.regular hx) W) (g ≫ V.ι) π hb s hs
    (by rw [← Category.assoc,hl]) R hR hx

end LocalChart
end BCHM.Graphs
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {X : Variety k} {J : Prime X}
  {p : ℕ} [ch : CharP k p]

include alg ch in
-- @supports val:res-A
-- @proof val:tube | 7241 | research
/-- Near any point of a smooth prime there is an étale neighbourhood
with a smooth retraction to an affine open of the prime and a section
identifying the whole inverse image of the prime. -/
theorem localTube (hp : p.Prime) (hx : Regular X) (hj : SmoothPrime J)
    (x : X.S) (h : x ∈ J.locus) :
    ∃ U : PrimeChart J, x ∈ Set.range U.i ∧ Nonempty (Tube U) := by
  exact LocalChart.on_prime hx hj x h

end BCHM.Graphs
end
end

/-! A differential coordinate system admits arbitrary formally prescribed
jets. Its generic monomials are a basis over the p-th powers. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing KaehlerDifferential
open scoped Classical TensorProduct PowerSeries
universe u
namespace BCHM.Graphs.Expansion
variable {k R S F : Type u} [Field k] [CommRing R] [CommRing S] [Field F]
variable [Algebra k R] [Algebra k S] [Algebra k F]
variable {n : ℕ}

lemma formally_etale [Algebra.FormallySmooth k R] (t : Fin n → R)
    (hs : Submodule.span R (Set.range fun i => D k R (t i)) = ⊤)
    (hi : LinearIndependent R (fun i => D k R (t i))) :
    letI := (MvPolynomial.aeval (R := k) t).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (Fin n) k) R := by
  let A := MvPolynomial (Fin n) k
  let := (MvPolynomial.aeval (R := k) t).toRingHom.toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun z =>
    ((MvPolynomial.aeval (R := k) t).commutes z).symm
  have hX (i : Fin n) : algebraMap A R (MvPolynomial.X i) = t i := MvPolynomial.aeval_X _ _
  let b := Algebra.TensorProduct.basis R (mvPolynomialBasis k (Fin n))
  have he : mapBaseChange k A R ∘ b = fun i => D k R (t i) := by
    funext i
    simp [b,Algebra.TensorProduct.basis_apply,mvPolynomialBasis_apply,hX,A]
  have hb : Function.Bijective (mapBaseChange k A R) := by
    exact LinearMap.bijective_of_linearIndependent_of_span_eq_top b.span_eq
      (by rwa [he]) (by rwa [he])
  have h0 := hb.2
  rw [← LinearMap.range_eq_top, ← LinearMap.exact_iff.mp (exact_mapBaseChange_map k A R),
    LinearMap.ker_eq_top] at h0
  refine (Algebra.formallyEtale_iff A R).mpr
    ⟨subsingleton_of_forall_eq 0 (fun x => by
      obtain ⟨u, rfl⟩ := KaehlerDifferential.map_surjective k A R x
      rw [h0, LinearMap.zero_apply]),
      subsingleton_of_forall_eq 0 fun z => ?_⟩
  have : Subsingleton (Algebra.H1Cotangent k R) :=
    Algebra.FormallySmooth.subsingleton_h1Cotangent
  obtain ⟨w, hw⟩ := (Algebra.H1Cotangent.exact_map_δ k A R z).mp
    (hb.1 (by rw [(Algebra.H1Cotangent.exact_δ_mapBaseChange k A R _).mpr ⟨z, rfl⟩, map_zero]))
  rw [← hw,Subsingleton.elim w 0,map_zero]

lemma series_lift [Algebra.FormallySmooth k R] (t : Fin n → R)
    (hs : Submodule.span R (Set.range fun i => D k R (t i)) = ⊤)
    (hi : LinearIndependent R (fun i => D k R (t i)))
    (r : R →ₐ[k] S) (z : Fin n → PowerSeries S)
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = r (t i)) :
    ∃ e : R →+* PowerSeries S, (∀ a, PowerSeries.constantCoeff (e a) = r a) ∧
      ∀ i, e (t i) = z i := by
  let A := MvPolynomial (Fin n) k
  let := (MvPolynomial.aeval (R := k) t).toRingHom.toAlgebra
  let := (MvPolynomial.aeval (R := k) z).toRingHom.toAlgebra
  have := formally_etale t hs hi
  let I : Ideal (PowerSeries S) := Ideal.span {PowerSeries.X}
  let g := (Ideal.Quotient.mk I).comp (PowerSeries.C.comp r.toRingHom)
  have hC (y : PowerSeries S) :
      Ideal.Quotient.mk I (PowerSeries.C (PowerSeries.constantCoeff y)) =
      Ideal.Quotient.mk I y := by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    rw [PowerSeries.X_dvd_iff,map_sub,PowerSeries.constantCoeff_C,sub_self]
  have he : g.comp (algebraMap A R) = algebraMap A (PowerSeries S ⧸ I) := by
    rw [IsScalarTower.algebraMap_eq A (PowerSeries S) (PowerSeries S ⧸ I)]
    apply MvPolynomial.ringHom_ext
    · intro c
      change Ideal.Quotient.mk I (PowerSeries.C (r ((MvPolynomial.aeval t) (MvPolynomial.C c)))) =
        Ideal.Quotient.mk I ((MvPolynomial.aeval z) (MvPolynomial.C c))
      rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C,r.commutes,PowerSeries.algebraMap_apply]
    · intro i
      change Ideal.Quotient.mk I (PowerSeries.C (r ((MvPolynomial.aeval t) (MvPolynomial.X i)))) =
        Ideal.Quotient.mk I ((MvPolynomial.aeval z) (MvPolynomial.X i))
      rw [MvPolynomial.aeval_X,MvPolynomial.aeval_X,← hz,hC]
  let f : R →ₐ[A] PowerSeries S ⧸ I := {toRingHom := g, commutes' := fun a => DFunLike.congr_fun he a}
  obtain ⟨e,he'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨e.toRingHom,fun a => ?_,fun i => ?_⟩
  · have h : Ideal.Quotient.mk I (e a) = Ideal.Quotient.mk I (PowerSeries.C (r a)) :=
      DFunLike.congr_fun he' a
    have h' := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
    rw [map_sub,PowerSeries.constantCoeff_C,sub_eq_zero] at h'
    exact h'
  · have h := e.commutes (MvPolynomial.X i)
    change e (MvPolynomial.aeval (R := k) t (MvPolynomial.X i)) =
      MvPolynomial.aeval (R := k) z (MvPolynomial.X i) at h
    rwa [MvPolynomial.aeval_X,MvPolynomial.aeval_X] at h

lemma powers [PerfectField k] {p : ℕ} [CharP k p] [CharP F p] (hp : p.Prime)
    (t : Fin n → F) (h : LinearIndependent F (fun i => D k F (t i)))
    (hs : Submodule.span F (Set.range fun i => D k F (t i)) = ⊤) :
    ∀ a : F, ∃! b : (Fin n → Fin p) → F,
      a = ∑ i, (∏ j, (t j)^(i j).val) * b i ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hB := (pBasis_iff_basis_differentials (k := k) t p).mpr ⟨h,hs.ge⟩
  let L := compositumFrobenius k F p
  let b := hB.basis.reindex (boundedExpEquivPi p)
  let u := fun z : F => (⟨z^p,by
    unfold L
    rw [compositumFrobenius_eq_fieldRange_frobenius]
    exact RingHom.mem_fieldRange.mpr ⟨z,rfl⟩⟩ : L)
  have inj : Function.Injective u := fun x y h => frobenius_inj F p (congrArg Subtype.val h)
  have surj : Function.Surjective u := by
    intro y
    have hy : y.val ∈ (frobenius F p).fieldRange :=
      (congrArg (fun S : Subfield F => y.val ∈ S)
        (compositumFrobenius_eq_fieldRange_frobenius k F p)).mp y.property
    obtain ⟨x,hx⟩ := RingHom.mem_fieldRange.mp hy
    exact ⟨x,Subtype.ext hx⟩
  have hb (i : Fin n → Fin p) : b i = ∏ j, (t j)^(i j).val := by
    unfold b
    rw [Module.Basis.reindex_apply,hB.basis_apply,monomialFamily_apply]
    unfold monomialPow
    rw [Finsupp.prod_fintype _ _ (by simp)]
    refine Finset.prod_congr rfl fun j _ => ?_
    change t j ^ ((Finsupp.equivFunOnFinite.symm fun l => (i l).val) j) = t j ^ (i j).val
    simp
  have he (c : (Fin n → Fin p) → F) :
      b.equivFun.symm (fun i => u (c i)) = ∑ i, (∏ j, (t j)^(i j).val) * c i ^ p := by
    rw [b.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb]
    exact mul_comm _ _
  intro a
  choose c hc using fun i => surj (b.equivFun a i)
  refine ⟨c,?_,?_⟩
  · change a = ∑ i, (∏ j, (t j)^(i j).val) * c i ^ p
    rw [← he]
    simp [hc]
  · intro d hd
    change a = ∑ i, (∏ j, (t j)^(i j).val) * d i ^ p at hd
    rw [← he] at hd
    funext i
    apply inj
    rw [hc,hd,LinearEquiv.apply_symm_apply]

end BCHM.Graphs.Expansion
end
end

/-! Passing from the lift of the stalk to a Laurent expansion on the field. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X : Variety k} {J : Prime X}
variable {U : PrimeChart J} {ξ : U.S.S}

lemma PrimeChart.generic_image (U : PrimeChart J) :
    U.i (genericPoint U.S.S) = J.val := by
  let η := genericPoint U.S.S
  have h : U.i η ∈ J.locus ∩ (U.V : Set X.S) := by rw [← U.image];exact Set.mem_range_self _
  have h' : J.val ⤳ U.i η := specializes_iff_mem_closure.mpr h.1
  obtain ⟨y,hy⟩ : J.val ∈ Set.range U.i := by
    rw [U.image]
    exact ⟨subset_closure (Set.mem_singleton _),h'.mem_open U.V.isOpen h.2⟩
  have := (genericPoint_specializes y).map U.i.continuous
  rw [hy] at this
  exact (this.antisymm h').eq

lemma Leading.exists_of_regular (hx : Regular X) (U : PrimeChart J)
    {f : X.F} (hf : f ≠ 0) : ∃ r, Leading U f r := by
  let η := genericPoint U.S.S
  let g := f * U.t ^ (-ord J f)
  have hg : g ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ U.cuts.1)
  have hz : X.S.ord g (U.i η) = 0 := by
    rw [show U.i η = _ from U.generic_image]
    unfold g
    have := primeStalkDVR hx.normal J
    rw [Scheme.ord_mul hf (zpow_ne_zero _ U.cuts.1),Scheme.ord_zpow]
    change ord J f + -ord J f * ord J U.t = 0
    rw [U.ord_parameter,mul_one,add_neg_cancel]
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (U.i η)) :=
    U.generic_image.symm ▸ primeStalkDVR hx.normal J
  obtain ⟨a,ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := U.i η) g).mpr hz.ge
  have ha' : a ≠ 0 := fun e => hg (ha.symm.trans (by rw [e,map_zero]))
  have hu : IsUnit a := by
    by_contra hn
    have h' := (Scheme.mem_maximalIdeal_iff_one_le_ord ha').mp hn
    rw [ha,hz] at h'
    omega
  exact ⟨_,hf,(hu.map (U.i.stalkMap η).hom).ne_zero,a,ha,rfl⟩

lemma Leading.mul (hx : Regular X) {f g : X.F} {r t : U.S.F}
    (h : Leading U f r) (h' : Leading U g t) : Leading U (f*g) (r*t) := by
  have := primeStalkDVR hx.normal J
  refine ⟨mul_ne_zero h.1 h'.1,mul_ne_zero h.2.1 h'.2.1,?_⟩
  rw [ord,Scheme.ord_mul h.1 h'.1,neg_add,zpow_add₀ U.cuts.1,mul_mul_mul_comm]
  exact Session1.restrict_mul h.2.2 h'.2.2

namespace Expansion
lemma jets_stalk {R S : Type u} [CommRing R] [CommRing S] (e : R →+* PowerSeries S)
    (c : Function.Surjective (PowerSeries.constantCoeff.comp e))
    (t : R) (ht : e t = PowerSeries.X)
    (m : ℕ) (b : Fin m → S) :
    ∃ a : R, ∀ i, PowerSeries.coeff i.val (e a) = b i := by
  induction m with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨u,hu⟩ := ih (fun i => b i.castSucc)
    obtain ⟨v,hv⟩ := c (b (Fin.last m) - PowerSeries.coeff m (e u))
    refine ⟨u+t^m*v,?_⟩
    intro i
    rw [map_add,map_mul,map_pow,ht,map_add,PowerSeries.coeff_X_pow_mul']
    induction i using Fin.lastCases with
    | cast i =>
      rw [if_neg (show ¬m ≤ i.castSucc.val from not_le.mpr i.isLt),add_zero]
      exact hu i
    | last =>
      simp only [Fin.val_last, le_refl, if_true, tsub_self,PowerSeries.coeff_zero_eq_constantCoeff]
      change PowerSeries.constantCoeff (e v) = _ at hv
      rw [hv,add_sub_cancel]

lemma regular_factor (hx : Regular X) (t : X.S.presheaf.stalk (U.i ξ))
    (ht : germ X _ t = U.t) (a : X.S.presheaf.stalk (U.i ξ)) (ha : a ≠ 0) :
    ∃ (b : X.S.presheaf.stalk (U.i ξ)) (m : ℕ), a = t^m*b ∧
      U.i.stalkMap ξ b ≠ 0 ∧ (m : ℤ) = ord J (germ X _ a) := by
  have ha' := Scheme.algebraMap_functionField_ne_zero ha
  have h := PrimeChart.nonneg (U := U) (ξ := ξ) a
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le h
  have hr : Tube.AtPoint X (U.i ξ) (germ X _ a / U.t ^ m) := by
    apply Tube.atPoint_of_generizations hx.normal
    intro P hp
    have := primeStalkDVR hx.normal P
    rw [ord,Scheme.ord_div _ ha' (pow_ne_zero _ U.cuts.1),Scheme.ord_pow,sub_nonneg]
    by_cases he : J = P
    · subst P
      change ↑m * ord J U.t ≤ ord J (germ X _ a)
      rw [U.ord_parameter,mul_one,hm]
    have hV : U.i ξ ∈ U.V :=
      (show U.i ξ ∈ J.locus ∩ (U.V : Set X.S) by rw [← U.image];exact Set.mem_range_self _).2
    have hz : ord P U.t = 0 := by
      simpa [Prime.divisor,he] using (U.cuts.2 P (hp.mem_open U.V.isOpen hV)).symm
    obtain ⟨V,hV,h'⟩ := Tube.atPoint_open (U.i ξ) (germ X _ a) ⟨_,rfl⟩
    change ↑m * ord P U.t ≤ _
    rw [hz,mul_zero]
    exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (h' _ (hp.mem_open V.isOpen hV))
  obtain ⟨b,hb⟩ := hr
  have hb' : b ≠ 0 := fun h => div_ne_zero ha' (pow_ne_zero _ U.cuts.1)
    (hb.symm.trans (by rw [h,map_zero]))
  refine ⟨b,m,?_,?_,hm.symm⟩
  · apply IsFractionRing.injective _ X.S.functionField
    rw [map_mul,map_pow,ht,hb,mul_div_cancel₀ _ (pow_ne_zero _ U.cuts.1)]
  · rw [ne_eq,prime_stalk_zero_iff U.i hx U.generic_image ξ b hb',hb]
    have := primeStalkDVR hx.normal J
    rw [ord,Scheme.ord_div _ ha' (pow_ne_zero _ U.cuts.1),Scheme.ord_pow]
    change ¬1 ≤ ord J (germ X _ a) - ↑m * ord J U.t
    rw [U.ord_parameter,mul_one,hm,sub_self]
    omega

lemma order_unit {K : Type u} [Field K] (a : PowerSeries K)
    (h : PowerSeries.constantCoeff a ≠ 0) :
    let f := HahnSeries.ofPowerSeries ℤ K a
    f ≠ 0 ∧ f.order = 0 ∧ f.leadingCoeff = PowerSeries.constantCoeff a := by
  let f := HahnSeries.ofPowerSeries ℤ K a
  have he : f.coeff 0 = PowerSeries.constantCoeff a := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) a 0
  have hf : f ≠ 0 := fun e => h (he.symm.trans (by rw [e];rfl))
  have ho : f.order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (he ▸ h)) ?_
    by_contra! hh
    apply hf
    apply HahnSeries.coeff_order_eq_zero.mp
    change ((a : LaurentSeries K)).coeff f.order = 0
    rw [PowerSeries.coeff_coe,if_pos hh]
  exact ⟨hf,ho,by rw [HahnSeries.leadingCoeff_eq,ho,he]⟩

lemma series_of_stalk (hx : Regular X) (t : X.S.presheaf.stalk (U.i ξ))
    (ht : germ X _ t = U.t) (e : X.S.presheaf.stalk (U.i ξ) →+* PowerSeries (U.S.S.presheaf.stalk ξ))
    (he : ∀ a, PowerSeries.constantCoeff (e a) = U.i.stalkMap ξ a)
    (het : e t = PowerSeries.X) :
    ∃ A : Expansion U ξ, ∀ a, A.e (germ X _ a) =
      HahnSeries.ofPowerSeries ℤ U.S.F (PowerSeries.map (germ U.S ξ) (e a)) := by
  let g := (PowerSeries.map (germ U.S ξ)).comp e
  let f := (HahnSeries.ofPowerSeries ℤ U.S.F).comp g
  have ht' : f t = HahnSeries.single 1 1 := by
    simp [f,g,het,HahnSeries.ofPowerSeries_X]
  have H (a : X.S.presheaf.stalk (U.i ξ)) (ha : a ≠ 0) : f a ≠ 0 ∧
      (f a).order = ord J (germ X _ a) ∧ Leading U (germ X _ a) (f a).leadingCoeff := by
    obtain ⟨b,m,hab,hb,hm⟩ := regular_factor hx t ht a ha
    have ha' := Scheme.algebraMap_functionField_ne_zero ha
    have hgc : PowerSeries.constantCoeff (g b) = germ U.S ξ (U.i.stalkMap ξ b) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,RingHom.comp_apply,PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,he]
    have hgc' : PowerSeries.constantCoeff (g b) ≠ 0 :=
      hgc.symm ▸ Scheme.algebraMap_functionField_ne_zero hb
    obtain ⟨hb',ho,hl⟩ := order_unit (g b) hgc'
    have hfa : f a = HahnSeries.single (m:ℤ) 1 * f b := by
      rw [hab,map_mul,map_pow]
      have ht'' : f t = HahnSeries.ofPowerSeries ℤ U.S.F PowerSeries.X :=
        ht'.trans HahnSeries.ofPowerSeries_X.symm
      rw [ht'',← map_pow,HahnSeries.ofPowerSeries_X_pow]
    have hz : (HahnSeries.single (m:ℤ) (1:U.S.F)) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    change f b ≠ 0 at hb'
    rw [hfa,HahnSeries.order_mul hz hb',HahnSeries.order_single one_ne_zero,
      HahnSeries.leadingCoeff_mul,HahnSeries.leadingCoeff_of_single,one_mul]
    change (f b).order = 0 at ho
    change (f b).leadingCoeff = _ at hl
    rw [ho,add_zero,hl]
    refine ⟨mul_ne_zero hz hb',hm,ha',hgc',?_⟩
    have he' : germ X _ a * U.t ^ (-ord J (germ X _ a)) = germ X _ b := by
      rw [← hm,zpow_neg,zpow_natCast,hab,map_mul,map_pow,ht]
      rw [mul_comm _ (germ X _ b),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ U.cuts.1),mul_one]
    rw [he',hgc]
    exact Session1.restrict_germ U.i ξ b
  have hi : Function.Injective f :=
    (injective_iff_map_eq_zero _).mpr fun a ha => by_contra fun h => (H a h).1 ha
  let E : X.F →+* LaurentSeries U.S.F := IsFractionRing.lift hi
  have hE (a) : E (germ X _ a) = f a := IsFractionRing.lift_algebraMap hi a
  have H' (x : X.F) (hx' : x ≠ 0) : (E x).order = ord J x ∧ Leading U x (E x).leadingCoeff := by
    obtain ⟨a,b,ha,hb,he⟩ := germ_fraction (U.i ξ) x hx'
    have hbn := Scheme.algebraMap_functionField_ne_zero hb
    obtain ⟨ha',hoa,hla⟩ := H a ha
    obtain ⟨hb',hob,hlb⟩ := H b hb
    have ex := congrArg E he
    rw [map_mul,hE,hE] at ex
    constructor
    · apply add_right_cancel (b := (f b).order)
      rw [← HahnSeries.order_mul ((map_ne_zero E).mpr hx') hb',ex,hoa,hob,← he,
        ord,Scheme.ord_mul hx' hbn]
      rfl
    · obtain ⟨r,hr⟩ := Leading.exists_of_regular hx U hx'
      have hh := hr.mul hx hlb
      rw [he] at hh
      have hr' : r = (E x).leadingCoeff := by
        apply mul_right_cancel₀ hlb.2.1
        rw [hh.unique hla,← ex,HahnSeries.leadingCoeff_mul]
      rwa [← hr']
  have hcoeff (a : X.S.presheaf.stalk (U.i ξ)) (i : ℕ) :
      (E (germ X _ a)).coeff i = germ U.S ξ (PowerSeries.coeff i (e a)) := by
    rw [hE]
    simp [f,g,HahnSeries.ofPowerSeries_apply_coeff]
  refine ⟨⟨E,?_,?_,?_,?_⟩,hE⟩
  · intro i
    rw [← ht,hE,ht']
    simp [HahnSeries.coeff_single]
  · intro x h
    obtain ⟨hord,hl⟩ := H' x h
    rw [HahnSeries.leadingCoeff_eq,hord] at hl
    exact ⟨fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (hord.symm ▸ hi),hl⟩
  · exact fun a i => ⟨_,(hcoeff a i).symm⟩
  · intro m b
    have := U.immersion
    have hsur : Function.Surjective (PowerSeries.constantCoeff.comp e) := by
      rw [show PowerSeries.constantCoeff.comp e = (U.i.stalkMap ξ).hom from RingHom.ext he]
      exact U.i.stalkMap_surjective ξ
    obtain ⟨a,ha⟩ := jets_stalk e hsur t het m b
    exact ⟨a,fun i => (hcoeff a i.val).trans (congrArg _ (ha i))⟩

end Expansion
end BCHM.Graphs
end
end

/-! Differential coordinates through the prescribed branch parameter. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Graphs.Expansion
variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] {X Y : Variety k}
variable {n : ℕ} {J : Prime X} {U : PrimeChart J}
attribute [local instance] Variety.scalars

lemma derivative_span [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (t : Fin n → R) (ht : Submodule.span R (Set.range fun i => D k R (t i)) = ⊤)
    (h : Submodule.span S (Set.range fun r => D k S (algebraMap R S r)) = ⊤) :
    Submodule.span S (Set.range fun i => D k S (algebraMap R S (t i))) = ⊤ := by
  apply top_unique
  rw [← h,Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  dsimp only
  rw [← map_D k k R S]
  have ha : D k R a ∈ Submodule.span R (Set.range fun i => D k R (t i)) := by rw [ht];trivial
  generalize D k R a = w at ha ⊢
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    dsimp only
    rw [map_D]
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [map_add];exact Submodule.add_mem _ h h'
  | smul a _ _ h =>
    rw [map_smul,← IsScalarTower.algebraMap_smul S]
    exact Submodule.smul_mem _ _ h

lemma derivative_basis [PerfectField k] (X : Variety k) (x : X.S)
    (hn : topologicalKrullDim X.S = n)
    (t : Fin n → X.S.presheaf.stalk x)
    (hs : letI := X.stalkScalars x
          Submodule.span (X.S.presheaf.stalk x)
            (Set.range fun i => D k (X.S.presheaf.stalk x) (t i)) = ⊤) :
    LinearIndependent X.F (fun i => D k X.F (germ X _ (t i))) ∧
    Submodule.span X.F (Set.range fun i => D k X.F (germ X _ (t i))) = ⊤ ∧
    (letI := X.stalkScalars x
     LinearIndependent (X.S.presheaf.stalk x)
       (fun i => D k (X.S.presheaf.stalk x) (t i))) := by
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.F :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  obtain ⟨hΩ,hd⟩ := X.differentialDimension
  have hs' := derivative_span t hs (span_fraction_derivatives (K := X.F))
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hs'.ge (by
    rw [Fintype.card_fin]
    exact_mod_cast hn.symm.trans hd)
  refine ⟨hi,hs',?_⟩
  apply LinearIndependent.of_comp (KaehlerDifferential.map k k R X.F)
  change LinearIndependent R (fun i => (KaehlerDifferential.map k k R X.F) (D k R (t i)))
  simp only [KaehlerDifferential.map_D]
  exact hi.restrict_scalars' R

lemma stalk_base (f : Y.S ⟶ X.S) (hf : f ≫ X.toSpec = Y.toSpec) (x : Y.S) (c : k) :
    letI := X.stalkScalars (f x)
    letI := Y.stalkScalars x
    f.stalkMap x (algebraMap k (X.S.presheaf.stalk (f x)) c) =
      algebraMap k (Y.S.presheaf.stalk x) c := by
  change f.stalkMap x (X.S.presheaf.germ ⊤ _ (Opens.mem_top _)
    (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) =
    Y.S.presheaf.germ ⊤ _ (Opens.mem_top _) (Y.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c))
  rw [Scheme.Hom.germ_stalkMap_apply,← hf,Scheme.Hom.comp_appTop]
  rfl

lemma dimension_image (i : Y.S ⟶ X.S) (hk : i ≫ X.toSpec = Y.toSpec)
    (hsur : Function.Surjective (i.stalkMap (genericPoint Y.S)))
    (hcod : Order.coheight (i (genericPoint Y.S)) = 1) :
    topologicalKrullDim X.S = topologicalKrullDim Y.S + 1 := by
  have := X.locallyFiniteType
  let η := genericPoint Y.S
  let x := i η
  let := X.stalkScalars x
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  let r := (i.stalkMap η).hom
  let e := IsLocalRing.ResidueField.lift r
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨t,rfl⟩ := hsur z
    exact ⟨residue _ t,rfl⟩
  let a : X.S.residueField x ≃ₐ[k] Y.F :=
    AlgEquiv.ofCommutes (RingEquiv.ofBijective e ⟨e.injective,hs⟩)
      (fun c => stalk_base i hk η c)
  have hx : Order.coheight x = 1 := hcod
  obtain ⟨hft,hd⟩ := Y.genericDimension
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,ringKrullDim_stalk_eq_coheight,
    hx,a.trdeg_eq,hd,Cardinal.toENat_eq_natCast.mpr
    (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k Y.F)).symm]
  rfl

lemma dimension_prime (U : PrimeChart J) :
    topologicalKrullDim X.S = topologicalKrullDim U.S.S + 1 := by
  have := U.immersion
  exact dimension_image U.i U.overK (U.i.stalkMap_surjective _)
    (by rw [U.generic_image,J.property])

lemma stalk_smooth [PerfectField k] (hx : Regular X) (x : X.S) :
    letI := X.stalkScalars x
    Algebra.FormallySmooth k (X.S.presheaf.stalk x) := by
  let := X.stalkScalars x
  have := hx.smooth
  obtain ⟨U,hu,hxU,-⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp e.hom).toAlgebra
  have : Algebra.FormallySmooth k Γ(X.S,U) := by
    rw [← RingHom.formallySmooth_algebraMap]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso e a).mpr
      (X.toSpec.smooth_appLE (isAffineOpen_top _) hu _).formallySmooth
  let R := X.S.presheaf.stalk x
  let : Algebra Γ(X.S,U) R := X.S.presheaf.algebra_section_stalk ⟨x,hxU⟩
  have hc (z : k) : (X.S.presheaf.germ U x hxU).hom (algebraMap k Γ(X.S,U) z) =
      algebraMap k R z := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have : IsScalarTower k Γ(X.S,U) R := IsScalarTower.of_algebraMap_eq fun z => (hc z).symm
  let M := (hu.primeIdealOf ⟨x,hxU⟩).asIdeal.primeCompl
  have : IsLocalization M R := hu.isLocalization_stalk ⟨x,hxU⟩
  have : Algebra.FormallySmooth Γ(X.S,U) R := .of_isLocalization M
  exact Algebra.FormallySmooth.comp k Γ(X.S,U) R

lemma coordinate_quotient [Algebra k R] [Algebra k S] (r : R →ₐ[k] S)
    (hr : Function.Surjective r) (t : R) (ht : r t = 0) (y : Fin n → R)
    (hs : Submodule.span R (Set.range fun i => D k R ((Fin.cons t y : Fin (n+1) → R) i)) = ⊤) :
    Submodule.span S (Set.range fun i => D k S (r (y i))) = ⊤ := by
  let : Algebra R S := r.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun z => (r.commutes z).symm
  have h : Submodule.span S (Set.range fun z => D k S (algebraMap R S z)) = ⊤ := by
    change Submodule.span S (Set.range (D k S ∘ r)) = ⊤
    rw [hr.range_comp,span_range_derivation]
  have h' := derivative_span _ hs h
  apply top_unique
  rw [← h',Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  induction i using Fin.cases with
  | zero =>
    change D k S (r t) ∈ _
    rw [ht,map_zero]
    exact Submodule.zero_mem _
  | succ i => exact Submodule.subset_span ⟨i,by dsimp only;rw [Fin.cons_succ];rfl⟩

end BCHM.Graphs.Expansion
end
end

/-! Formal expansion at an arbitrary centre of a smooth prime. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.Graphs.Expansion
variable {k R : Type u} [Field k] [CommRing R] {X : Variety k} {J : Prime X}
variable {U : PrimeChart J} {ξ : U.S.S}
attribute [local instance] Variety.scalars

lemma span_update {r : ℕ} (t : Fin r → R) (i : Fin r) (x : R)
    (h : Ideal.span {t i} = Ideal.span {x}) :
    Ideal.span (Set.range (Function.update t i x)) = Ideal.span (Set.range t) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = i
    · rw [hj,Function.update_self]
      change x ∈ Ideal.span (Set.range t)
      rw [← Ideal.span_singleton_le_iff_mem,← h,
        Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span (Set.mem_range_self _)
    · rw [Function.update_of_ne hj]
      exact Ideal.subset_span (Set.mem_range_self _)
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = i
    · rw [hj]
      change t i ∈ Ideal.span (Set.range (Function.update t i x))
      rw [← Ideal.span_singleton_le_iff_mem,h,Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨i,Function.update_self ..⟩
    · exact Ideal.subset_span ⟨j,Function.update_of_ne hj _ _⟩

lemma local_coordinates [PerfectField k] (hx : Regular X) (hj : SmoothPrime J)
    (U : PrimeChart J) (ξ : U.S.S) {n : ℕ} (hd : topologicalKrullDim X.S = ↑(n+1 : ℕ)) :
    letI := X.stalkScalars (U.i ξ)
    ∃ (t : X.S.presheaf.stalk (U.i ξ)) (y : Fin n → X.S.presheaf.stalk (U.i ξ)),
      germ X _ t = U.t ∧ U.i.stalkMap ξ t = 0 ∧
      Submodule.span (X.S.presheaf.stalk (U.i ξ))
        (Set.range fun i => D k (X.S.presheaf.stalk (U.i ξ)) ((Fin.cons t y : Fin (n+1) → X.S.presheaf.stalk (U.i ξ)) i)) = ⊤ := by
  let := X.stalkScalars (U.i ξ)
  have hmem : U.i ξ ∈ J.locus ∩ (U.V : Set X.S) := by rw [← U.image];exact Set.mem_range_self _
  obtain ⟨_,r,u,hr,hs,j,_,he⟩ := hj _ hmem.1
  let P : {P : Prime X // J.divisor P ≠ 0 ∧ U.i ξ ∈ P.locus} :=
    ⟨J,by simp [Prime.divisor],hmem.1⟩
  obtain ⟨t,ht⟩ := Session1.germ_of_order_nonneg hx.normal hmem.2 U.t (by
    intro Q hQ
    have hz := U.cuts.2 Q hQ
    have : (0:ℝ) ≤ J.divisor Q := by simp [Prime.divisor,Finsupp.single_apply];split <;> norm_num
    exact_mod_cast (this.trans_eq hz))
  have hk := prime_stalk_kernel U.i hx U.generic_image ξ t
    (by rw [show germ X _ t = U.t from ht];exact ⟨_,hmem.2,U.cuts⟩)
  have hu : Ideal.span {u (j P)} = Ideal.span {t} :=
    (prime_stalk_kernel U.i hx U.generic_image ξ _ (he P)).symm.trans hk
  let v := Function.update u (j P) t
  obtain ⟨s,l,hv,hg⟩ := X.parameters (U.i ξ) hd v hr ((span_update _ _ _ hu).trans hs)
  let e := Equiv.swap 0 (l (j P))
  let y := fun i : Fin n => s (e i.succ)
  refine ⟨t,y,ht,?_,?_⟩
  · change t ∈ RingHom.ker (U.i.stalkMap ξ).hom
    rw [hk]
    exact Ideal.subset_span rfl
  · have heq : Fin.cons t y = s ∘ e := by
      funext i
      induction i using Fin.cases with
      | zero => simp [e,hv,v]
      | succ i => simp [y]
    rw [heq]
    exact (congrArg _ (e.surjective.range_comp (fun i => D k _ (s i)))).trans hg

lemma split_powers {p n : ℕ} (x : R) (y : Fin n → R)
    (h : ∀ a : R, ∃! b : (Fin (n+1) → Fin p) → R,
      a = ∑ i, (∏ j, (Fin.cons x y j)^(i j).val) * b i ^ p) :
    ∀ a : R, ∃! b : Fin p × (Fin n → Fin p) → R,
      a = ∑ i, x^i.1.val * (∏ j, (y j)^(i.2 j).val) * b i ^ p := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin p)
  intro a
  obtain ⟨b,hb,hu⟩ := h a
  refine ⟨b ∘ e,?_,?_⟩
  · rw [hb,← Equiv.sum_comp e]
    simp [Fin.prod_univ_succ,e,Fin.consEquiv_apply]
  · intro c hc
    have hh : c ∘ e.symm = b := by
      apply hu
      rw [hc,← Equiv.sum_comp e]
      simp [Fin.prod_univ_succ,e,Fin.consEquiv_apply]
    exact (show c = (c ∘ e.symm) ∘ e by ext i;simp).trans (by rw [hh])

lemma exists_adapted [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Regular X) (hj : SmoothPrime J) (U : PrimeChart J) (ξ : U.S.S) :
    ∃ A : Expansion U ξ, Adapted A p := by
  let R := X.S.presheaf.stalk (U.i ξ)
  let S := U.S.S.presheaf.stalk ξ
  let := X.stalkScalars (U.i ξ)
  let := U.S.stalkScalars ξ
  let r : R →ₐ[k] S := { toRingHom := (U.i.stalkMap ξ).hom, commutes' := stalk_base U.i U.overK ξ }
  have := U.immersion
  have hr : Function.Surjective r := U.i.stalkMap_surjective ξ
  obtain ⟨_,hn⟩ := U.S.differentialDimension
  let n := Module.finrank U.S.F (KaehlerDifferential k U.S.F)
  have hd : topologicalKrullDim X.S = ↑(n+1 : ℕ) := by
    rw [dimension_prime U,hn,Nat.cast_add,Nat.cast_one]
  obtain ⟨t,y,ht,ht',hs⟩ := local_coordinates hx hj U ξ hd
  have hs' := coordinate_quotient r hr t ht' y hs
  obtain ⟨hY,hY',hi⟩ := derivative_basis X (U.i ξ) hd _ hs
  obtain ⟨hZ,hZ',_⟩ := derivative_basis U.S ξ hn _ hs'
  have := stalk_smooth hx (U.i ξ)
  let z : Fin (n+1) → PowerSeries S := Fin.cons PowerSeries.X (fun i => PowerSeries.C (r (y i)))
  have hz : ∀ i, PowerSeries.constantCoeff (z i) = r ((Fin.cons t y : Fin (n+1) → X.S.presheaf.stalk (U.i ξ)) i) := by
    intro i
    induction i using Fin.cases with
    | zero => simpa [z] using (show r t = 0 from ht').symm
    | succ i => simp [z]
  obtain ⟨e,he,he'⟩ := series_lift _ hs hi r z hz
  obtain ⟨A,ha⟩ := series_of_stalk hx t ht e he (by simpa [z] using he' 0)
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p hp.ne_zero
  have : CharP U.S.F p := CharP.of_ringHom_of_ne_zero (algebraMap k U.S.F) p hp.ne_zero
  let Y := fun i => germ X _ (y i)
  let Z := fun i => germ U.S ξ (r (y i))
  refine ⟨A,n,Y,Z,?_,powers hp Z hZ hZ',split_powers _ _ ?_⟩
  · intro i
    refine ⟨⟨_,rfl⟩,fun j => ?_⟩
    have hey : e (y i) = PowerSeries.C (r (y i)) := by simpa [z] using he' i.succ
    unfold Y
    rw [ha,hey,PowerSeries.map_C,HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.C_apply,HahnSeries.coeff_single,Z]
  · have hy : (fun i => germ X _ ((Fin.cons t y : Fin (n+1) → X.S.presheaf.stalk (U.i ξ)) i)) = Fin.cons U.t Y := by
      funext i
      induction i using Fin.cases with
      | zero => simpa using ht
      | succ i => simp [Y]
    rw [← hy]
    exact powers hp _ hY hY'

end BCHM.Graphs.Expansion
end
end

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {X : Variety k} {J : Prime X}
  {p : ℕ} [ch : CharP k p]

include alg ch in
-- @supports val:series-A val:uniformCoefficients
-- @proof val:expansion | 7351 | research
/-- Étale coordinates at the residual centre give a Laurent expansion
with regular local coefficients and compatible p-bases on the ambient
field and the residue field. -/
theorem adaptedExpansion (hp : p.Prime) (hx : Regular X) (hj : SmoothPrime J)
    (U : PrimeChart J) (ξ : U.S.S) : ∃ A : Expansion U ξ, Adapted A p := by
  exact Expansion.exists_adapted hp hx hj U ξ

end BCHM.Graphs
end
end
