module

public import BCHM.Session4.StageCurve
import BCHM.Session1.EffectiveDegree
import BCHM.Session5.MovLifts
import BCHM.Numerical
import BCHM.Session2.ResolutionStalk
import BCHM.Types.Graphs
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Artinian
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Criteria
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A relatively contracted curve in a prescribed exceptional prime through
a general closed point. The isomorphism-locus argument at a closed point
is adapted from BCHM.Session5.DesExceptionSign. Here the source may be
quasi-projective. We work on a closed fibre for projectivity. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W : Variety k}

private lemma greatestIsoOpen {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∃ U : Y.Opens, IsGreatest {V : Y.Opens | IsIso (f ∣_ V)} U := by
  let S := {V : Y.Opens | IsIso (f ∣_ V)}
  let U := ⨆ V : S, V.val
  refine ⟨U,?_,fun V hV => le_iSup (fun V : S => V.val) ⟨V,hV⟩⟩
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms _) (f := f ∣_ U)
  intro y
  obtain ⟨V,hV⟩ := Opens.mem_iSup.mp y.property
  refine ⟨U.ι ⁻¹ᵁ V.val,hV,?_⟩
  rw [(MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _),Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι,inf_eq_right.mpr (le_iSup (fun V : S => V.val) V)]
  exact V.property

private lemma aboveException (a : Modification W X) (hx : IsNormal X.S)
    (F : Prime W) (he : Exceptional a F) (x : W.S)
    (hs : F.val ⤳ x) (hc : IsClosed ({x} : Set W.S)) :
    ∃ z : W.S, z ⤳ x ∧ z ≠ x ∧ a.f z = a.f x := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  by_contra hn
  have hq : quasiFiniteAt a.f x := by
    apply ((quasiFiniteAt_tfae a.f x).out 1 3).mpr
    have hη : a.f.fiberι (a.f x) (a.f.asFiber x) = x := by
      exact congrArg Subtype.val ((a.f.fiberHomeo (a.f x)).apply_symm_apply ⟨x,rfl⟩)
    refine ⟨?_,?_⟩
    · have h := hc.preimage (a.f.fiberι (a.f x)).continuous
      convert h using 1
      ext z
      change z = a.f.asFiber x ↔ a.f.fiberι (a.f x) z = x
      exact ⟨fun h => by rw [h,hη],fun h =>
        (a.f.fiberι _).isEmbedding.injective (h.trans hη.symm)⟩
    · rintro ⟨z,hez,hz⟩
      refine hn ⟨a.f.fiberι (a.f x) z,?_,?_,(a.f.fiberHomeo (a.f x) z).property⟩
      · have hh := hz.map (a.f.fiberι _).continuous
        rwa [hη] at hh
      · exact fun h => hez ((a.f.fiberι _).isEmbedding.injective (h.trans hη.symm))
  obtain ⟨U,hU⟩ := greatestIsoOpen a.f
  have : IsIso (a.f ∣_ U) := hU.1
  have := hx.stalk_normal (a.f x)
  have hn' : IsNormalRing (X.S.presheaf.stalk (a.f x)) :=
    fun p _ => ⟨inferInstance,isIntegrallyClosed_of_isLocalization
      (S := Localization.AtPrime p) (M := p.primeCompl) p.primeCompl_le_nonZeroDivisors⟩
  have hm := mem_maximal_isomorphism_open_of_quasiFiniteAt_of_isNormal
    a.f a.birational U hU (a.f x) hn' x rfl hq
  let w : (a.f ⁻¹ᵁ U).toScheme := ⟨F.val,hs.mem_open (a.f ⁻¹ᵁ U).isOpen hm⟩
  have ho : Order.coheight F.val = Order.coheight (a.f F.val) := by
    calc
      _ = Order.coheight w := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι
      _ = Order.coheight ((a.f ∣_ U) w) := (coheight_eq_of_isOpenImmersion (a.f ∣_ U)).symm
      _ = Order.coheight (a.f w.val) := by
        rw [← morphismRestrict_base_coe a.f U w]
        exact (coheight_eq_of_isOpenImmersion U.ι).symm
  exact he (ho.symm.trans F.property)

private theorem finiteType_ex (W : Variety k) : LocallyOfFiniteType W.toSpec := by
  obtain ⟨n, i, hi, _, h⟩ := W.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [← h]
  infer_instance

/-- Away from finitely many other components of the exceptional locus,
any generization in the same fibre stays inside the prime. -/
private theorem component_open (a : Modification X W) (P : Prime X) (he : Exceptional a P) :
    ∃ O : X.S.Opens, P.val ∈ O ∧
      ∀ x ∈ P.locus, x ∈ O → ∀ z : X.S, z ⤳ x → a.f z = a.f x → z ∈ P.locus := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  obtain ⟨U,⟨y,hy⟩,ho⟩ := NV.isoOpenOfBirational a.f a.birational
  let F := a.f ⁻¹' (U : Set W.S)ᶜ
  have hF : IsClosed F := U.isOpen.isClosed_compl.preimage a.f.continuous
  have hg : genericPoint X.S ∉ F := by
    obtain ⟨x,rfl⟩ := Resolution.surjective a y
    exact fun h => h ((genericPoint_specializes x).mem_open (a.f ⁻¹ᵁ U).isOpen hy)
  have hP : P.val ∈ F := by
    intro hv
    let w : (a.f ⁻¹ᵁ U).toScheme := ⟨P.val,hv⟩
    have hco : Order.coheight P.val = Order.coheight (a.f P.val) := by
      calc
        _ = Order.coheight w := coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι
        _ = Order.coheight ((a.f ∣_ U) w) := (coheight_eq_of_isOpenImmersion (a.f ∣_ U)).symm
        _ = Order.coheight (a.f w.val) := by
          rw [← morphismRestrict_base_coe a.f U w]
          exact (coheight_eq_of_isOpenImmersion U.ι).symm
    exact he (hco.symm.trans P.property)
  obtain ⟨S,hs,hcl,hir,hcov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hF
  let T := {s ∈ S | P.val ∉ s}
  have ht : IsClosed (⋃₀ T) :=
    (show T.Finite from hs.subset fun _ h => h.1).isClosed_sUnion fun _ h => hcl _ h.1
  refine ⟨⟨_,ht.isOpen_compl⟩,fun hp => ?_,fun x hx hxo z hzx heq => ?_⟩
  · obtain ⟨s,hs,h⟩ := hp
    exact hs.2 h
  have hz : z ∈ F := by
    have h := (specializes_iff_mem_closure.mpr hx).mem_closed hF hP
    change a.f z ∉ U
    rw [heq]
    exact h
  rw [hcov] at hz
  obtain ⟨s,hs,hz⟩ := hz
  have hp : P.val ∈ s := by
    by_contra h
    exact hxo (Set.mem_sUnion.mpr ⟨s, ⟨hs,h⟩, hzx.mem_closed (hcl s hs) hz⟩)
  let t := (hir s hs).genericPoint
  have hgen : IsGenericPoint t s := (hir s hs).isGenericPoint_genericPoint (hcl s hs)
  have he' : P.val = t := by
    by_contra hne
    have hlt : P.val < t := lt_of_le_not_ge
      (Scheme.le_iff_specializes.mpr (hgen.specializes hp)) fun h =>
        hne (((Scheme.le_iff_specializes.mp h).antisymm (hgen.specializes hp)).eq)
    have hle := Order.coheight_add_one_le hlt
    rw [P.property] at hle
    have hne' : t ≠ genericPoint X.S := by
      intro h
      apply hg
      rw [hcov,← h]
      exact Set.mem_sUnion.mpr ⟨s,hs,hgen.mem⟩
    have hh := Order.coheight_add_one_le (show t < genericPoint X.S from
      lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes _)) fun h =>
        hne' (((Scheme.le_iff_specializes.mp h).antisymm (genericPoint_specializes t)).eq))
    rw [show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hh
    have h := (add_le_add_left hh 1).trans hle
    norm_num at h
  exact (he'.symm ▸ hgen.specializes hz : P.val ⤳ z).mem_closure

private theorem contracted_fibre_curve [IsAlgClosed k] (a : Modification X Y)
    (x z : X.S) (hc : IsClosed ({x} : Set X.S))
    (hz : z ⤳ x) (hne : z ≠ x) (heq : a.f z = a.f x) :
    ∃ C : Curve X, C.Vertical a.f ∧ Set.range C.f ⊆ closure {z} ∧ x ∈ Set.range C.f := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  let y := a.f x
  have hy : IsClosed ({y} : Set Y.S) := by simpa [y] using a.f.isClosedMap _ hc
  let S := a.f.fiber y
  let i := a.f.fiberι y
  have : IsClosedImmersion (Y.S.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsClosedImmersion i := by
    change IsClosedImmersion (CategoryTheory.Limits.pullback.fst a.f (Y.S.fromSpecResidueField y))
    infer_instance
  have hp : IsProjectiveMorphism (a.f.fiberToSpecResidueField y) :=
    IsProjectiveMorphism.baseChange a.projective.1 (Y.S.fromSpecResidueField y)
  have : IsProper (a.f.fiberToSpecResidueField y) := isProper_of_isProjectiveMorphism _ hp
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (a.f.fiberToSpecResidueField y)
  have : IsNoetherian S := ⟨⟩
  have : LocallyOfFiniteType Y.toSpec := finiteType_ex Y
  let e := Y.S.fromSpecResidueField y ≫ Y.toSpec
  have : IsIso e := by
    rw [show e = _ from (SpecMap_residueFieldIsoBase_inv Y.toSpec y hy).symm]
    infer_instance
  have hep : IsProjectiveMorphism e :=
    ⟨0, e ≫ (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance, by simp [Category.assoc]⟩
  have hvert (v : S) : a.f (i v) = y := by
    have hv : i v ∈ Set.range i := ⟨v, rfl⟩
    rwa [show Set.range i = a.f ⁻¹' {y} from a.f.range_fiberι y] at hv
  obtain ⟨v,hv⟩ : z ∈ Set.range i := (a.f.range_fiberι y).symm ▸ heq
  obtain ⟨u,hu⟩ : x ∈ Set.range i := (a.f.range_fiberι y).symm ▸
    (show x ∈ a.f ⁻¹' {y} from rfl)
  have hspec : v ⤳ u := i.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp
    (show i v ⤳ i u from by rwa [hv,hu])
  let Z := Closeds.closure ({v} : Set S)
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let j := I.subschemeι
  have hj : Set.range j = closure {v} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (hj.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace j
  have : AlgebraicGeometry.IsNoetherian I.subscheme := {}
  let p := j ≫ a.f.fiberToSpecResidueField y ≫ e
  have hproj : IsHProjective p := Stacks.HProjective.IsHProjective.comp_isClosedImmersion
    j (IsProjectiveMorphism.comp hp hep)
  obtain ⟨w,hw⟩ : u ∈ Set.range j := hj.symm ▸ hspec.mem_closure
  obtain ⟨v',hv'⟩ : v ∈ Set.range j := hj.symm ▸ subset_closure (Set.mem_singleton _)
  let q := j ≫ i
  have hx : q w = x := (congrArg i hw).trans hu
  have hq : q v' = z := (congrArg i hv').trans hv
  have hwc : IsClosed ({w} : Set I.subscheme) := by
    convert hc.preimage q.continuous using 1
    ext t
    change t = w ↔ q t = x
    rw [← hx,q.isClosedEmbedding.injective.eq_iff]
  let V : I.subscheme.Opens := ⟨({w} : Set I.subscheme)ᶜ,hwc.isOpen_compl⟩
  have hV : v' ∈ V := fun h => hne (hq.symm.trans ((congrArg q h).trans hx))
  have hd : 0 < topologicalKrullDim I.subscheme := by
    by_contra! hd
    have : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
    have : DiscreteTopology I.subscheme := inferInstance
    have h := q.isClosedEmbedding.isEmbedding.isInducing.specializes_iff.mp
      (show q v' ⤳ q w from by rwa [hq,hx])
    exact hV (show v' = w from (h.mem_closed (isClosed_discrete _) (Set.mem_singleton _)).symm)
  obtain ⟨C,c,hC,hCd,hCp,hcoe,_,⟨s,hs⟩,_,⟨t,rfl⟩,hm⟩ :=
    BPF.exists_normal_projective_curve_meets p hproj w hwc hd V ⟨v',hV⟩
  let g := c ≫ j ≫ i
  have hkg : g ≫ X.toSpec = C.toSpec := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, ← a.projective.2, ← Category.assoc i,
      a.f.fiber_fac, Category.assoc, ← Category.assoc c]
    simpa only [p, e, Category.assoc] using hcoe
  refine ⟨⟨C,hC,hCd,hCp,g,hkg,s,t,fun h =>
    hm ((q.isClosedEmbedding.injective h).symm.trans hs)⟩,
    fun s t => (hvert _).trans (hvert _).symm,?_,s,(congrArg q hs).trans hx⟩
  rintro _ ⟨t,rfl⟩
  have ht : v ⤳ j (c t) := specializes_iff_mem_closure.mpr
    (hj ▸ Set.mem_range_self (f := j) (c t))
  rw [← hv]
  exact (ht.map i.continuous).mem_closure

theorem covered_by_curves [IsAlgClosed k] (a : Modification X W) (hw : IsNormal W.S)
    (P : Prime X) (he : Exceptional a P) (O : X.S.Opens) (ho : P.val ∈ O) :
    ∃ C : Curve X, C.Vertical a.f ∧ Set.range C.f ⊆ P.locus ∧
      C.f (genericPoint C.T.S) ∈ O := by
  obtain ⟨V,hv,hprop⟩ := component_open a P he
  have := finiteType_ex X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨x,⟨hP,hx,hV⟩,hc⟩ := nonempty_inter_closedPoints
    (show (P.locus ∩ (↑(O ⊓ V) : Set X.S)).Nonempty from
      ⟨P.val, subset_closure (Set.mem_singleton _), ho, hv⟩)
    (isClosed_closure.isLocallyClosed.inter (O ⊓ V).isOpen.isLocallyClosed)
  obtain ⟨z,hz,hne,heq⟩ := aboveException a hw P he x (specializes_iff_mem_closure.mpr hP) hc
  obtain ⟨C, hC, hcl,u,hu⟩ := contracted_fibre_curve a x z hc hz hne heq
  have hzP := hprop x hP hV z hz heq
  refine ⟨C,hC,hcl.trans (closure_minimal (Set.singleton_subset_iff.mpr hzP) isClosed_closure),
    (genericPoint_specializes u).mem_open (C.f ⁻¹ᵁ O).isOpen ?_⟩
  exact (show C.f u ∈ O from hu.symm ▸ hx)

theorem degree_zero_when_away [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (hf : QFactorial X) (L D : Divisor X) (hl : NumEq a.f L (-D)) (hn : Nef a.f L)
    (hd : 0 ≤ D) (C : Curve X) (hv : C.Vertical a.f)
    (hC : C.f (genericPoint C.T.S) ∉ support D) : degree C L = 0 := by
  have hz := Session1.effective_degree hx C (realCartierOfFactorial hf D) hd hC
  have hge := (nefCurveCriterion _ a.projective hx L hn.1).mp hn C hv
  have hs := Session1.degree_eq hx hn.1 (realCartierOfFactorial hf (-D)) hl hv
  have hm : degree C (-D) = -degree C D := by
    simpa only [neg_one_smul, neg_one_mul] using
      Session1.degree_smul hx C (realCartierOfFactorial hf D) (-1)
  rw [hm] at hs
  exact le_antisymm (hs.trans_le (neg_nonpos.mpr hz)) hge

end BCHM.Graphs
end
