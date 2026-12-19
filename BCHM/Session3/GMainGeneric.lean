module
public import BCHM.Types.Graphs
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! Horizontal divisors under localization at the generic point.
The stalk calculation does not assume generic smoothness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X U : Variety k}

theorem localization_normal (hn : IsNormal X.S) (π : X.S ⟶ U.S)
    (Z : Variety U.F) (i : Z.S ⟶ X.S)
    (hcart : IsPullback i Z.toSpec π (U.S.fromSpecStalk (genericPoint U.S))) :
    IsNormal Z.S ∧ Function.Injective i ∧ ∀ z : Z.S, IsIso (i.stalkMap z) := by
  have : Flat i := MorphismProperty.of_isPullback hcart.flip (flat_fromSpecStalk _ _)
  have : IsPreimmersion i := MorphismProperty.of_isPullback hcart.flip inferInstance
  refine ⟨(isNormal_iff_stalk_normal _).mpr (fun z => ?_),i.isEmbedding.injective,
    isIso_stalkMap_of_flat_isPreimmersion i⟩
  have : IsIso (i.stalkMap z) := isIso_stalkMap_of_flat_isPreimmersion i z
  let e := (asIso (i.stalkMap z)).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (X.S.presheaf.stalk (i z)) := IsNormal.stalk_normal (i z)
  have : IsDomain (Z.S.presheaf.stalk z) := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e⟩

theorem horizontal_canonical (hn : IsNormal X.S) (π : X.S ⟶ U.S)
    (Z : Variety U.F) (i : Z.S ⟶ X.S)
    (hcart : IsPullback i Z.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    (K : Divisor X) (hk : IsCanonical K) :
    IsNormal Z.S ∧ ∃! L : Divisor Z, IntegralDiv L ∧
      ∀ (P : Prime Z) (Q : Prime X), i P.val = Q.val → L P = K Q := by
  obtain ⟨hz,hi,he⟩ := localization_normal hn π Z i hcart
  have hcod (P : Prime Z) : Order.coheight (i P.val) = 1 := by
    have := he P.val
    have h := ringKrullDim_eq_of_ringEquiv (asIso (i.stalkMap P.val)).commRingCatIsoToRingEquiv
    rw [ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,P.property] at h
    exact WithBot.coe_inj.mp h
  let j : Prime Z → Prime X := fun P => ⟨_,hcod P⟩
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  refine ⟨hz,Finsupp.comapDomain j K hj.injOn,⟨fun P => ?_,fun P Q hPQ => ?_⟩,?_⟩
  · obtain ⟨n,hd,ω,hω,hK⟩ := hk
    obtain ⟨m,hm,-⟩ := hK (j P)
    exact ⟨m,hm⟩
  · exact congrArg K (show j P = Q from Subtype.ext hPQ)
  · intro L h
    ext P
    exact h.2 P (j P) rfl

-- The construction of Session1.ordinary_fibre and Session1.ordinary_dimension
-- uses only projectivity and surjectivity of the structural morphism.
variable {π : X.S ⟶ U.S}

private theorem finite_type_variety (X : Variety k) : LocallyOfFiniteType X.toSpec := by
  obtain ⟨n,i,_,_,he⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [← he]; infer_instance

private theorem dimension_nat (X : Variety k) : topologicalKrullDim X.S =
    (((topologicalKrullDim X.S).unbotD 0).toNat : WithBot ℕ∞) := by
  have := finite_type_variety X
  have := X.compact
  exact eq_natCast_unbotD_toNat (fun h =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty X.S).mp h).false (genericPoint X.S))
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType k X.toSpec)

private theorem image_dimension (hs : Function.Surjective π) :
    topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range (fun x : X.S => π x)))).subscheme =
      topologicalKrullDim U.S := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range π))
  let j := I.subschemeι
  have he : Set.range j = Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_closure,hs.range_eq,closure_univ]
  exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr he).trans (Homeomorph.Set.univ _))).isHomeomorph.topologicalKrullDim_eq

private theorem projective_dimension (hproj : ProjectiveOver π) (hsurj : Function.Surjective π) :
    topologicalKrullDim X.S =
    topologicalKrullDim (pullback π (U.S.fromSpecStalk (genericPoint U.S)) : Scheme.{u}) +
      topologicalKrullDim U.S := by
  have := finite_type_variety X
  have := finite_type_variety U
  have := isProper_of_isProjectiveMorphism π hproj.1
  have : Surjective π := ⟨hsurj⟩
  let u := U.S.fromSpecStalk (genericPoint U.S)
  let p := pullback.fst π u
  have he : Set.range p = π ⁻¹' {genericPoint U.S} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      change π (p z) = genericPoint U.S
      rw [← Scheme.Hom.comp_apply, show p ≫ π = _ from pullback.condition,
        Scheme.Hom.comp_apply]
      exact (congrArg u (Subsingleton.elim (α := PrimeSpectrum U.S.functionField)
        _ (IsLocalRing.closedPoint U.S.functionField))).trans Scheme.fromSpecStalk_closedPoint
    · intro hx
      obtain ⟨w,hw,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
        (genericPoint U.S) x hx
      exact ⟨w,hw⟩
  have hf := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k
    X.toSpec U.toSpec π hproj.2 _ (genericPoint_spec X.S)
  rw [show π (genericPoint X.S) = genericPoint U.S from map_genericPoint_of_isDominant π, image_dimension hsurj,
    (π.fiberHomeo (genericPoint U.S)).isHomeomorph.topologicalKrullDim_eq,
    ← (p.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq]
    at hf
  have hle : topologicalKrullDim U.S ≤ topologicalKrullDim X.S :=
    Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      π π.continuous hsurj (Or.inl π.isClosedMap.specializingMap)
  rw [hf]
  generalize hx : ((topologicalKrullDim X.S).unbotD 0).toNat = n
  generalize hu : ((topologicalKrullDim U.S).unbotD 0).toNat = m
  have dx := dimension_nat X
  have du := dimension_nat U
  rw [hx] at dx
  rw [hu] at du
  rw [dx,du] at hle ⊢
  have : m ≤ n := by exact_mod_cast hle
  rw [← Nat.cast_add,Nat.sub_add_cancel this]

theorem ordinary_fibre_dim (π : X.S ⟶ U.S) (hx : IsNormal X.S)
    (hproj : ProjectiveOver π) (hsurj : Function.Surjective π) :
    ∃ (V : Variety U.F) (p : V.S ⟶ X.S),
      IsNormal V.S ∧ IsHProjective V.toSpec ∧
      IsPullback p V.toSpec π (U.S.fromSpecStalk (genericPoint U.S)) ∧
      Function.Injective p ∧ p (genericPoint V.S) = genericPoint X.S ∧
      topologicalKrullDim X.S = topologicalKrullDim V.S + topologicalKrullDim U.S := by
  let g := U.S.fromSpecStalk (genericPoint U.S)
  let R := pullback π g
  let p := pullback.fst π g
  let q := pullback.snd π g
  have hs : IsPullback p q π g := IsPullback.of_hasPullback _ _
  have hp : Flat p := MorphismProperty.of_isPullback hs.flip (flat_fromSpecStalk _ _)
  have he : IsPreimmersion p := MorphismProperty.of_isPullback hs.flip inferInstance
  have hn : IsNormal R := by
    refine (isNormal_iff_stalk_normal R).mpr fun x => ?_
    have : IsIso (p.stalkMap x) := isIso_stalkMap_of_flat_isPreimmersion p x
    let e : X.S.presheaf.stalk (p x) ≃+* R.presheaf.stalk x :=
      (asIso (p.stalkMap x)).commRingCatIsoToRingEquiv
    have : IsIntegrallyClosed (X.S.presheaf.stalk (p x)) := IsNormal.stalk_normal (p x)
    have : IsDomain (R.presheaf.stalk x) := Function.Injective.isDomain e.symm e.symm.injective
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e⟩
  have : Surjective π := ⟨hsurj⟩
  obtain ⟨w,hw,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
    (genericPoint U.S) (genericPoint X.S) (map_genericPoint_of_isDominant π)
  have hw' : p w = genericPoint X.S := hw
  have hgen : IsGenericPoint w (Set.univ : Set R) := by
    refine isGenericPoint_iff_specializes.mpr fun y => iff_of_true ?_ trivial
    apply p.isEmbedding.isInducing.specializes_iff.mp
    rw [hw']
    exact genericPoint_specializes _
  have : IrreducibleSpace R := (irreducibleSpace_def R).mpr hgen.isIrreducible
  have : IsIntegral R := isIntegral_of_irreducibleSpace_of_isReduced _
  have hq : IsProjectiveMorphism q := IsProjectiveMorphism.baseChange hproj.1 g
  have : IsProper q := isProper_of_isProjectiveMorphism _ hq
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian q
  let V : Variety U.F := ⟨R,q,hq.isHQuasiProjective⟩
  exact ⟨V,p,hn,hq,hs,p.isEmbedding.injective,
    (congrArg p ((genericPoint_spec R).eq hgen)).trans hw',projective_dimension hproj hsurj⟩

theorem generic_properties (hproj : ProjectiveOver π) (hdom : DenseRange π)
    {Z : Variety U.F} (i : Z.S ⟶ X.S)
    (h : IsPullback i Z.toSpec π (U.S.fromSpecStalk (genericPoint U.S))) :
    IsHProjective Z.toSpec ∧ IsDominant i ∧
    topologicalKrullDim X.S = topologicalKrullDim Z.S + topologicalKrullDim U.S := by
  have := isProper_of_isProjectiveMorphism _ hproj.1
  have hs : Function.Surjective π := fun w =>
    (π.isClosedMap.isClosed_range.closure_eq ▸ hdom w : w ∈ Set.range π)
  have : Surjective π := ⟨hs⟩
  obtain ⟨x,hx,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
    (genericPoint U.S) (genericPoint X.S) (map_genericPoint_of_isDominant π)
  have e : i (h.isoPullback.inv x) = genericPoint X.S := by
    rw [← Scheme.Hom.comp_apply,h.isoPullback_inv_fst];exact hx
  let j := h.isoPullback
  let Y := pullback π (U.S.fromSpecStalk (genericPoint U.S))
  have hj : Z.S ≃ₜ Y :=
    ⟨⟨j.hom,j.inv,fun z => by rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id] <;> rfl,
      fun z => by rw [← Scheme.Hom.comp_apply,Iso.inv_hom_id] <;> rfl⟩,
      j.hom.continuous,j.inv.continuous⟩
  refine ⟨?_,?_,(projective_dimension hproj hs).trans
    (congrArg (· + topologicalKrullDim U.S) hj.isHomeomorph.topologicalKrullDim_eq.symm)⟩
  · rw [← h.isoPullback_hom_snd]
    exact IsHProjective.comp_isClosedImmersion _ (IsProjectiveMorphism.baseChange hproj.1 _)
  · apply ((tfae_isDominant_of_isIntegral i).out 1 2).mpr
    have hg := (genericPoint_specializes (h.isoPullback.inv x)).map i.continuous
    rw [e] at hg
    exact (hg.antisymm (genericPoint_specializes _)).eq

end BCHM.Graphs
end
