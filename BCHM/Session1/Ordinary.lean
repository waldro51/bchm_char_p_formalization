module

public import BCHM.Types.GenericFibre
public import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! Localization at the generic point of the base. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
universe u
namespace BCHM.Session1

variable {k L Ω : Type u} [Field k] [Field L] [Field Ω]
  {X U : Variety k} {Y : Variety L} {π : X.S ⟶ U.S}

theorem field_map_of_generic (g : Y.S ⟶ X.S) (h : g (genericPoint Y.S) = genericPoint X.S) :
    ∃ i : X.F →+* Y.F, Y.S.fromSpecStalk (genericPoint Y.S) ≫ g =
      Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S) := by
  have aux (x : Y.S) (y : X.S) (eq : g x = y) :
      ∃ e : X.S.presheaf.stalk y →+* Y.S.presheaf.stalk x,
      Y.S.fromSpecStalk x ≫ g = Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk y := by
    subst y
    exact ⟨(g.stalkMap x).hom,(Scheme.SpecMap_stalkMap_fromSpecStalk g).symm⟩
  exact aux _ _ h

theorem ordinary_fibre (hx : IsNormal X.S) (hc : Contraction π) :
    ∃ (V : Variety U.F) (p : V.S ⟶ X.S),
      IsNormal V.S ∧ IsHProjective V.toSpec ∧
      IsPullback p V.toSpec π (U.S.fromSpecStalk (genericPoint U.S)) ∧
      Function.Injective p ∧ p (genericPoint V.S) = genericPoint X.S := by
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
  have : Surjective π := ⟨hc.2.2.1⟩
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
  have hq : IsProjectiveMorphism q := IsProjectiveMorphism.baseChange hc.1.1 g
  have : IsProper q := isProper_of_isProjectiveMorphism _ hq
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian q
  let V : Variety U.F := ⟨R,q,hq.isHQuasiProjective⟩
  exact ⟨V,p,hn,hq,hs,p.isEmbedding.injective,
    (congrArg p ((genericPoint_spec R).eq hgen)).trans hw'⟩

theorem geometric_square {V : Variety U.F} {p : V.S ⟶ X.S}
    (hs : IsPullback p V.toSpec π (U.S.fromSpecStalk (genericPoint U.S))) (i : U.F →+* Ω) :
    ∃ b : pullback π (Generic.point U i) ⟶ V.S,
      IsPullback b (pullback.snd π (Generic.point U i)) V.toSpec
        (Spec.map (CommRingCat.ofHom i)) ∧ b ≫ p = pullback.fst π (Generic.point U i) := by
  have h : IsPullback (pullback.fst π (Generic.point U i)) (pullback.snd π (Generic.point U i))
      π (Spec.map (CommRingCat.ofHom i) ≫ U.S.fromSpecStalk (genericPoint U.S)) :=
    IsPullback.of_hasPullback _ _
  exact ⟨_,h.of_right' hs, hs.lift_fst _ _ _⟩

end BCHM.Session1
end

