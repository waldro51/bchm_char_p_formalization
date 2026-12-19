module

public import BCHM.Intersection
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import BCHM.Session1.Restriction
public import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-!
# Constants on the ordinary generic fibre of a contraction

Remove the images of the finitely many poles of a rational function that
is regular on the generic fibre. On the resulting open the pushforward of
the structure sheaf supplies a unique section downstairs. This argument
uses no geometric reducedness or perfection of the function field.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.Foundations.Localization
attribute [local instance] Variety.scalars
variable {k L : Type u} [Field k] [Field L] {X U : Variety k} {Y : Variety L}

section
/- This compatibility of germs and pullback follows the argument of
Session 1's GenericPoint, allowing different base fields. -/
variable {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

private theorem fieldRestriction (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    {O : X.S.Opens} [Nonempty O] [Nonempty (f ⁻¹ᵁ O)] (s : Γ(X.S,O)) :
    e (X.S.germToFunctionField O s) = Y.S.germToFunctionField _ (f.app O s) := by
  obtain ⟨y,hy⟩ := Classical.arbitrary (f ⁻¹ᵁ O)
  let φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom e
  have h : X.S.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫ φ =
      f.stalkMap y ≫ Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (f y))).mp
    simp only [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact he.symm
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (x := f y) (U := O) hy,
    ← Y.S.algebraMap_germ_eq_germToFunctionField hy,← f.germ_stalkMap_apply O y hy]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) (X.S.presheaf.germ O _ hy s)



private theorem pull_germ [IsDominant f]
    {O : X.S.Opens} [Nonempty O] [Nonempty (f ⁻¹ᵁ O)] (s : Γ(X.S,O)) :
    dominantFunctionFieldMap f (X.S.germToFunctionField O s) =
      Y.S.germToFunctionField _ (f.app O s) := by
  obtain ⟨y,hy⟩ := Classical.arbitrary (f ⁻¹ᵁ O)
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (x := f y) (U := O) hy,
    ← Y.S.algebraMap_germ_eq_germToFunctionField hy,← f.germ_stalkMap_apply O y hy,
    dominantFunctionFieldMap_algebraMap]

end

variable {π : X.S ⟶ U.S} {C : Variety U.F} {i : C.S ⟶ X.S}

theorem dominant (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S))) : IsDominant i := by
  have : Surjective π := ⟨hc.2.2.1⟩
  obtain ⟨x,hx,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
    (genericPoint U.S) (genericPoint X.S) (map_genericPoint_of_isDominant π)
  have e : i (hs.isoPullback.inv x) = genericPoint X.S := by
    rw [← Scheme.Hom.comp_apply, hs.isoPullback_inv_fst]; exact hx
  apply ((tfae_isDominant_of_isIntegral i).out 1 2).mpr
  have h := (genericPoint_specializes (hs.isoPullback.inv x)).map i.continuous
  rw [e] at h
  exact (h.antisymm (genericPoint_specializes _)).eq

private theorem generic_scalar (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S))) :
    C.S.fromSpecStalk (genericPoint C.S) ≫ (i ≫ π) =
      Spec.map (CommRingCat.ofHom (algebraMap U.F C.F)) ≫ U.S.fromSpecStalk (genericPoint U.S) := by
  rw [hs.w,← Category.assoc]
  apply congrArg (· ≫ U.S.fromSpecStalk (genericPoint U.S))
  rw [show C.toSpec = C.S.toSpecΓ ≫ Spec.map C.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of U.F)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
  rfl

theorem constant_map (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    [IsDominant i] (c : k) :
    dominantFunctionFieldMap i (algebraMap k X.F c) =
      algebraMap U.F C.F (algebraMap k U.F c) := by
  let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
  change dominantFunctionFieldMap i (X.S.germToFunctionField ⊤ (X.toSpec.appTop t)) =
    algebraMap U.F C.F (U.S.germToFunctionField ⊤ (U.toSpec.appTop t))
  have : Nonempty (i ⁻¹ᵁ ⊤) := ⟨⟨genericPoint C.S,trivial⟩⟩
  have : Nonempty ((i ≫ π) ⁻¹ᵁ ⊤) := ⟨⟨genericPoint C.S,trivial⟩⟩
  rw [← hc.1.2,pull_germ (f := i) (O := ⊤),fieldRestriction (generic_scalar hs) (O := ⊤)]
  rfl

private theorem descend (hx : IsNormal X.S) (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S)))
    [IsDominant i] [IsPreimmersion i] (f : X.F)
    (hf : IsSection 0 ⊤ 1 (dominantFunctionFieldMap i f)) :
    ∃ c : U.F, algebraMap U.F C.F c = dominantFunctionFieldMap i f := by
  by_cases h0 : f = 0
  · exact ⟨0,by simp [h0]⟩
  have hne := (map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mpr h0
  let D := {P : Prime X | ord P f < 0}
  have hd : D.Finite := (finiteOrderSupport f).subset fun P hp => ne_of_lt hp
  let E := ⋃ P ∈ D, closure ({π P.val} : Set U.S)
  have hE : IsClosed E := hd.isClosed_biUnion fun _ _ => isClosed_closure
  let O : U.S.Opens := ⟨Eᶜ,hE.isOpen_compl⟩
  have ho : genericPoint U.S ∈ O := by
    intro h
    obtain ⟨P,hP,hg⟩ := Set.mem_iUnion₂.mp h
    have hp : π P.val = genericPoint U.S :=
      ((specializes_iff_mem_closure.mpr hg).antisymm (genericPoint_specializes _)).eq
    obtain ⟨x,hx',_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
      (genericPoint U.S) P.val hp
    have e : i (hs.isoPullback.inv x) = P.val := by
      rw [← Scheme.Hom.comp_apply,hs.isoPullback_inv_fst]; exact hx'
    let Q : Prime C := ⟨hs.isoPullback.inv x,by
      rw [← coheight_eq_of_isDominant_of_isPreimmersion i,e,P.property]⟩
    have hq : 0 ≤ ord Q (dominantFunctionFieldMap i f) := by
      simpa using hf.resolve_left hne Q trivial
    rw [ord,ord_dominantFunctionFieldMap_of_isPreimmersion,show i.base Q.val = P.val from e] at hq
    exact hq.not_gt hP
  have : Nonempty O := ⟨⟨_,ho⟩⟩
  have : Surjective π := ⟨hc.2.2.1⟩
  have he : π (i (genericPoint C.S)) = genericPoint U.S := by
    rw [map_genericPoint_of_isDominant i,map_genericPoint_of_isDominant π]
  have ho' : π (i (genericPoint C.S)) ∈ O := he.symm ▸ ho
  have : Nonempty (π ⁻¹ᵁ O) := ⟨⟨_,ho'⟩⟩
  have : Nonempty (i ⁻¹ᵁ (π ⁻¹ᵁ O)) := ⟨⟨_,ho'⟩⟩
  have : Nonempty ((i ≫ π) ⁻¹ᵁ O) := ⟨⟨genericPoint C.S,ho'⟩⟩
  have hb (P : Prime X) (hP : P.val ∈ π ⁻¹ᵁ O) : 0 ≤ ord P f := by
    by_contra! hn
    exact hP (Set.mem_iUnion₂.mpr ⟨P,hn,subset_closure (Set.mem_singleton _)⟩)
  obtain ⟨u,hu,-⟩ := regularInCodimensionOne hx _ _ hb
  obtain ⟨t,ht⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hc.2.2.2 O)).surjective u
  refine ⟨U.S.germToFunctionField O t,?_⟩
  rw [fieldRestriction (generic_scalar hs) t,← hu,← ht,pull_germ (f := i)]
  rfl

theorem constants (hx : IsNormal X.S) (hc : Contraction π)
    (hs : IsPullback i C.toSpec π (U.S.fromSpecStalk (genericPoint U.S))) :
    hZero (0 : Divisor C) = 1 := by
  have := dominant hc hs
  have : IsPreimmersion i := MorphismProperty.of_isPullback hs.flip inferInstance
  have e : Submodule.span U.F {t : C.F | IsSection 0 ⊤ 1 t} =
      Submodule.span U.F ({1} : Set C.F) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro t ht
      obtain ⟨f,rfl⟩ := (functionFieldEquivOfIsDominantOfIsPreimmersion i).surjective t
      obtain ⟨c,hc⟩ := descend hx hc hs f ht
      exact Submodule.mem_span_singleton.mpr ⟨c,by rw [Algebra.smul_def,mul_one]; exact hc⟩
    · apply Submodule.span_mono
      rintro _ (rfl : _ = (1 : C.F))
      exact Or.inr fun _ _ => by simp [ord]
  rw [hZero,e,finrank_span_singleton one_ne_zero]

end BCHM.Foundations.Localization
end
