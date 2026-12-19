module

public import BCHM.Session5.MovField
public import BCHM.Session5.MovStrict
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Restriction of the Stein map and of parametrized curves to the flat open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X B T U : Variety k} {π : X.S ⟶ U.S}
attribute [local instance] Variety.scalars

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

theorem liftMemberToOpen (f : T.S ⟶ B.S) (V : B.S.Opens) (b : V.toScheme)
    (C : Curve X) (j : C.T.S ⟶ T.S) (hj : Set.range j = f ⁻¹' {b.val}) :
    ∃ i : C.T.S ⟶ (f ⁻¹ᵁ V).toScheme, i ≫ (f ⁻¹ᵁ V).ι = j ∧
      Set.range i = (f ∣_ V) ⁻¹' {b} := by
  have hr : Set.range j ⊆ Set.range (f ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι,hj]
    exact Set.preimage_mono (Set.singleton_subset_iff.mpr b.property)
  let i := IsOpenImmersion.lift (f ⁻¹ᵁ V).ι j hr
  have he : i ≫ (f ⁻¹ᵁ V).ι = j := IsOpenImmersion.lift_fac _ _ _
  have hi (x : C.T.S) : (i x).val = j x := congrArg
    (fun q : C.T.S ⟶ T.S => q x) he
  refine ⟨i,he,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨u,rfl⟩
    refine Subtype.ext ((morphismRestrict_base_coe f V (i u)).trans ?_)
    rw [hi]
    exact hj.le (Set.mem_range_self _)
  · intro hx
    have hm : x.val ∈ Set.range j := hj.ge ((morphismRestrict_base_coe f V x).symm.trans
      (congrArg Subtype.val (show (f ∣_ V) x = b from hx)))
    obtain ⟨u,hu⟩ := hm
    exact ⟨u,Subtype.ext ((hi u).trans hu)⟩

end BCHM.NR
end
