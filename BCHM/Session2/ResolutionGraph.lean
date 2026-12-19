module

public import BCHM.Session2.ResolutionStalk
public import StacksFrontier.AlgebraicGeometry.HProjective.QuasiProjectiveOfHQuasiProjective
public import StacksFrontier.AlgebraicGeometry.HProjective.AffineMorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.Composite
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y W T : Variety k}

/-- Projectivity over a quasi-projective base preserves quasi-projectivity over k. -/
theorem quasiProjective_comp {T : Scheme.{u}} (f : T ⟶ X.S)
    (hf : IsProjectiveMorphism f) : Stacks.HProjective.IsHQuasiProjective (f ≫ X.toSpec) := by
  have hX := (isQuasiProjective_iff_hProjectiveIsQuasiProjective X.toSpec).mpr
    (Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective)
  exact Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform _
    ((isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mp
      (IsQuasiProjective.comp _ _ hf.isQuasiProjective hX))

/-- Finite maps to a quasi-projective base admit projective embeddings over it. -/
theorem finiteProjective {T : Scheme.{u}} (f : T ⟶ X.S)
    [AlgebraicGeometry.IsFinite f] : IsProjectiveMorphism f := by
  obtain ⟨_, M, hi, ha⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective X.toSpec X.quasiProjective
  have hM := Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine X.toSpec M ha
  have hp := Stacks.HProjective.isHQuasiProjective_of_isAmple_base_of_isAffineHom
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform f M hM
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr ⟨hp, inferInstance⟩

private theorem generic_data {T S : Scheme.{u}} (f : T ⟶ S) (x : T) (y : S)
    (h : f x = y) (hi : IsIso (f.stalkMap x)) :
    ∃ e : S.presheaf.stalk y ≅ T.presheaf.stalk x,
      T.fromSpecStalk x ≫ f = Spec.map e.hom ≫ S.fromSpecStalk y := by
  subst y
  exact ⟨asIso (f.stalkMap x), (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm⟩

theorem modification_of_birational (f : T.S ⟶ X.S)
    (hproj : ProjectiveOver f) (hb : IsBirational f) :
    ∃ a : Modification T X, a.f = f := by
  have hη : genericPoint T.S ∈ genericPoints T.S := by rw [genericPoints_eq_singleton]; exact rfl
  have h := hb.bijOn.mapsTo hη
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at h
  obtain ⟨e, he⟩ := generic_data f _ _ h (hb.isIso_stalkMap _ hη)
  exact ⟨⟨f, hproj, e.commRingCatIsoToRingEquiv, he⟩, rfl⟩

theorem normalization (X : Variety k) :
    ∃ (T : Variety k) (ν : Modification T X), IsNormal T.S ∧ AlgebraicGeometry.IsFinite ν.f := by
  obtain ⟨n, i, _, _, hi⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  have : LocallyOfFiniteType X.toSpec := by rw [← hi]; infer_instance
  let hX := finite_irreducibleComponents_of_locallyOfFiniteType k X.toSpec
  let ν := X.S.normalization hX
  have hν : AlgebraicGeometry.IsFinite ν := isFinite_normalizationOverField k X.toSpec
  have hp := finiteProjective (X := X) ν
  have : IsLocallyNoetherian (X.S.normalizationScheme hX) :=
    LocallyOfFiniteType.isLocallyNoetherian ν
  let T : Variety k := ⟨X.S.normalizationScheme hX, ν ≫ X.toSpec,
    quasiProjective_comp (X := X) ν hp⟩
  obtain ⟨a, ha⟩ := modification_of_birational (T := T) (X := X) ν ⟨hp, rfl⟩
    (X.S.isBirational_normalization hX)
  exact ⟨T, a, X.S.isNormal_normalizationScheme hX, ha.symm ▸ hν⟩

end BCHM.Resolution
end
end
