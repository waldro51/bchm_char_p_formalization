module

public import BCHM.Session4.FlatChange
public import BCHM.Session4.ExDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X U T B Y : Variety k}

theorem isIsoNormalRestriction (hu : IsNormal U.S) (b : Modification B U)
    (q : Modification Y B) [AlgebraicGeometry.IsFinite q.f] (V : U.S.Opens)
    (hv : genericPoint U.S ∈ V) (hib : IsIso (b.f ∣_ V)) : IsIso (q.f ∣_ b.f ⁻¹ᵁ V) := by
  let A := b.f ⁻¹ᵁ V
  obtain ⟨t,ht⟩ := Resolution.surjective b (genericPoint U.S)
  have ht' : t ∈ A := by change b.f t ∈ V; rwa [ht]
  obtain ⟨z,hz⟩ := Resolution.surjective q t
  have : Nonempty A.toScheme := ⟨⟨t,ht'⟩⟩
  have : Nonempty (q.f ⁻¹ᵁ A).toScheme := ⟨⟨z,by change q.f z ∈ A;rwa [hz]⟩⟩
  have := isIntegral_of_isOpenImmersion A.ι
  have := isIntegral_of_isOpenImmersion (q.f ⁻¹ᵁ A).ι
  have : IsOpenImmersion (A.ι ≫ b.f) := by
    unfold A
    rw [← morphismRestrict_ι]
    infer_instance
  have : IsNormal A.toScheme := by
    apply (isNormal_iff_stalk_normal _).mpr
    intro y
    let e := (asIso ((A.ι ≫ b.f).stalkMap y)).commRingCatIsoToRingEquiv
    exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e (hu.stalk_normal _)⟩
  exact isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (q.birational.morphismRestrict A)

/-- Normalize a birational base change after flattening. Flatness ensures that
the base-changed total space is still integral, and the graph square remains closed. -/
theorem normalBaseChange (π : X.S ⟶ U.S) (hu : IsNormal U.S) (hs : Function.Surjective π)
    (V : U.S.Opens) (hv : genericPoint U.S ∈ V)
    (b : Modification B U) (a : Modification T X) (f : T.S ⟶ B.S)
    (hib : IsIso (b.f ∣_ V)) (hia : IsIso (a.f ∣_ π ⁻¹ᵁ V))
    (he : a.f ≫ π = f ≫ b.f) (hcl : IsClosedImmersion (pullback.lift a.f f he))
    (hp : ProjectiveOver f) (hf : Flat f) :
    ∃ (Y W : Variety k) (β : Modification Y U) (α : Modification W X) (g : W.S ⟶ Y.S),
      IsNormal Y.S ∧ IsIso (β.f ∣_ V) ∧ IsIso (α.f ∣_ π ⁻¹ᵁ V) ∧
      (∃ h : α.f ≫ π = g ≫ β.f, IsClosedImmersion (pullback.lift α.f g h)) ∧
      ProjectiveOver g ∧ Flat g := by
  obtain ⟨Y,q,hy,hq⟩ := Resolution.normalization B
  have hq' := isIsoNormalRestriction hu b q V hv hib
  have hpre : a.f ⁻¹ᵁ (π ⁻¹ᵁ V) = f ⁻¹ᵁ (b.f ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage,he,Scheme.Hom.comp_preimage]
  have ht : (f ⁻¹ᵁ (b.f ⁻¹ᵁ V) : Set T.S).Nonempty := by
    obtain ⟨x,hx⟩ := hs (genericPoint U.S)
    obtain ⟨t,ht⟩ := Resolution.surjective a x
    rw [← hpre]
    exact ⟨t,by change π (a.f t) ∈ V; rwa [ht,hx]⟩
  obtain ⟨hI,hi,hbir⟩ := flatPullbackProjection f q _ hq' ht
  let p := pullback.fst f q.f
  let g := pullback.snd f q.f
  have hp' : IsProjectiveMorphism p :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry q.f f) (Iso.refl T.S) (by simp [p])
      (IsProjectiveMorphism.baseChange q.projective.1 f)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let W : Variety k := ⟨pullback f q.f,p ≫ T.toSpec,Resolution.quasiProjective_comp (X := T) p hp'⟩
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational (T := W) (X := T) p ⟨hp',rfl⟩ hbir
  refine ⟨Y,W,composeModification q b,composeModification c a,g,hy,
    Resolution.restrict_comp q.f b.f V hq' hib,?_,?_,⟨IsProjectiveMorphism.baseChange hp.1 q.f,?_⟩,
    inferInstanceAs (Flat (pullback.snd f q.f))⟩
  · apply Resolution.restrict_comp c.f a.f _ _ hia
    rwa [hc,hpre]
  · change ∃ h : (c.f ≫ a.f) ≫ π = g ≫ q.f ≫ b.f, IsClosedImmersion (pullback.lift (c.f ≫ a.f) g h)
    rw [hc]
    exact baseChangeGraph π b.f a.f f he hcl q.f
  · change g ≫ Y.toSpec = p ≫ T.toSpec
    rw [← q.projective.2,← hp.2,← Category.assoc,← Category.assoc]
    exact congrArg (fun t : pullback f q.f ⟶ B.S => t ≫ B.toSpec) pullback.condition.symm

end BCHM.Session4
end
end
