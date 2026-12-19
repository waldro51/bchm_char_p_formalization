module
public import BCHM.Session4.FlatNormalize
public import StacksFrontier.AlgebraicGeometry.Blowup.Separation
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X U : Variety k}

private theorem blowupAway (I : X.S.IdealSheafData) (V : X.S.Opens)
    (h : Disjoint (V : Set X.S) (I.support : Set X.S)) :
    IsIso (blowUpToBase I ∣_ V) := by
  have hv : I.comap V.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    exact bot_unique fun y hy => Set.disjoint_left.mp h y.property hy
  have hc : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap V.ι) := by
    rw [hv]
    exact Stacks.Divisors.isEffectiveCartierDivisor_top
  obtain ⟨e,he,_⟩ := exists_iso_blowUp_comap_opens_exceptionalIdeal I V
  have : IsIso (e.hom ≫ blowUpToBase I ∣_ V) := he.symm ▸
    isIso_blowUpToBase_of_isEffectiveCartierDivisor _ hc
  exact IsIso.of_isIso_comp_left e.hom _

private theorem idealNonzero (I : X.S.IdealSheafData) (V : X.S.Opens)
    (h : Disjoint (V : Set X.S) (I.support : Set X.S)) (hv : (V : Set X.S).Nonempty) :
    I ≠ ⊥ := by
  rintro rfl
  obtain ⟨x,hx⟩ := hv
  rw [Scheme.IdealSheafData.support_bot] at h
  exact Set.disjoint_left.mp h hx trivial

/-- Present the strict transform as the blowup in the inverse-image centre.
Its canonical map to the fibre product remains a closed immersion after
normalizing the new base. -/
theorem normalizedStrictTransform (π : X.S ⟶ U.S) (hp : ProjectiveOver π)
    (hu : IsNormal U.S) (hs : Function.Surjective π) (V : U.S.Opens)
    (hv : genericPoint U.S ∈ V) (I : U.S.IdealSheafData)
    (hI : Disjoint (V : Set U.S) (I.support : Set U.S)) (hf : Flat (strictTransformToBlowUp π I)) :
    ∃ (Y W : Variety k) (β : Modification Y U) (α : Modification W X) (g : W.S ⟶ Y.S),
      IsNormal Y.S ∧ IsIso (β.f ∣_ V) ∧ IsIso (α.f ∣_ π ⁻¹ᵁ V) ∧
      (∃ h : α.f ≫ π = g ≫ β.f, IsClosedImmersion (pullback.lift α.f g h)) ∧
      ProjectiveOver g ∧ Flat g := by
  let J := I.comap π
  have hJ : Disjoint ((π ⁻¹ᵁ V) : Set X.S) (J.support : Set X.S) := by
    unfold J
    rw [Scheme.IdealSheafData.support_comap]
    exact hI.preimage π
  have hI0 := idealNonzero I V hI ⟨_,hv⟩
  obtain ⟨x,hx⟩ := hs (genericPoint U.S)
  have hJ0 := idealNonzero J _ hJ ⟨x,by change π x ∈ V; rwa [hx]⟩
  have := isIntegral_blowUp I hI0
  have := isIntegral_blowUp J hJ0
  have hb := Resolution.projective_blowUp (X := U) I
  have ha := Resolution.projective_blowUp (X := X) J
  have := isProper_of_isProjectiveMorphism _ hb
  have := isProper_of_isProjectiveMorphism _ ha
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase J)
  let B : Variety k := ⟨blowUp I,blowUpToBase I ≫ U.toSpec,
    Resolution.quasiProjective_comp (X := U) _ hb⟩
  let T : Variety k := ⟨blowUp J,blowUpToBase J ≫ X.toSpec,
    Resolution.quasiProjective_comp (X := X) _ ha⟩
  obtain ⟨b,eb⟩ := Resolution.modification_of_birational (T := B) (X := U) (blowUpToBase I)
    ⟨hb,rfl⟩ (isBirational_blowUpToBase I hI0)
  obtain ⟨a,ea⟩ := Resolution.modification_of_birational (T := T) (X := X) (blowUpToBase J)
    ⟨ha,rfl⟩ (isBirational_blowUpToBase J hJ0)
  let e := (Over.forget X.S).mapIso (strictTransformBlowUpIso π I)
  let j := (Stacks.StrictTransform.ideal π (blowUpToBase I) (exceptionalIdeal I)).subschemeι
  let i : T.S ⟶ pullback π (blowUpToBase I) := e.inv ≫ j
  have hi : IsClosedImmersion i := by unfold i; infer_instance
  let f : T.S ⟶ B.S := i ≫ pullback.snd π (blowUpToBase I)
  have hfst : i ≫ pullback.fst π (blowUpToBase I) = blowUpToBase J := by
    rw [show i = e.inv ≫ j from rfl,Category.assoc]
    exact (strictTransformBlowUpIso π I).inv.w
  have he : blowUpToBase J ≫ π = f ≫ blowUpToBase I := by
    rw [← hfst,Category.assoc,pullback.condition]
    exact (Category.assoc _ _ _).symm
  have he' : a.f ≫ π = f ≫ b.f := by rwa [ea,eb]
  refine normalBaseChange π hu hs V hv b a f (by rw [eb];exact blowupAway I V hI)
    (by rw [ea];exact blowupAway J _ hJ) he' ?_ ⟨?_,?_⟩ ?_
  · have hcl (u : T.S ⟶ X.S) (v : B.S ⟶ U.S) (hu : u = blowUpToBase J)
        (hv : v = blowUpToBase I) (h : u ≫ π = f ≫ v) :
        IsClosedImmersion (pullback.lift u f h) := by
      subst u v
      have : pullback.lift (blowUpToBase J) f h = i := by
        apply pullback.hom_ext
        · rw [pullback.lift_fst,hfst]
        · exact pullback.lift_snd _ _ _
      rwa [this]
    exact hcl _ _ ea eb _
  · exact IsHProjective.comp_isClosedImmersion i (IsProjectiveMorphism.baseChange hp.1 _)
  · change f ≫ blowUpToBase I ≫ U.toSpec = blowUpToBase J ≫ X.toSpec
    rw [← Category.assoc,← he,Category.assoc,hp.2]
  · change Flat ((e.inv ≫ j) ≫ pullback.snd π (blowUpToBase I))
    rw [Category.assoc]
    exact inferInstanceAs (Flat (e.inv ≫ strictTransformToBlowUp π I))

end BCHM.Session4
end
end
