module

public import BCHM.Types.BasePointFree
public import BCHM.Session5.DesContraction
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import BCHM.Session5.MovContractions
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] {X B Y : Variety k}

theorem flatNormalOver {G : Variety k} (a : Modification G X) (hx : IsNormal X.S)
    (U : X.S.Opens) [Nonempty (a.f ⁻¹ᵁ U).toScheme] (hi : IsIso (a.f ∣_ U)) :
    IsNormal (a.f ⁻¹ᵁ U).toScheme := by
  let j := (a.f ⁻¹ᵁ U).ι
  have hq : IsOpenImmersion (j ≫ a.f) := by
    rw [show j ≫ a.f = (a.f ∣_ U) ≫ U.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have := isIntegral_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι
  apply (isNormal_iff_stalk_normal _).mpr
  intro y
  let e := (asIso ((j ≫ a.f).stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨inferInstance, @IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩

section
variable {U V : Variety k}

private theorem graphOpenWithMono (f : X.S ⟶ U.S) (hf : ProjectiveOver f) (b : Modification V U)
    (O : U.S.Opens) (hη : f (genericPoint X.S) ∈ O) (hiso : IsIso (b.f ∣_ O)) :
    ∃ (T : Variety k) (a : Modification T X) (g : T.S ⟶ V.S),
      ProjectiveOver g ∧ g ≫ b.f = a.f ≫ f ∧ IsIso (a.f ∣_ (f ⁻¹ᵁ O)) ∧
      ∀ {Y : Scheme.{u}} (u v : Y ⟶ T.S), u ≫ a.f = v ≫ a.f → u ≫ g = v ≫ g → u = v := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have := isProper_of_isProjectiveMorphism b.f b.projective.1
  let A := f ⁻¹ᵁ O
  have hd : Dense (A : Set X.S) := A.isOpen.dense ⟨_, hη⟩
  have : NoetherianSpace A.toScheme := NoetherianSpace.set (A : Set X.S)
  let j := f ∣_ O ≫ inv (b.f ∣_ O) ≫ (b.f ⁻¹ᵁ O).ι
  have hj : j ≫ b.f = A.ι ≫ f := by
    unfold j
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι,
      IsIso.inv_hom_id_assoc, morphismRestrict_ι]
  let p := OpenGraphClosure.projection f b.f A j hj
  let g := OpenGraphClosure.secondProjection f b.f A j hj
  have := OpenGraphClosure.isIntegral_closure f b.f A j hj hd
  have := OpenGraphClosure.isIso_projection_restrict f b.f A j hj
  have hi : IsIso (p ∣_ A) := by
    unfold p morphismRestrict
    infer_instance
  have hb : IsBirational p := by
    apply isBirational_of_isIso_morphismRestrict p A hi
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      obtain ⟨t, _⟩ := (p ∣_ A).homeomorph.surjective ⟨_, hη⟩
      exact ((genericPoint_spec _).specializes (Set.mem_univ t.val)).mem_open
        (p ⁻¹ᵁ A).isOpen t.property
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      exact hη
  have he : g ≫ b.f = p ≫ f := by
    unfold g p OpenGraphClosure.secondProjection OpenGraphClosure.projection
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hfst : IsProjectiveMorphism (pullback.fst f b.f) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry b.f f) (Iso.refl X.S) (by simp)
      (IsProjectiveMorphism.baseChange b.projective.1 f)
  have hp : IsProjectiveMorphism p :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion
      (OpenGraphClosure.closureι f b.f A j hj) hfst
  have hg : IsProjectiveMorphism g :=
    Stacks.HProjective.IsHProjective.comp_isClosedImmersion
      (OpenGraphClosure.closureι f b.f A j hj) (IsProjectiveMorphism.baseChange hf.1 b.f)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let T : Variety k := ⟨OpenGraphClosure.closure f b.f A j hj, p ≫ X.toSpec,
    Resolution.quasiProjective_comp (X := X) p hp⟩
  obtain ⟨a, ha⟩ := Resolution.modification_of_birational (T := T) (X := X) p ⟨hp, rfl⟩ hb
  refine ⟨T, a, g, ⟨hg, ?_⟩, by rw [ha]; exact he,by rw [ha]; exact hi,?_⟩
  · rw [← b.projective.2, ← Category.assoc, he, Category.assoc, hf.2]
  intro Y u v h₁ h₂
  rw [ha] at h₁
  apply (cancel_mono (OpenGraphClosure.closureι f b.f A j hj)).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact h₁
  rw [Category.assoc,Category.assoc]
  exact h₂

end

/-- A normal contraction pulls back to its main graph after a modification
of the normal base. Normalization agrees with the original contraction
on the open where the base modification was an isomorphism. -/
theorem refineFlatContraction (f : X.S ⟶ B.S) (hf : Contraction f)
    (hx : IsNormal X.S) (d : Modification Y B) (hy : IsNormal Y.S)
    (V : B.S.Opens) (hη : f (genericPoint X.S) ∈ V) (hd : IsIso (d.f ∣_ V)) :
    ∃ (G W : Variety k) (a : Modification G X) (ν : Modification W G) (g : G.S ⟶ Y.S),
      (∃ e : a.f ≫ f = g ≫ d.f, IsClosedImmersion (Limits.pullback.lift a.f g e)) ∧
      IsNormal W.S ∧ AlgebraicGeometry.IsFinite ν.f ∧ Contraction (ν.f ≫ g) ∧
      IsIso ((ν.f ≫ a.f) ∣_ (f ⁻¹ᵁ V)) := by
  obtain ⟨G,a,g,hg,he,ha,hj⟩ := graphOpenWithMono f hf.1 d V hη hd
  obtain ⟨W,ν,hw,hν⟩ := Resolution.normalization G
  let : AlgebraicGeometry.IsFinite ν.f := hν
  have hproj : ProjectiveOver (ν.f ≫ g) :=
    ⟨IsProjectiveMorphism.comp ν.projective.1 hg.1,by rw [Category.assoc,hg.2,ν.projective.2]⟩
  let p := NV.chainMod ν a
  have hc : Contraction (ν.f ≫ g) := NV.cancelBaseModification d _ hproj hy (by
    rw [Category.assoc,he,← Category.assoc]
    exact NV.contractionComp (NV.contractionOfModification p hx) hf)
  let e := Limits.pullback.lift a.f g he.symm
  have : Mono e := ⟨fun u v eq => hj u v (by
    have h := congrArg (fun k => k ≫ Limits.pullback.fst f d.f) eq
    simpa [e,Category.assoc] using h) (by
    have h := congrArg (fun k => k ≫ Limits.pullback.snd f d.f) eq
    simpa [e,Category.assoc] using h)⟩
  have : IsProper d.f := isProper_of_isProjectiveMorphism _ d.projective.1
  have : IsProper (e ≫ Limits.pullback.fst f d.f) := by
    simpa [e] using isProper_of_isProjectiveMorphism _ a.projective.1
  have : IsProper e := IsProper.of_comp e (Limits.pullback.fst f d.f)
  have hclosed : IsClosedImmersion e :=
    (IsClosedImmersion.iff_isProper_and_mono e).mpr ⟨inferInstance,inferInstance⟩
  let O := f ⁻¹ᵁ V
  have : Nonempty (a.f ⁻¹ᵁ O).toScheme := by
    obtain ⟨y,hy⟩ := (Resolution.surjective a) (genericPoint X.S)
    exact ⟨⟨y,by change a.f y ∈ O; rwa [hy]⟩⟩
  have : IsNormal (a.f ⁻¹ᵁ O).toScheme := flatNormalOver a hx O ha
  have : Nonempty (ν.f ⁻¹ᵁ (a.f ⁻¹ᵁ O)).toScheme := by
    obtain ⟨x,hx⟩ := Classical.choice (show Nonempty (a.f ⁻¹ᵁ O).toScheme from inferInstance)
    obtain ⟨w,rfl⟩ := (Resolution.surjective ν) x
    exact ⟨⟨w,hx⟩⟩
  have : IsIntegral (a.f ⁻¹ᵁ O).toScheme := isIntegral_of_isOpenImmersion (a.f ⁻¹ᵁ O).ι
  have : IsIntegral (ν.f ⁻¹ᵁ (a.f ⁻¹ᵁ O)).toScheme :=
    isIntegral_of_isOpenImmersion (ν.f ⁻¹ᵁ (a.f ⁻¹ᵁ O)).ι
  have hνiso : IsIso (ν.f ∣_ a.f ⁻¹ᵁ O) :=
    isIso_of_isIntegralHom_of_isBirational_of_isNormal _ (ν.birational.morphismRestrict _)
  refine ⟨G,W,a,ν,g,⟨he.symm,hclosed⟩,hw,hν,hc,?_⟩
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hνiso ha

end BCHM.BPF
end
