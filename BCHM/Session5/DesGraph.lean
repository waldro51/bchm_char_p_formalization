module

public import BCHM.Session5.DesContraction
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve

/-! Resolve a contraction after modifying its base, using the integral graph. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W V U : Variety k}

lemma graphOpenStrong (f : X.S ⟶ U.S) (hf : ProjectiveOver f) (b : Modification V U)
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

lemma graphOpen (f : X.S ⟶ U.S) (hf : ProjectiveOver f) (b : Modification V U)
    (h : IsoAt b.f (f (genericPoint X.S))) :
    ∃ (T : Variety k) (a : Modification T X) (g : T.S ⟶ V.S),
      ProjectiveOver g ∧ g ≫ b.f = a.f ≫ f := by
  obtain ⟨O,hη,hi⟩ := h
  obtain ⟨T,a,g,hg,he,_⟩ := graphOpenStrong f hf b O hη hi
  exact ⟨T,a,g,hg,he⟩

lemma contractionGraph (f : X.S ⟶ U.S) (hf : Contraction f) (b : Modification V U) :
    ∃ (T : Variety k) (a : Modification T X) (g : T.S ⟶ V.S),
      ProjectiveOver g ∧ g ≫ b.f = a.f ≫ f := by
  have := isProper_of_isProjectiveMorphism b.f b.projective.1
  obtain ⟨O, ⟨u, hu⟩, hi⟩ := isoOpenOfBirational b.f b.birational
  obtain ⟨x, rfl⟩ := hf.2.2.1 u
  exact graphOpen f hf.1 b ⟨O,(genericPoint_specializes x).mem_open (f ⁻¹ᵁ O).isOpen hu,hi⟩

lemma regularOverModified {p : ℕ} [Fact p.Prime] [CharP k p]
    (hr : (frobenius k p).Finite) (f : X.S ⟶ U.S) (hx : IsNormal X.S)
    (hf : Contraction f) (b : Modification V U) (hv : IsNormal V.S) :
    ∃ (Y : Variety k) (a : Modification Y X) (g : Y.S ⟶ V.S),
      Regular Y ∧ Contraction g ∧ g ≫ b.f = a.f ≫ f := by
  obtain ⟨T, c, q, hp, he⟩ := contractionGraph f hf b
  obtain ⟨R, ν, hn, _⟩ := Resolution.normalization T
  obtain ⟨Y, d, _, hy, _⟩ := initialResolution hr hn
  let e := chainMod d ν
  let a := chainMod e c
  let g := e.f ≫ q
  have h : g ≫ b.f = a.f ≫ f := by
    change (e.f ≫ q) ≫ b.f = (e.f ≫ c.f) ≫ f
    rw [Category.assoc, he, Category.assoc]
  have hgc : Contraction (g ≫ b.f) := by
    rw [h]
    exact contractionComp (contractionOfModification a hx) hf
  have hg : ProjectiveOver g := ⟨IsProjectiveMorphism.comp e.projective.1 hp.1, by
    unfold g
    rw [Category.assoc, hp.2, e.projective.2]⟩
  exact ⟨Y, a, g, hy, cancelBaseModification b g hg hv hgc, h⟩

lemma modelDimension (a : Modification W X) :
    topologicalKrullDim W.S = topologicalKrullDim X.S := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  exact a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap

end BCHM.NV
end
end
