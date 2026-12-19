module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Preimage
public import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.ProjectiveSpaceSections Stacks.HProjective
open Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {X Y S : Scheme.{u}}

/-- It suffices that each *whole* fibre lie in one affine open. The
scheme fibre is affine there, since the inclusion of a fibre into
the source is affine over a separated target. -/
theorem finiteOfAffineNeighbourhoods [Y.IsSeparated] (f : X ⟶ Y) [IsProper f]
    (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ z, f x = f z → z ∈ U) :
    IsFinite f := by
  suffices LocallyQuasiFinite f from IsFinite.of_isProper_of_locallyQuasiFinite f
  apply locallyQuasiFinite_iff_isFinite_fiber.mpr
  intro y
  obtain ⟨U,hU,hr⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ Set.range (f.fiberι y) ⊆ U := by
    rw [f.range_fiberι]
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := hy
      obtain ⟨U,hU,hu⟩ := h x
      exact ⟨U,hU,fun z hz => hu z (Eq.symm hz)⟩
    · exact ⟨⊥,isAffineOpen_bot _,fun z hz => (hy ⟨z,hz⟩).elim⟩
  have : IsAffineHom (Y.fromSpecResidueField y) :=
    IsAffineHom.of_comp (Y.fromSpecResidueField y) (terminal.from Y)
  have hι : IsAffineHom (f.fiberι y) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).flip inferInstance
  let a := IsOpenImmersion.lift U.ι (f.fiberι y) (by rwa [Scheme.Opens.range_ι])
  have ha : a ≫ U.ι = f.fiberι y := IsOpenImmersion.lift_fac _ _ _
  have : IsAffineHom (a ≫ U.ι) := ha.symm ▸ hι
  have : IsAffineHom a := IsAffineHom.of_comp a U.ι
  have : IsAffine U.toScheme := hU
  have : IsAffine (f.fiber y) := isAffine_of_isAffineHom a
  have hproper : IsProper (f.fiberToSpecResidueField y) := by
    exact inferInstanceAs (IsProper (pullback.snd f (Y.fromSpecResidueField y)))
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hproper, inferInstance⟩

theorem projectiveOfFiniteOver [IsAffine S] (q : Y ⟶ S) (hq : IsProjectiveMorphism q)
    (f : X ⟶ Y) [IsFinite f] : IsProjectiveMorphism (f ≫ q) := by
  obtain ⟨hq',_⟩ := isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mp hq
  obtain ⟨_, M, _, ha⟩ := isQuasiProjective_of_isHQuasiProjective q hq'
  have hM := isAmple_of_isRelativelyAmple_of_isAffine q M ha
  have hp := isHQuasiProjective_of_isAmple_base_of_isAffineHom
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform f M hM
  exact IsProjectiveMorphism.comp
    (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr ⟨hp, inferInstance⟩) hq

/-- A family of sections needs only to put the points having equal
nonvanishing patterns into one affine neighbourhood. -/
theorem projectiveOfCharts [IsAffine S] (π : X ⟶ S) [IsProper π]
    (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L]
    {n : ℕ} (s : Fin (n + 1) → L.sections) (hc : (⨆ i, nonvanishingChart L (s i)) = ⊤)
    (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ z : X,
      (∀ i, x ∈ nonvanishingChart L (s i) ↔ z ∈ nonvanishingChart L (s i)) → z ∈ U) :
    IsHProjective π := by
  let q := (projectiveSpaceOver n S ↘ S)
  let f := morphismOver L s hc π
  have hf : f ≫ q = π := morphismOver_fst L s hc π
  have hq : IsProjectiveMorphism q := ⟨n,𝟙 _,inferInstance, Category.id_comp q⟩
  have : IsProper q := isProper_of_isProjectiveMorphism q hq
  have : (projectiveSpaceOver n S).IsSeparated := by
    constructor
    rw [← terminal.comp_from q]
    infer_instance
  have : IsProper (f ≫ q) := by rw [hf]; infer_instance
  have : IsProper f := IsProper.of_comp f q
  have : IsFinite f := by
    apply finiteOfAffineNeighbourhoods
    intro x
    obtain ⟨U,hU,hu⟩ := h x
    refine ⟨U,hU,fun z he => hu z fun i => ?_⟩
    rw [← morphismOver_preimage_basicOpen L s hc π i]
    let V := projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ standardOpen.{u} n i
    change f x ∈ V ↔ f z ∈ V
    rw [he]
  rw [← hf]
  exact projectiveOfFiniteOver q hq f

end BCHM.BPF.Patch
end
