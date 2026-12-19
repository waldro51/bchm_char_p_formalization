module

public import BCHM.Session4.FibreHeight
public import BCHM.Session4.Generic

public import BCHM.Session4.Stein

public import BCHM.Session2.ResolutionBlowup
public import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

public import BCHM.Intersection
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace Applications
open CategoryTheory.Limits

-- @proof stacks:07QS | 353 | standard
/-- A quasi-projective variety over a field has a dense open regular locus,
including over imperfect function fields in the resolution argument. -/
theorem regularLocus (X : Variety k) :
    ∃ V : X.S.Opens, genericPoint X.S ∈ V ∧
      ∀ x, x ∈ V ↔ IsRegularLocalRing (X.S.presheaf.stalk x) := by
  have : LocallyOfFiniteType X.toSpec := by
    obtain ⟨n, i, hi, _, he⟩ := X.quasiProjective
    rw [← he]
    infer_instance
  refine ⟨⟨AlgebraicGeometry.regularLocus X.S,
    (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)⟩,
    ?_, fun _ => Iff.rfl⟩
  change IsRegularLocalRing X.S.functionField
  infer_instance

-- @proof stacks:0806 | 368 | hard
/-- Blowing up an ideal nonzero at the generic point gives an integral
projective modification, isomorphic outside its support and satisfying
the universal property used in the resolution interface. -/
theorem blowupModification (I : X.S.IdealSheafData)
    (h : genericPoint X.S ∉ I.support) :
    ∃ (W : Variety k) (a : Modification W X), BlowupOf I a.f ∧
      ∀ x, x ∉ I.support → IsoAt a.f x := by
  have hn : I ≠ ⊥ := by
    intro he
    rw [he, Scheme.IdealSheafData.support_bot] at h
    exact h trivial
  have := isIntegral_blowUp I hn
  have hp := Resolution.projective_blowUp (X := X) I
  have := isProper_of_isProjectiveMorphism _ hp
  have := LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  let T : Variety k := ⟨blowUp I, blowUpToBase I ≫ X.toSpec,
    Resolution.quasiProjective_comp (X := X) _ hp⟩
  obtain ⟨a, ha⟩ := Resolution.modification_of_birational (T := T) (X := X) (blowUpToBase I)
    ⟨hp, rfl⟩ (isBirational_blowUpToBase I hn)
  refine ⟨T, a, ?_⟩
  rw [ha]
  obtain ⟨hc, ⟨t⟩⟩ := Stacks.Blowup.isTerminal_blowUp I
  refine ⟨⟨fun y => ?_, fun Z g hg => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨U, hU, hy, s, hs, he⟩ :=
      Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor
        (I.comap (blowUpToBase I)) hc y
    exact ⟨⟨U, hU⟩, hy, s, isRegular_iff_mem_nonZeroDivisors.mp hs, he⟩
  · have hE : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g) := by
      refine Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _
        (fun z => ?_)
      obtain ⟨A, hz, s, hs, he⟩ := hg z
      exact ⟨A.1, A.2, hz, s, isRegular_iff_mem_nonZeroDivisors.mpr hs, he⟩
    let Y : Stacks.Blowup.CartierOver I := ⟨Over.mk g, hE⟩
    let D : Stacks.Blowup.CartierOver I := ⟨Over.mk (blowUpToBase I), hc⟩
    refine ⟨(t.from Y).hom.left, Over.w (t.from Y).hom, fun u hu => ?_⟩
    exact congrArg (fun q : Y ⟶ D => q.hom.left)
      (t.hom_ext (ObjectProperty.homMk (Over.homMk u hu) : Y ⟶ D) (t.from Y))
  · let V : X.S.Opens := ⟨(I.support : Set X.S)ᶜ, I.support.isClosed.isOpen_compl⟩
    have hv : I.comap V.ι = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
      exact bot_unique fun y hy => (y.property hy).elim
    have hc' : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap V.ι) := by
      rw [hv]
      exact Stacks.Divisors.isEffectiveCartierDivisor_top
    refine ⟨V,hx,?_⟩
    obtain ⟨e, he, _⟩ := exists_iso_blowUp_comap_opens_exceptionalIdeal I V
    have : IsIso (e.hom ≫ blowUpToBase I ∣_ V) := he.symm ▸
      isIso_blowUpToBase_of_isEffectiveCartierDivisor _ hc'
    exact IsIso.of_isIso_comp_left e.hom _

-- @proof stacks:normalization | 519 | hard
/-- An integral quasi-projective scheme has a finite normal projective
birational model, unchanged over its regular locus. -/
theorem finiteNormalization (X : Variety k) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧
      AlgebraicGeometry.IsFinite a.f ∧
      ∀ x, IsRegularLocalRing (X.S.presheaf.stalk x) → IsoAt a.f x := by
  obtain ⟨Y, a, hy, ha⟩ := Resolution.normalization X
  refine ⟨Y, a, hy, ha, fun x hx => ?_⟩
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.S.presheaf.stalk x)
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  exact exists_isIso_restrict_of_finite_fiber_of_normal a.f a.birational x
    (a.f.finite_preimage_singleton x)

-- @proof stacks:stein | 211 | research
/-- A projective map from a normal variety factors through a normal
quasi-projective Stein base by a contraction followed by a finite map.
This also applies to a non-dominant structural map. -/
theorem projectiveStein (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S) (g : Y.S ⟶ U.S),
      Contraction f ∧ ProjectiveOver g ∧ AlgebraicGeometry.IsFinite g ∧ f ≫ g = π := by
  exact Session4.stein π hπ hx

-- @proof stacks:054Q | 8222 | hard
/-- The generic fibre of a contraction from a normal variety is geometrically
irreducible over the base function field, even when geometrically nonreduced. -/
theorem genericIrreducible (π : X.S ⟶ U.S) (hc : Contraction π) (hx : IsNormal X.S) :
    GeometricallyIrreducible (pullback.snd π (U.S.fromSpecStalk (genericPoint U.S))) := by
  exact Session4.genericFibre π hc hx

-- @proof stacks:0559 | 8226 | hard
/-- After shrinking the target of a contraction, the restricted map is flat
and all its fibres are geometrically irreducible. -/
theorem spreadIrreducible (π : X.S ⟶ U.S) (hc : Contraction π) (hx : IsNormal X.S) :
    ∃ V : U.S.Opens, genericPoint U.S ∈ V ∧ Flat (π ∣_ V) ∧
      GeometricallyIrreducible (π ∣_ V) := by
  have : IsProper π := by
    obtain ⟨n, i, hi, he⟩ := hc.1.1
    rw [← he]
    infer_instance
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : MorphismProperty.RespectsIso @Flat.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let η := genericPoint U.S
  have hgeneric : GeometricallyIrreducible (π.fiberToSpecResidueField η) := by
    have := genericIrreducible π hc hx
    let g := U.S.fromSpecStalk η
    let j := Spec.map (U.S.residue η)
    change GeometricallyIrreducible (pullback.snd π (j ≫ g))
    rw [← MorphismProperty.cancel_left_of_respectsIso @GeometricallyIrreducible
      (pullbackLeftPullbackSndIso π g j).hom, pullbackLeftPullbackSndIso_hom_snd]
    have : GeometricallyIrreducible (pullback.snd π g) := this
    infer_instance
  obtain ⟨V, hv, hirr⟩ := geometricallyIrreducibleAfterShrinking π inferInstance
    inferInstance inferInstance η (genericPoint_spec _) hgeneric
  obtain ⟨W, hw, hflat, _⟩ := exists_dense_open_flat_finitePresentation_structureSheaf π
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat
  refine ⟨V ⊓ W, ⟨(genericPoint_specializes hv.some.val).mem_open V.isOpen hv.some.property,
    (genericPoint_specializes hw.nonempty.choose).mem_open W.isOpen hw.nonempty.choose_spec⟩,
    ?_, ?_⟩
  · have ht : Flat ((π ∣_ W) ∣_ (W.ι ⁻¹ᵁ V)) := inferInstance
    rw [MorphismProperty.arrow_mk_iso_iff @Flat (morphismRestrictRestrict π W _)] at ht
    rw [W.ι.image_preimage_eq_opensRange_inf V, Scheme.Opens.opensRange_ι, inf_comm] at ht
    exact ht
  · have ht : GeometricallyIrreducible ((π ∣_ V) ∣_ (V.ι ⁻¹ᵁ W)) := inferInstance
    rw [MorphismProperty.arrow_mk_iso_iff @GeometricallyIrreducible
      (morphismRestrictRestrict π V _)] at ht
    rw [V.ι.image_preimage_eq_opensRange_inf W, Scheme.Opens.opensRange_ι] at ht
    exact ht

/-- Over closed points, all irreducible components have the indicated
dimension. The condition concerns the underlying reduced topological spaces. -/
def Equidimensional (f : X.S ⟶ Y.S) (n : ℕ) : Prop :=
  ∀ y : Y.S, IsClosed ({y} : Set Y.S) → ∀ Z ∈ irreducibleComponents (f ⁻¹' {y} : Set X.S),
    topologicalKrullDim Z = n

section
open Session4
variable {π : X.S ⟶ U.S}

/-- Once the flat strict transform has been constructed, the required
relative dimension also works for every component on its normalization. -/
theorem finishFlatTransform (hp : ProjectiveOver π) (hs : Function.Surjective π)
    {B T : Variety k} (b : Modification B U) (a : Modification T X)
    (g : T.S ⟶ B.S) (hg : Flat g) :
    ∃ (W : Variety k) (c : Modification W T) (n : ℕ),
      IsNormal W.S ∧ AlgebraicGeometry.IsFinite c.f ∧
      topologicalKrullDim X.S = topologicalKrullDim U.S + n ∧ Equidimensional (c.f ≫ g) n := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  have hle := Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
    π π.continuous hs (Or.inl π.isClosedMap.specializingMap)
  obtain ⟨d,hX⟩ := dimensionNatural X
  obtain ⟨r,hU⟩ := dimensionNatural U
  rw [hX,hU] at hle
  have hrd : r ≤ d := by exact_mod_cast hle
  have hdim : topologicalKrullDim X.S = topologicalKrullDim U.S + (↑(d-r) : WithBot ℕ∞) := by
    rw [hX,hU,← Nat.cast_add,Nat.add_sub_of_le hrd]
  obtain ⟨W,c,hw,hc,_⟩ := finiteNormalization T
  refine ⟨W,c,d-r,hw,hc,hdim,equidimensionalNormalization g c _ ?_⟩
  rwa [dimensionOfModification a,dimensionOfModification b]

end

end Applications

end BCHM
end
end

