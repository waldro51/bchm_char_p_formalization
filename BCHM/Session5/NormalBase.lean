module

public import BCHM.Session5.Avoid
public import BCHM.Basic
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic

/-! Normalization of a base, with the universal lifting property for
surjective maps from normal varieties. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

structure NormalBase (U : Variety k) where
  V : Variety k
  a : Modification V U
  normal : IsNormal V.S
  finite : AlgebraicGeometry.IsFinite a.f
  lift : ∀ (X : Variety k) (π : X.S ⟶ U.S), IsNormal X.S →
    Function.Surjective π → ∃! f : X.S ⟶ V.S, f ≫ a.f = π

theorem normalBaseExists (U : Variety k) : Nonempty (NormalBase U) := by
  have := NR.varietyFiniteType U
  let hU := finite_irreducibleComponents_of_locallyOfFiniteType k U.toSpec
  let ν := U.S.normalization hU
  have hν : AlgebraicGeometry.IsFinite ν := isFinite_normalizationOverField k U.toSpec
  have hp := Resolution.finiteProjective (X := U) ν
  have : IsLocallyNoetherian (U.S.normalizationScheme hU) :=
    LocallyOfFiniteType.isLocallyNoetherian ν
  let V : Variety k := ⟨U.S.normalizationScheme hU, ν ≫ U.toSpec,
    Resolution.quasiProjective_comp (X := U) ν hp⟩
  obtain ⟨a,ha⟩ := Resolution.modification_of_birational (T := V) (X := U) ν ⟨hp,rfl⟩
    (U.S.isBirational_normalization hU)
  refine ⟨V,a,U.S.isNormal_normalizationScheme hU,ha.symm ▸ hν,?_⟩
  intro X π hx hs
  have : Surjective π := ⟨hs⟩
  have hg (η : genericPoints X.S) : π η.val ∈ genericPoints U.S := by
    have hη : η.val = genericPoint X.S := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using η.property
    rw [genericPoints_eq_singleton,hη,map_genericPoint_of_isDominant π]
    exact Set.mem_singleton _
  rw [ha]
  exact Scheme.existsUnique_lift_normalization hU π hg

namespace NormalBase
variable (B : NormalBase U)

theorem projects (hp : IsHProjective U.toSpec) : IsHProjective B.V.toSpec := by
  rw [← B.a.projective.2]
  exact IsProjectiveMorphism.comp B.a.projective.1 hp

theorem samePoint {x y : B.V.S} (h : x ⤳ y) (he : B.a.f y = B.a.f x) : y = x := by
  have := B.finite
  have : DiscreteTopology (B.a.f ⁻¹' {B.a.f x}) :=
    isDiscrete_iff_discreteTopology.mp (B.a.f.isDiscrete_preimage_singleton _)
  have h' : (⟨x,rfl⟩ : B.a.f ⁻¹' {B.a.f x}) ⤳ ⟨y,he⟩ :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val (show (⟨y,he⟩ : B.a.f ⁻¹' {B.a.f x}) = ⟨x,rfl⟩ from
    h'.mem_closed isClosed_singleton (Set.mem_singleton _))

theorem onto (hp : ProjectiveOver π) (hs : Function.Surjective π)
    {f : X.S ⟶ B.V.S} (he : f ≫ B.a.f = π) :
    Function.Surjective f := by
  have := B.a.projective.1.isSeparated
  have hf : IsProjectiveMorphism f := IsProjectiveMorphism.of_comp f B.a.f
    (by rw [he]; exact hp.1)
  have := isProper_of_isProjectiveMorphism f hf
  obtain ⟨x,hx⟩ := hs (B.a.f (genericPoint B.V.S))
  rw [← he] at hx
  have hn := B.samePoint (genericPoint_specializes (f x)) hx
  intro y
  obtain ⟨z,_,hz⟩ := (genericPoint_specializes y).mem_closed (f.isClosedMap _ isClosed_univ)
    ⟨x,Set.mem_univ _,hn⟩
  exact ⟨z,hz⟩

theorem vertical {f : X.S ⟶ B.V.S} (he : f ≫ B.a.f = π)
    {C : Curve X} (hv : C.Vertical π) : C.Vertical f := by
  have h (x : C.T.S) : f (C.f x) = f (C.f (genericPoint C.T.S)) := by
    apply B.samePoint ((genericPoint_specializes x).map (C.f ≫ f).continuous)
    rw [← he] at hv
    exact hv _ _
  exact fun x y => (h x).trans (h y).symm

end NormalBase
end BCHM.NV
end
