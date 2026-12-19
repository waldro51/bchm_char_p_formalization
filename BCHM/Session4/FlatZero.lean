module

public import BCHM.Session4.FibreDimensions
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Fiber
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private theorem closedOfZeroComponents (S : Scheme.{u}) [IsLocallyNoetherian S]
    (h : ∀ A ∈ irreducibleComponents S, topologicalKrullDim A = 0) (x : S) :
    IsClosed ({x} : Set S) := by
  let Z : Closeds S := ⟨irreducibleComponent x,isClosed_irreducibleComponent⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  let j := I.subschemeι
  have hr : Set.range j = Z := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z
  obtain ⟨z,hz⟩ : x ∈ Set.range j := by rw [hr]; exact mem_irreducibleComponent
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  have : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_topologicalKrullDim_le_zero
    ((dimReduced Z).trans (h _ (irreducibleComponent_mem_irreducibleComponents x))).le
  simpa only [Set.image_singleton,hz] using j.isClosedMap {z} (isClosed_discrete _)

/-- For zero-dimensional fibres the vertical curve condition is empty.
There is no separability or reducedness hypothesis on the fibres. -/
theorem noVerticalCurveOfZeroFibres (hπ : ProjectiveOver π)
    (hd : ∀ y : U.S, ∀ A ∈ irreducibleComponents (π.fiber y), topologicalKrullDim A = 0)
    (C : Curve X) (hv : C.Vertical π) : False := by
  let η := genericPoint C.T.S
  let y := π (C.f η)
  have hp : IsProjectiveMorphism (π.fiberToSpecResidueField y) :=
    IsProjectiveMorphism.baseChange hπ.1 (U.S.fromSpecResidueField y)
  have : IsProper (π.fiberToSpecResidueField y) := isProper_of_isProjectiveMorphism _ hp
  have : IsLocallyNoetherian (π.fiber y) :=
    LocallyOfFiniteType.isLocallyNoetherian (π.fiberToSpecResidueField y)
  let i : C.T.S → (π ⁻¹' {y} : Set X.S) := fun t => ⟨C.f t,hv t η⟩
  have hi : Continuous i := C.f.continuous.subtype_mk _
  let e := (π.fiberHomeo y).symm
  have he : Continuous (e ∘ i) := e.continuous.comp hi
  have heq (x : C.T.S) : C.f x = C.f η := by
    have hm : e (i x) ∈ closure ({e (i η)} : Set (π.fiber y)) :=
      specializes_iff_mem_closure.mp ((genericPoint_specializes x).map he)
    rw [(closedOfZeroComponents _ (hd y) _).closure_eq] at hm
    exact congrArg Subtype.val (e.injective (Set.mem_singleton_iff.mp hm))
  obtain ⟨x,z,hne⟩ := C.nonconstant
  exact hne ((heq x).trans (heq z).symm)

end BCHM.Session4
end
end
