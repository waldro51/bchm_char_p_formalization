module

public import BCHM.Definitions
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-!
# Geometry of the variety in the canonical ring challenge

Transfer the closed embedding from the polynomial Proj to the model of projective
space obtained by base change from the integers. The comparison is over the field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Stacks.HProjective Stacks.ProjectiveCohomology

universe u

namespace CanonicalProof

theorem setup {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of k)) (hs : SmoothOfRelativeDimension n π)
    (hp : ∃ N : ℕ,
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k
      letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
      ∃ i : X ⟶ Proj A, IsClosedImmersion i ∧
        i ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0))) = π) :
    IsHProjective π ∧ IsNormal X ∧ IsLocallyNoetherian X ∧ topologicalKrullDim X = n := by
  have := SmoothOfRelativeDimension.smooth n π
  refine ⟨?_, isNormal_of_isRegular X (isRegular_of_smooth_over_field π),
    LocallyOfFiniteType.isLocallyNoetherian π,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension π n⟩
  obtain ⟨N, i, hi, hiπ⟩ := hp
  refine ⟨N, i ≫ (projModelIso k N).hom, inferInstance, ?_⟩
  rw [Category.assoc, over_projectiveSpaceOver, projModelIso_hom_structureMorphism,
    ← toSpecZero_comp_Spec_map_ofHom_algebraMap]
  exact hiπ

end CanonicalProof

end
