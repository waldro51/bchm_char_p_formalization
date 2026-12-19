module

public import BCHM.Session4.FibreDimensions
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

namespace BCHM.BPF
variable {k : Type u} [Field k] {U : Variety k}

/-- A zero-dimensional variety over an algebraically closed field is a rational point. -/
theorem pointStructureIso [IsAlgClosed k] (h : PointBase U) : IsIso U.toSpec := by
  have : Subsingleton U.S := Session4.pointSubsingleton h
  have : LocallyOfFiniteType U.toSpec := Session4.finiteTypeStructure U
  let x : U.S := genericPoint U.S
  have hx : IsClosed ({x} : Set U.S) := by
    rw [show ({x} : Set U.S) = Set.univ from Set.eq_univ_of_forall
      fun y => Set.mem_singleton_iff.mpr (Subsingleton.elim y x)]
    exact isClosed_univ
  let i := U.S.fromSpecResidueField x
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : Surjective i := ⟨Function.surjective_to_subsingleton i⟩
  have : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  have : IsIso (i ≫ U.toSpec) := by
    rw [show i ≫ U.toSpec = _ from (SpecMap_residueFieldIsoBase_inv U.toSpec x hx).symm]
    infer_instance
  exact IsIso.of_isIso_comp_left i U.toSpec

end BCHM.BPF
end
