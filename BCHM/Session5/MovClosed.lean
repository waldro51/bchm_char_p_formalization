module

public import BCHM.Numerical
public import BCHM.Session5.MovMulti
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension

/-! Replacing the target with the reduced image preserves the moving problem. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Z U V : Variety k}
variable {π : X.S ⟶ U.S}

open Scheme.IdealSheafData in
theorem closedFactor (j : V.S ⟶ U.S) [IsClosedImmersion j] (hs : Set.range π ⊆ Set.range j) :
    ∃ q : X.S ⟶ V.S, q ≫ j = π := by
  have he : j.ker ≤ π.ker := by
    rw [← map_bot π,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact hs.trans j.range_subset_ker_support
  exact ⟨_,IsClosedImmersion.lift_fac j π he⟩

theorem closedImage (hπ : ProjectiveOver π) : ∃ (V : Variety k) (j : V.S ⟶ U.S)
    (q : X.S ⟶ V.S), ProjectiveOver j ∧ IsClosedImmersion j ∧ q ≫ j = π ∧
      Function.Surjective q := by
  have := isProper_of_isProjectiveMorphism π hπ.1
  obtain ⟨V,j,hj,hj',he⟩ := pointClosure (π (genericPoint X.S))
  have hs : Set.range j = Set.range π := by
    rw [he]
    have hc := π.isClosedMap _ isClosed_univ
    rw [Set.image_univ] at hc
    refine Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr
      (Set.mem_range_self _)) hc) ?_
    rintro _ ⟨x,rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map π.continuous)
  obtain ⟨q,hq⟩ := closedFactor j hs.ge
  refine ⟨V,j,q,hj,hj',hq,fun u => ?_⟩
  obtain ⟨x,hx⟩ := hs.le (Set.mem_range_self u)
  rw [← hq,Scheme.Hom.comp_apply] at hx
  exact ⟨x,j.isClosedEmbedding.injective hx⟩

section
variable {j : V.S ⟶ U.S} {q : X.S ⟶ V.S}
variable {D : Divisor X}

theorem projectiveOnImage [IsClosedImmersion j] (hj : ProjectiveOver j)
    (hq : q ≫ j = π) (hπ : ProjectiveOver π) : ProjectiveOver q :=
  ⟨IsProjectiveMorphism.of_comp q j (by rw [hq]; exact hπ.1),
    by rw [← hj.2,← Category.assoc,hq,hπ.2]⟩

end
end BCHM.NV
end
