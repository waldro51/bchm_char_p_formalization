module

public import BCHM.Session2.WallView
import BCHM.Session5.MovMulti
import BCHM.Session4.FibreDimensions
import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The image of a projective comparison in an affine wall chart is finite
over the old base. This gives the codimension bound needed for local lifting. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
open Session4
variable {k : Type u} [Field k] {W Y Z : Variety k}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W}

open Scheme.IdealSheafData in
theorem closedImage [IsAffine W.S] (B : View R i Y)
    {π : Z.S ⟶ Y.S} (hp : ProjectiveOver π) (hf : ProjectiveOver (π ≫ B.π))
    (he : π (genericPoint Z.S) = B.E.val) :
    ∃ (U : Variety k) (j : U.S ⟶ Y.S), IsClosedImmersion j ∧ Set.range j = B.E.locus ∧
      ProjectiveOver (j ≫ B.π) ∧ AlgebraicGeometry.IsFinite (j ≫ B.π) := by
  have := B.affine
  have := isProper_of_isProjectiveMorphism π hp.1
  have hr : Set.range π = B.E.locus := by
    rw [Prime.locus,← he]
    refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr
      (Set.mem_range_self _)) (π.isClosedMap.isClosed_range))
    rintro _ ⟨x,rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map π.continuous)
  obtain ⟨U,j,hj,hc,he'⟩ := NV.pointClosure B.E.val
  have hu : Set.range j = B.E.locus := he'
  have hker : j.ker ≤ π.ker := by
    rw [← map_bot π,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ,
      hr,← hu]
    exact j.range_subset_ker_support
  let g := IsClosedImmersion.lift j π hker
  have hg : g ≫ j = π := IsClosedImmersion.lift_fac j π hker
  have : Surjective g := by
    constructor
    intro y
    obtain ⟨z,hz⟩ := (show j y ∈ Set.range π by rw [hr,← hu]; exact Set.mem_range_self _)
    exact ⟨z,j.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply,hg,hz])⟩
  let f := j ≫ B.π
  have : UniversallyClosed (g ≫ f) := by
    dsimp [f]
    rw [← Category.assoc,hg]
    exact (isProper_of_isProjectiveMorphism _ hf.1).toUniversallyClosed
  have := UniversallyClosed.of_comp_surjective g f
  have hk : f ≫ W.toSpec = U.toSpec := by dsimp [f]; rw [Category.assoc,B.overBase,hj.2]
  have : IsSeparated (f ≫ W.toSpec) := by rw [hk]; exact U.quasiProjective.isSeparated
  have := IsSeparated.of_comp f W.toSpec
  have : LocallyOfFiniteType (f ≫ W.toSpec) := by rw [hk]; exact finiteTypeStructure U
  have := locallyOfFiniteType_of_comp f W.toSpec
  have : IsProper f := {}
  have := isAffine_of_isAffineHom j
  have hfin : AlgebraicGeometry.IsFinite f :=
    AlgebraicGeometry.IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩
  exact ⟨U,j,hc,hu,⟨Resolution.finiteProjective (X := W) f,hk⟩,hfin⟩

theorem imageHeight [IsAffine W.S] (B : View R i Y)
    {π : Z.S ⟶ Y.S} (hp : ProjectiveOver π) (hf : ProjectiveOver (π ≫ B.π))
    (he : π (genericPoint Z.S) = B.E.val) (x : Y.S)
    (hx : Order.coheight x < 3) (hs : B.E.val ⤳ x) : Order.coheight (B.π x) ≤ 2 := by
  obtain ⟨U,j,hj,hr,hp',hf'⟩ := closedImage B hp hf he
  obtain ⟨z,rfl⟩ := (show x ∈ Set.range j by rw [hr];exact specializes_iff_mem_closure.mp hs)
  have h := dimClosure hp' 0
    (fun y => by simpa using topologicalKrullDim_zero_of_discreteTopology ((j ≫ B.π).fiber y)) z
  rw [Nat.cast_zero,zero_add,Scheme.Hom.comp_apply] at h
  have hi : topologicalKrullDim (closure ({j z} : Set Y.S)) ≤
      topologicalKrullDim (closure ({B.π (j z)} : Set W.S)) := by
    rw [← Set.image_singleton,j.isClosedEmbedding.closure_image_eq,
      ← (j.isClosedEmbedding.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq]
    exact h
  let y := B.π (j z)
  let c := topologicalKrullDim (closure ({y} : Set W.S))
  obtain ⟨n,hn⟩ := dimensionNatural W
  have ht : c ≠ ⊤ := ne_of_lt (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
    (hn.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _))))
  have hb : c ≠ ⊥ := fun he => ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
    ⟨y,subset_closure (Set.mem_singleton _)⟩
  let t := (c.unbotD 0).toNat
  have ht' : c = (t : WithBot ℕ∞) := eq_natCast_unbotD_toNat hb ht
  have hh : (t : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) ≤ t + 2 := by
    rw [← ht']
    unfold c
    rw [← dimensionAt W y,B.dimension,dimensionAt Y (j z)]
    refine add_le_add hi ?_
    have hle : Order.coheight (j z) ≤ 2 :=
      (ENat.lt_add_one_iff (by simp)).mp (by norm_num; exact hx)
    simpa only [WithBot.coe_ofNat] using (WithBot.coe_le_coe.mpr hle)
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top t)).mp
    (show (t : ℕ∞) + Order.coheight y ≤ t + 2 by
      apply WithBot.coe_le_coe.mp
      simpa only [WithBot.coe_add,WithBot.coe_natCast,WithBot.coe_ofNat] using hh)

end BCHM.Comparison.WallChart
end
