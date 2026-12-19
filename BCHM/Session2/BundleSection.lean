module

public import BCHM.Session2.BundleEvaluation
import BCHM.Session2.PencilExtend
import BCHM.Session2.PencilBase
import BCHM.Session2.CutPoint
import BCHM.Session2.Residues
import BCHM.Session5.MovActions
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The residue map is regular on the whole base. Its extensions
on affine charts agree at the generic point, so they give a section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.BundleModel.Axis
open Cuts PencilExtension
variable {k : Type u} [Field k] {S : Variety k} {N : Divisor S}
  {B : Prebundle N} {σ : Bool} (A : Axis B σ)

theorem sectionMap (hn : IsNormal S.S) :
    ∃ i : S.S ⟶ B.T.S, IsClosedImmersion i ∧ i ≫ B.π = 𝟙 S.S ∧
      Set.range (⇑i) = A.P.locus := by
  obtain ⟨v,hv,hbase,hreg⟩ := A.evaluate hn
  have hu (x : S.S) : ∃ V : S.S.affineOpens, x ∈ V.val := by
    obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    exact ⟨⟨V,hV⟩,hx⟩
  choose U hU using hu
  have hc : (⨆ x, (U x).val) = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,hU x⟩
  have he (x) : genericPoint S.S ∈ (U x).val :=
    (genericPoint_specializes x).mem_open (U x).val.isOpen (hU x)
  have hne (x) : Nonempty (U x).val := ⟨⟨x,hU x⟩⟩
  obtain ⟨i,hi⟩ : ∃ i, extendsPoint A.P.val v i :=
    NV.glueGeneric (fun x => (U x).val) hc he _
      (fun x => onChart hn (he x) (B.signed σ (U x) (hne x)).1 (A.mem _ (hne x)) v
        (hreg _ (hne x)))
  have hη := centre hi
  have hπ : i ≫ B.π = 𝟙 S.S := by
    refine PencilExpansion.equalFromStalk (x := genericPoint S.S)
      (by rw [Scheme.Hom.comp_apply,hη,A.center]) rfl fun w => ?_
    rw [atMap_comp B.π i _ hη A.center,RingHom.comp_apply]
    have hr := restrictUnique (restrict_at_generic i hη (A.coeff w))
      (PencilExtension.restrict hi (A.coeff w))
    change atMap i _ hη (A.coeff w) = _
    rw [hr,hbase]
    change w = (𝟙 S.S : S.S ⟶ S.S).stalkMap (genericPoint S.S) w
    rw [Scheme.Hom.stalkMap_id]
    rfl
  have := isProper_of_isProjectiveMorphism _ B.projective.1
  have : IsClosedImmersion (i ≫ B.π) := by rw [hπ];infer_instance
  have hi' := IsClosedImmersion.of_comp i B.π
  refine ⟨i,hi',hπ,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    have h := (genericPoint_specializes x).map i.continuous
    rw [hη] at h
    exact h.mem_closure
  · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨_,hη⟩) i.isClosedEmbedding.isClosed_range

end BCHM.Comparison.BundleModel.Axis
end
