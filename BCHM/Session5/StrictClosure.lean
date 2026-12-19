module

public import BCHM.Resolution
import BCHM.Session2.ResolutionTransport
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! A strict boundary remains strict on the original open in a compactification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.CompactPair
variable {S T Y : Scheme.{u}}

theorem strict_image (i : S ⟶ T) [IsOpenImmersion i] (Z : Closeds S) (x : S)
    (hs : StrictAt S Z x) : StrictAt T (.closure (i '' Z)) (i x) := by
  obtain ⟨hr,U,hu,n,t,I,hd,hgen,hI⟩ := hs
  obtain ⟨V,hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (i x))
  let B := Closeds.closure (i '' Z)
  have hpre : B.preimage i.continuous = Z := by
    apply Closeds.ext
    change i ⁻¹' closure (i '' (Z : Set S)) = _
    rw [← i.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,Z.isClosed.closure_eq]
  have hg := Resolution.open_germ B i x ⟨V,hV⟩ U hv hu
  rw [hpre,hI] at hg
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  refine ⟨IsRegularLocalRing.of_ringEquiv e.symm,⟨V,hV⟩,hv,n,e.symm ∘ t,I,?_,?_,?_⟩
  · exact (ringKrullDim_eq_of_ringEquiv e).trans hd
  · rw [Set.range_comp,← Ideal.map_span,hgen,IsLocalRing.map_ringEquiv_maximalIdeal]
  · have he := congrArg (Ideal.map e.symm.toRingHom) hg
    rw [Ideal.map_map,Ideal.map_span,Set.image_singleton,map_prod] at he
    have h : e.symm.toRingHom.comp (i.stalkMap x).hom = RingHom.id _ := by
      ext a
      exact e.symm_apply_apply a
    rw [h,Ideal.map_id] at he
    exact he

theorem lift_open (i : S ⟶ T) [IsOpenImmersion i] (p : Y ⟶ T)
    (hp : IsIso (p ∣_ i.opensRange)) :
    ∃ l : S ⟶ Y, IsOpenImmersion l ∧ l ≫ p = i := by
  let U := i.opensRange
  let l := i.isoOpensRange.hom ≫ inv (p ∣_ U) ≫ (p ⁻¹ᵁ U).ι
  refine ⟨l,by unfold l; infer_instance,?_⟩
  unfold l
  rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
  exact i.isoOpensRange_hom_ι

end BCHM.NV.CompactPair
end
