module

public import BCHM.Session2.AdjunctionAffine
public import BCHM.Adjunction
import BCHM.Session2.ResolutionProduct
import BCHM.Session5.MovMulti

/-! Recover the projective normalization of the reduced prime from its
fixed-frame version. The generic field condition gives birationality of
the factor through the reduced closed immersion. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.PencilReturn
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}

theorem image (ν : Normalization P Y) : Set.range ν.ι = P.locus := by
  have := ν.finite
  rw [Prime.locus,← ν.generic]
  refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr
    (Set.mem_range_self _)) (ν.ι.isClosedMap.isClosed_range))
  rintro _ ⟨x,rfl⟩
  exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map ν.ι.continuous)

open Scheme.IdealSheafData in
theorem markPrime (ν : Normalization P Y) :
    ∃ (S : Variety k) (i : S.S ⟶ X.S) (n : Modification Y S),
      IsClosedImmersion i ∧ i ≫ X.toSpec = S.toSpec ∧ Set.range i = P.locus ∧
        AlgebraicGeometry.IsFinite n.f ∧ n.f ≫ i = ν.ι := by
  obtain ⟨S,i,hi,hc,he⟩ := NV.pointClosure P.val
  have hr : Set.range i = P.locus := he
  have hker : i.ker ≤ ν.ι.ker := by
    rw [← map_bot ν.ι,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ,
      image,← hr]
    exact i.range_subset_ker_support
  let g := IsClosedImmersion.lift i ν.ι hker
  have hg : g ≫ i = ν.ι := IsClosedImmersion.lift_fac i ν.ι hker
  have hgen : g (genericPoint Y.S) = genericPoint S.S := by
    apply i.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hg,ν.generic]
    exact ((specializes_iff_mem_closure.mpr
      (show i (genericPoint S.S) ∈ P.locus by rw [← hr]; exact Set.mem_range_self _)).antisymm
      (by
        rw [← ν.generic,← hg,Scheme.Hom.comp_apply]
        exact (genericPoint_specializes _).map i.continuous)).eq
  have hiso : IsIso (g.stalkMap (genericPoint Y.S)) := by
    have hs : Function.Surjective (ν.ι.stalkMap (genericPoint Y.S)) := by
      intro z
      obtain ⟨_,a,_,ha⟩ := ν.birational z
      exact ⟨a,ha⟩
    rw [← hg,Scheme.Hom.stalkMap_comp] at hs
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_,?_⟩
    · have h : IsField (S.S.presheaf.stalk (g (genericPoint Y.S))) := by
        rw [hgen]; exact Field.toIsField S.S.functionField
      let _ := h.toField
      exact RingHom.injective (g.stalkMap (genericPoint Y.S)).hom
    · intro z
      obtain ⟨a,ha⟩ := hs z
      exact ⟨i.stalkMap _ a,ha⟩
  have hcomp : AlgebraicGeometry.IsFinite (g ≫ i) := by rw [hg]; exact ν.finite
  have hf : AlgebraicGeometry.IsFinite g := AlgebraicGeometry.IsFinite.of_comp g i
  have hp : ProjectiveOver g := ⟨Resolution.finiteProjective g,
    by rw [← hi.2,← Category.assoc,hg,ν.overK]⟩
  obtain ⟨n,hn⟩ := Resolution.modification_of_birational g hp
    (Resolution.generic_birational g hgen hiso)
  exact ⟨S,i,n,hc,hi.2,hr,by rwa [hn],by rw [hn,hg]⟩

theorem normalizationEq (ν ν' : Normalization P Y) (h : ν.ι = ν'.ι) : ν = ν' := by
  cases ν
  cases ν'
  congr

theorem liftInTwo [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (ν : Normalization P Y) {K G : Divisor X} (h : Dlt K G) (he : G P = 1) :
    Adjunction.LiftInTwo ν := by
  obtain ⟨S,i,n,hi,hk,hr,hf,hν⟩ := markPrime ν
  let N : PrimeNormalization P := ⟨S,Y,i,hi,hk,hr,n,hf,ν.normal⟩
  have h' : Dlt K (P.divisor+(G-P.divisor)) := by simpa using h
  have hl := unitLiftInTwo hp hd K (G-P.divisor) h' (by simp [Prime.divisor,he]) N
  rw [normalizationEq N.comparison ν hν] at hl
  exact hl

end BCHM.Comparison.PencilReturn
end
end
