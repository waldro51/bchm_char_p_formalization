module

public import BCHM.Session2.ResolutionProduct
public import BCHM.Types.Comparison
import BCHM.Session2.AdjunctionSmooth
import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Factoring generically birational maps through the reduced closure
of a point. The same construction works on an old floor and on a cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Cuts
open Resolution
variable {k : Type u} [Field k] {X Y T W : Variety k}

theorem closureModel (x : X.S) :
    ∃ (Y : Variety k) (i : Y.S ⟶ X.S), IsClosedImmersion i ∧
      i ≫ X.toSpec = Y.toSpec ∧ Set.range i = closure {x} := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X.S))
  let i := I.subschemeι
  have e : Set.range i = closure {x} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (e.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  exact ⟨⟨I.subscheme,i ≫ X.toSpec,quasiProjective_comp i (finiteProjective (X := X) i)⟩,
    i,inferInstance,rfl,e⟩

open Scheme.IdealSheafData in
theorem toClosure {x : X.S} {i : Y.S ⟶ X.S} (hi : IsClosedImmersion i)
    (hk : i ≫ X.toSpec = Y.toSpec) (him : Set.range i = closure {x})
    (f : T.S ⟶ X.S) (hp : ProjectiveOver f)
    (he : f (genericPoint T.S) = x) (hs : Function.Surjective (f.stalkMap (genericPoint T.S))) :
    ∃ a : Modification T Y, a.f ≫ i = f := by
  have := isProper_of_isProjectiveMorphism f hp.1
  have hrf : Set.range f = Set.range i := by
    rw [him]
    refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr ⟨_,he⟩)
      f.isClosedMap.isClosed_range)
    rintro _ ⟨z,rfl⟩
    rw [← he]
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes z).map f.continuous)
  have hker : i.ker ≤ f.ker := by
    rw [← map_bot f,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ,hrf]
    exact i.range_subset_ker_support
  let g := IsClosedImmersion.lift i f hker
  have hg : g ≫ i = f := IsClosedImmersion.lift_fac i f hker
  have honto : Function.Surjective g := by
    intro y
    obtain ⟨z,hz⟩ := hrf.ge (Set.mem_range_self y)
    exact ⟨z,i.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply,hg,hz])⟩
  have hη : g (genericPoint T.S) = genericPoint Y.S := by
    refine IsGenericPoint.eq ?_ (genericPoint_spec Y.S)
    simpa only [Set.image_univ,honto.denseRange.closure_range] using
      (genericPoint_spec T.S).image g.continuous
  have hiso : IsIso (g.stalkMap (genericPoint T.S)) := by
    rw [← hg,Scheme.Hom.stalkMap_comp] at hs
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_,?_⟩
    · have h : IsField (Y.S.presheaf.stalk (g (genericPoint T.S))) := by
        rw [hη]; exact Field.toIsField Y.S.functionField
      let _ := h.toField
      exact RingHom.injective (g.stalkMap (genericPoint T.S)).hom
    · intro z
      obtain ⟨u,hu⟩ := hs z
      exact ⟨i.stalkMap _ u,hu⟩
  have hproj : ProjectiveOver g := ⟨IsProjectiveMorphism.of_comp g i (by rw [hg];exact hp.1),
      by rw [← hk,← Category.assoc,hg,hp.2]⟩
  obtain ⟨a,ha⟩ := modification_of_birational g hproj (generic_birational g hη hiso)
  exact ⟨a,by rw [ha,hg]⟩

theorem onto {L : Prime X} (ν : Normalization L T) :
    Function.Surjective (ν.ι.stalkMap (genericPoint T.S)) := by
  intro z
  obtain ⟨_,u,_,hu⟩ := ν.birational z
  exact ⟨u,hu⟩

theorem ontoSnc {L : Prime X} (ν : Normalization L T) (t : T.S)
    {B : Divisor X} (h : B L ≠ 0) (hs : SNCAt B (ν.ι t)) :
    Function.Surjective (ν.ι.stalkMap t) := by
  obtain ⟨Y,i,hi,hk,him⟩ := closureModel L.val
  have := ν.finite
  obtain ⟨a,ha⟩ := toClosure hi hk him ν.ι ⟨finiteProjective (X := X) _,ν.overK⟩ ν.generic (onto ν)
  have : AlgebraicGeometry.IsFinite (a.f ≫ i) := ha.symm ▸ ν.finite
  have hf := AlgebraicGeometry.IsFinite.of_comp a.f i
  rw [← ha] at hs ⊢
  exact Adjunction.surjectiveOnCrossing a hf i hi him t h hs

end BCHM.Comparison.Cuts
end
