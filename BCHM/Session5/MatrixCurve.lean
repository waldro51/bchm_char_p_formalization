module

public import BCHM.Session5.IncidenceOpen
public import BCHM.Session5.Universal
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Joining rational points inside an open subset of a variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Matrices
open NV
variable {k : Type u} [Field k] {B T : Variety k}

def Joins (k : Type u) [Field k] : Prop :=
  ∀ {X : Variety k} (x y : X.S), IsClosed ({x} : Set X.S) → IsClosed ({y} : Set X.S) →
    ∃ (T : Variety k) (f : T.S ⟶ X.S), Regular T ∧ topologicalKrullDim T.S = 1 ∧
      f ≫ X.toSpec = T.toSpec ∧ x ∈ Set.range f ∧ y ∈ Set.range f

def Through (f : T.S ⟶ B.S) (b : Spec (.of k) ⟶ B.S) : Prop :=
  ∃ d : Spec (.of k) ⟶ T.S, d ≫ T.toSpec = 𝟙 _ ∧ d ≫ f = b

theorem closedSection (b : Spec (.of k) ⟶ B.S) (hb : b ≫ B.toSpec = 𝟙 _) :
    IsClosed ({b (genericPoint _)} : Set B.S) := by
  have := isClosedImmersion_of_comp_eq_id B.toSpec b hb
  simpa using b.isClosedMap _ (isClosed_discrete ({genericPoint _} : Set (Spec (.of k))))

private theorem through [IsAlgClosed k] (f : T.S ⟶ B.S) (hf : f ≫ B.toSpec = T.toSpec)
    (b : Spec (.of k) ⟶ B.S) (hb : b ≫ B.toSpec = 𝟙 _)
    (h : b (genericPoint _) ∈ Set.range f) : Through f b := by
  have := varietyFiniteType T
  have := LocallyOfFiniteType.jacobsonSpace T.toSpec
  have he : (f ⁻¹' {b (genericPoint _)}).Nonempty := by
    obtain ⟨z,hz⟩ := h
    exact ⟨z,hz⟩
  obtain ⟨z,hz,hc⟩ := nonempty_inter_closedPoints he
    ((closedSection b hb).preimage f.continuous).isLocallyClosed
  obtain ⟨d,hd,hd'⟩ := pointSection T z hc
  have := isClosedImmersion_of_comp_eq_id B.toSpec b hb
  obtain ⟨j,hj⟩ := factorReduced b (d ≫ f) (by
    rintro _ ⟨u,rfl⟩
    exact ⟨genericPoint _,by rw [Scheme.Hom.comp_apply,hd'];exact (show f z = _ from hz).symm⟩)
  have hid : j = 𝟙 _ := by
    rw [← Category.comp_id j,← hb,← Category.assoc,hj,Category.assoc,hf,hd,hb]
  exact ⟨d,hd,by rw [← hj,hid,Category.id_comp]⟩

theorem joinInside [IsAlgClosed k] (hj : Joins k) (U : B.S.Opens)
    (a b : Spec (.of k) ⟶ B.S) (ha : a ≫ B.toSpec = 𝟙 _) (hb : b ≫ B.toSpec = 𝟙 _)
    (hu : a (genericPoint _) ∈ U) (hv : b (genericPoint _) ∈ U) :
    ∃ (T : Variety k) (f : T.S ⟶ B.S), Regular T ∧ topologicalKrullDim T.S = 1 ∧
      f ≫ B.toSpec = T.toSpec ∧ Set.range f ⊆ U ∧ Through f a ∧ Through f b := by
  let V := openPart B U ⟨_,hu⟩
  let x : V.S := (⟨_,hu⟩ : U)
  let y : V.S := (⟨_,hv⟩ : U)
  have hx : IsClosed ({x} : Set V.S) := by
    rw [← Set.preimage_image_eq ({x} : Set V.S) U.ι.isOpenEmbedding.injective,Set.image_singleton]
    exact (closedSection a ha).preimage U.ι.continuous
  have hy : IsClosed ({y} : Set V.S) := by
    rw [← Set.preimage_image_eq ({y} : Set V.S) U.ι.isOpenEmbedding.injective,Set.image_singleton]
    exact (closedSection b hb).preimage U.ι.continuous
  obtain ⟨T,g,hr,hd,hg,⟨s,hs⟩,⟨t,ht⟩⟩ := hj x y hx hy
  have h : (g ≫ U.ι) ≫ B.toSpec = T.toSpec := (Category.assoc _ _ _).trans hg
  refine ⟨T,_,hr,hd,h,?_,through _ h a ha ⟨s,congrArg U.ι hs⟩,through _ h b hb ⟨t,congrArg U.ι ht⟩⟩
  rintro _ ⟨z,rfl⟩
  exact (show U from g z).property

end BCHM.NR.Matrices
end
