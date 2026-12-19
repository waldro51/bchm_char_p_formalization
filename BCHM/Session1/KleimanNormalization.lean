module

public import BCHM.Divisors
public import BCHM.Session2.ResolutionGraph
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension
public import StacksFrontier.Topology.Dimension.NowhereDense
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Normalizations of integral components and the dimension drop
needed to apply the numerical criterion to a proper closed subset. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1
variable {k Ω : Type u} [Field k] [Field Ω] {X : Variety k}

theorem residue_iso_of_surjective {A B : Scheme.{u}} (f : A ⟶ B) (x : A)
    (h : Function.Surjective (f.stalkMap x)) : IsIso (f.residueFieldMap x) := by
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨(f.residueFieldMap x).hom.injective,?_⟩
  intro t
  obtain ⟨u,rfl⟩ := A.residue_surjective x t
  obtain ⟨v,rfl⟩ := h u
  exact ⟨B.residue (f x) v, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.residue_residueFieldMap f x)) v⟩

theorem normalize_projective {Z : Scheme.{u}} (q : Z ⟶ Spec (.of Ω))
    (hp : IsHProjective q) [IrreducibleSpace Z] :
    ∃ (T : Variety Ω) (j : T.S ⟶ Z), IsNormal T.S ∧ IsHProjective T.toSpec ∧
      AlgebraicGeometry.IsFinite j ∧ Function.Surjective j ∧
      IsIso (j.residueFieldMap (genericPoint T.S)) ∧ j ≫ q = T.toSpec := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds Z)
  let a := I.subschemeι
  have he : Set.range a = Set.univ := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (he.symm ▸ IrreducibleSpace.isIrreducible_univ _)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have ha : IsProjectiveMorphism (a ≫ q) := IsHProjective.comp_isClosedImmersion a hp
  have : IsProper (a ≫ q) := isProper_of_isProjectiveMorphism _ ha
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (a ≫ q)
  let R : Variety Ω := ⟨I.subscheme,a ≫ q,ha.isHQuasiProjective⟩
  obtain ⟨T,m,hn,hf⟩ := Resolution.normalization R
  have ht : IsHProjective T.toSpec := by
    rw [← m.projective.2]
    exact IsProjectiveMorphism.comp m.projective.1 ha
  refine ⟨T,m.f ≫ a,hn,ht,inferInstance,
    (Set.range_eq_univ.mp he).comp (Resolution.surjective m), ?_, ?_⟩
  · apply residue_iso_of_surjective
    rw [Scheme.Hom.stalkMap_comp]
    have hi := m.birational.isIso_stalkMap (genericPoint T.S)
      (by rw [genericPoints_eq_singleton]; exact rfl)
    exact (ConcreteCategory.bijective_of_isIso (m.f.stalkMap (genericPoint T.S))).surjective.comp
      (a.stalkMap_surjective _)
  · rw [Category.assoc]; exact m.projective.2

theorem local_finite_type_base (X : Variety k) : LocallyOfFiniteType X.toSpec := by
  obtain ⟨n,i,_,_,he⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [← he]; infer_instance

theorem dimension_nat (X : Variety k) : topologicalKrullDim X.S =
    (((topologicalKrullDim X.S).unbotD 0).toNat : WithBot ℕ∞) := by
  have := local_finite_type_base X
  have := X.compact
  exact eq_natCast_unbotD_toNat (fun h =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty X.S).mp h).false (genericPoint X.S))
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType k X.toSpec)


namespace Kleiman

theorem dim_drop [NoetherianSpace X.S] {Y : Scheme.{u}} (i : Y ⟶ X.S)
    [IsClosedImmersion i] (hi : Set.range i.base ≠ Set.univ) :
    topologicalKrullDim Y < topologicalKrullDim X.S := by
  have h := i.isClosedEmbedding.isClosed_range
  have hd : IsNowhereDense (Set.range i.base) := by
    rw [h.isNowhereDense_iff_forall_irreducibleComponents_not_subset]
    intro Z hZ hz
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ
    subst Z
    exact hi (Set.eq_univ_of_univ_subset hz)
  have := local_finite_type_base X
  have := X.compact
  exact i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans_lt
    (hd.topologicalKrullDim_lt h inferInstance
      (topologicalKrullDim_ne_top_of_locallyOfFiniteType k X.toSpec))

theorem projective_components {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) (hp : IsHProjective p) :
    ∃ (ι : Type u) (_ : Finite ι) (Z : ι → Scheme.{u}) (i : ∀ j, Z j ⟶ Y),
      (∀ j, IsClosedImmersion (i j)) ∧ (⋃ j, Set.range (i j).base) = Set.univ ∧
      ∀ j, ∃ (V : Variety k) (ν : V.S ⟶ Z j),
        IsNormal V.S ∧ IsHProjective V.toSpec ∧ AlgebraicGeometry.IsFinite ν ∧
        Surjective ν ∧ ν ≫ i j ≫ p = V.toSpec := by
  have := isProper_of_isProjectiveMorphism _ hp
  let ι := ↥(irreducibleComponents Y)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace Y := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  have hι : Finite ι := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let I (j : ι) := Scheme.IdealSheafData.vanishingIdeal (⟨j.val,isClosed_of_mem_irreducibleComponents _
    j.property⟩ : Closeds Y)
  let Z (j : ι) := (I j).subscheme
  let i (j : ι) := (I j).subschemeι
  have he (j : ι) : Set.range (i j).base = j.val :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  refine ⟨ι,hι,Z,i,fun j => inferInstance,?_,fun j => ?_⟩
  · simp only [he]
    apply Set.eq_univ_of_univ_subset
    intro x _
    exact Set.mem_iUnion.mpr ⟨⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩
  · have : IrreducibleSpace (Z j) :=
      Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
        ((he j).symm ▸ j.property.1)
    obtain ⟨T,ν,hn,ht,hf,hν,_,hk⟩ :=
      normalize_projective (i j ≫ p) (IsHProjective.comp_isClosedImmersion (i j) hp)
    exact ⟨T,ν,hn,ht,hf,⟨hν⟩,hk⟩

end Kleiman
end BCHM.Session1
end
