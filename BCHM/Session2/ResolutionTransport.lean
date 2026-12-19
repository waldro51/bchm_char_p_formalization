module

public import BCHM.Session2.ResolutionStalk
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap

/-! Restricting the local equations of a closed set to an open subscheme. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.IdealSheafData
universe u
namespace BCHM.Resolution
variable {S T : Scheme.{u}}

theorem vanishing_comap (B : Closeds S) (q : T ⟶ S) [IsOpenImmersion q] :
    (vanishingIdeal B).comap q = vanishingIdeal (B.preimage q.continuous) := by
  have h : ((vanishingIdeal B).comap q).support = B.preimage q.continuous := by
    rw [support_comap]
    rfl
  have hr : (vanishingIdeal B).radical = vanishingIdeal B :=
    (@vanishingIdeal_support S (vanishingIdeal B)).symm
  rw [← h, vanishingIdeal_support]
  ext U : 2
  rw [radical_ideal, ideal_comap_of_isOpenImmersion, ← Ideal.comap_radical,
    ← radical_ideal, hr]

private theorem ideal_germ_shrink (I : S.IdealSheafData) (x : S) (U V : S.affineOpens)
    (h : V.val ≤ U.val) (hx : x ∈ V.val) :
    (I.ideal U).map (S.presheaf.germ _ x (h hx)).hom =
    (I.ideal V).map (S.presheaf.germ _ x hx).hom := by
  rw [← I.map_ideal (U := V) (V := U) h, Ideal.map_map, ← CommRingCat.hom_comp]
  exact congrArg (fun f => (I.ideal U).map (CommRingCat.Hom.hom f))
    (S.presheaf.germ_res (homOfLE h) x hx).symm

theorem ideal_germ (I : S.IdealSheafData) (x : S) (U V : S.affineOpens)
    (hu : x ∈ U.val) (hv : x ∈ V.val) :
    (I.ideal U).map (S.presheaf.germ _ x hu).hom =
    (I.ideal V).map (S.presheaf.germ _ x hv).hom := by
  obtain ⟨W, hW, hxW, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U.val ⊓ V.val from ⟨hu, hv⟩)
  exact (ideal_germ_shrink I x U ⟨W, hW⟩ (fun _ hz => (hsub hz).1) hxW).trans
    (ideal_germ_shrink I x V ⟨W, hW⟩ (fun _ hz => (hsub hz).2) hxW).symm

theorem open_germ (B : Closeds S) (q : T ⟶ S) [IsOpenImmersion q] (x : T)
    (U : S.affineOpens) (V : T.affineOpens) (hu : q x ∈ U.val) (hv : x ∈ V.val) :
    (((vanishingIdeal B).ideal U).map (S.presheaf.germ _ (q x) hu).hom).map (q.stalkMap x).hom =
    ((vanishingIdeal (B.preimage q.continuous)).ideal V).map (T.presheaf.germ _ x hv).hom := by
  let A : S.affineOpens := ⟨q ''ᵁ V.val, V.property.image_of_isOpenImmersion q⟩
  rw [ideal_germ _ _ U A hu (show q x ∈ A.val from ⟨x, hv, rfl⟩), ← vanishing_comap,
    ideal_comap_of_isOpenImmersion, ← Stacks.IdealSheaf.ideal_map_hom_eq_comap_inv,
    Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    q.germ_stalkMap, q.appIso_hom, Category.assoc, T.presheaf.germ_res]

theorem restrict_germ (B : Closeds S) (C : Closeds T) (q : T ⟶ S) (V : S.Opens)
    (hi : IsIso (q ∣_ V)) (hc : ∀ x, q x ∈ V → (x ∈ C ↔ q x ∈ B))
    (x : T) (hx : q x ∈ V) (U : S.affineOpens) (W : T.affineOpens)
    (hu : q x ∈ U.val) (hw : x ∈ W.val) :
    IsIso (q.stalkMap x) ∧
    (((vanishingIdeal B).ideal U).map (S.presheaf.germ _ (q x) hu).hom).map (q.stalkMap x).hom =
      ((vanishingIdeal C).ideal W).map (T.presheaf.germ _ x hw).hom := by
  let j := (q ⁻¹ᵁ V).ι
  let y : (q ⁻¹ᵁ V).toScheme := ⟨x, hx⟩
  have hq : IsOpenImmersion (j ≫ q) := by
    rw [show j ≫ q = (q ∣_ V) ≫ V.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hC : C.preimage j.continuous = B.preimage (j ≫ q).continuous := by
    ext z; exact hc (j z) z.property
  have hj : IsIso (j.stalkMap y) := inferInstance
  constructor
  · have hjq : IsIso ((j ≫ q).stalkMap y) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at hjq
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (q.stalkMap (j y)) (j.stalkMap y) hj hjq
  obtain ⟨A, hA, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : (q ⁻¹ᵁ V).toScheme.Opens) from trivial)
  have hg := open_germ B (j ≫ q) y U ⟨A, hA⟩ hu hy
  erw [← hC, ← open_germ C j y W ⟨A, hA⟩ hw hy, Scheme.Hom.stalkMap_comp,
    CommRingCat.hom_comp, ← Ideal.map_map] at hg
  have hbij : Function.Bijective (j.stalkMap y).hom := (ConcreteCategory.isIso_iff_bijective _).mp hj
  exact (Ideal.relIsoOfBijective _ hbij).symm.injective hg

end BCHM.Resolution
end
end

