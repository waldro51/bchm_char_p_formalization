module
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.FunctionField

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Residues
variable {X U : Scheme.{u}} [IsIntegral X] {L : Type u} [Field L]

set_option backward.isDefEq.respectTransparency false in
/-- A valuation containing the scalars from an affine base open has a
centre on the inverse image. This also works for valuations of an
extension field of the function field and for a nondominant morphism. -/
theorem centre (π : X ⟶ U) [UniversallyClosed π]
    (W : U.affineOpens) [Nonempty (π ⁻¹ᵁ W.1)] (i : X.functionField →+* L)
    (O : ValuationSubring L)
    (hO : ∀ c : Γ(U, W.1), i (X.germToFunctionField _ (π.app W.1 c)) ∈ O) :
    ∃ x : X, π x ∈ W.1 ∧ ∀ t : X.presheaf.stalk x,
      i (algebraMap (X.presheaf.stalk x) X.functionField t) ∈ O := by
  let j : Γ(U, W.1) →+* O := RingHom.codRestrict
    (i.comp (π.app W.1 ≫ X.germToFunctionField _).hom) O hO
  let a : X.functionField ⟶ CommRingCat.of L := CommRingCat.ofHom i
  let b : Γ(U, W.1) ⟶ CommRingCat.of O := CommRingCat.ofHom j
  let c : CommRingCat.of O ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap O L)
  let u := Spec.map a ≫ X.fromSpecStalk (genericPoint X)
  let v := Spec.map b ≫ W.2.fromSpec
  have hη : π (genericPoint X) ∈ W.1 := by
    obtain ⟨x, hx⟩ := Classical.arbitrary (π ⁻¹ᵁ W.1)
    exact ((genericPoint_spec X).specializes trivial).mem_open (π ⁻¹ᵁ W.1).isOpen hx
  have sq : CommSq u (Spec.map c) π v := by
    constructor
    dsimp only [u,v]
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← W.2.fromSpecStalk_eq_fromSpecStalk hη, IsAffineOpen.fromSpecStalk,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← Category.assoc, Scheme.Hom.germ_stalkMap]
    rfl
  have hπ : ValuativeCriterion.Existence π := by
    have h : UniversallyClosed π := inferInstance
    rw [show UniversallyClosed π = _ from congrArg
      (fun P : MorphismProperty Scheme => P π) UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨α, hα, hβ⟩ : sq.LiftStruct := (hπ ⟨O, L, u, v, sq⟩).exists_lift.some
  let x := α (IsLocalRing.closedPoint O)
  refine ⟨x, ?_, ?_⟩
  · change (α ≫ π) (IsLocalRing.closedPoint O) ∈ W.1
    rw [hβ]
    exact (show Set.range W.2.fromSpec ⊆ (W.1 : Set U) from W.2.range_fromSpec.le) ⟨_,rfl⟩
  · let h : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
    have e : Scheme.stalkClosedPointTo α ≫ c = X.presheaf.stalkSpecializes h ≫ a := by
      apply Spec.map_injective
      rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Spec.map_comp,
        Category.assoc, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
      exact (congrArg (Spec.map c ≫ ·) (Scheme.Spec_stalkClosedPointTo_fromSpecStalk α)).trans hα
    intro t
    change (X.presheaf.stalkSpecializes h ≫ a) t ∈ O
    rw [← e]
    exact (Scheme.stalkClosedPointTo α t).property

end BCHM.Residues
end
end
