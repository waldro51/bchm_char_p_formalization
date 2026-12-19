module

public import BCHM.Session5.AffineProjection
import BCHM.Session5.Avoid
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Restrict the pencil parameter to the curve. A closed point in the
nonvanishing locus of a local denominator gives the second evaluation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open NV
variable {k : Type u} [Field k] {W T C : Variety k} {U : W.S.Opens} {c : C.S ⟶ W.S}
attribute [local instance] Variety.scalars

def pullChart (a : Modification T W) (U : W.S.Opens) [Nonempty U] :
    letI := (Row.scalar W U).toAlgebra
    Γ(W.S,U) →ₐ[k] T.F := by
  letI := (Row.scalar W U).toAlgebra
  let e : W.F →ₐ[k] T.F :=
    { toRingHom := a.pull.toRingHom, commutes' := fieldCompatibility a.projective.2 a.generic }
  exact e.comp (intoField W U)

theorem pullFractions (a : Modification T W) [Nonempty U] (hU : IsAffineOpen U)
    (z : T.F) : ∃ b d, pullChart a U b / pullChart a U d = z := by
  have := functionField_isFractionRing_of_isAffineOpen W.S _ hU
  obtain ⟨z,rfl⟩ := a.pull.surjective z
  obtain ⟨b,d,_,rfl⟩ := IsFractionRing.div_surjective Γ(W.S,U) z
  exact ⟨b,d,(map_div₀ a.pull _ _).symm⟩

theorem pencilChart [IsAlgClosed k] (a : Modification T W) (hk : c ≫ W.toSpec = C.toSpec)
    (hU : IsAffineOpen U) [Nonempty U] [Nonempty (c ⁻¹ᵁ U)]
    (hx : c (genericPoint C.S) ∈ U) {y : W.F} {r : C.F} (hy : RestrictsFunction c y r) :
    letI := (Row.scalar W U).toAlgebra
    let α := pullChart a U
    let β := onModel hk U
    ∃ (φ : Γ(W.S,U) →ₐ[k] k) (b d : Γ(W.S,U)),
      α b = a.pull y * α d ∧ φ d ≠ 0 ∧ (∀ t, β t = 0 → φ t = 0) ∧
      ∀ p : Polynomial Γ(W.S,U), Polynomial.eval₂ α.toRingHom (a.pull y) p = 0 →
        Polynomial.eval₂ β.toRingHom r p = 0 := by
  letI := (Row.scalar W U).toAlgebra
  let η := genericPoint C.S
  let x : U := ⟨c η,hx⟩
  let A := W.S.presheaf.stalk (c η)
  let γ := (W.S.presheaf.germ U (c η) hx).hom
  let δ : A →+* T.F := a.pull.toRingHom.comp (algebraMap A W.S.functionField)
  let ε : A →+* C.F := (c.stalkMap η).hom
  let α := pullChart a U
  let β := onModel hk U
  have hδ : α.toRingHom = δ.comp γ := by
    ext t
    exact congrArg a.pull (W.S.algebraMap_germ_eq_germToFunctionField hx t).symm
  have hε : β.toRingHom = ε.comp γ := by
    ext t
    exact (c.germ_stalkMap_apply U η hx t).symm
  obtain ⟨v,rfl,rfl⟩ := hy
  let S := (hU.primeIdealOf x).asIdeal.primeCompl
  letI : Algebra Γ(W.S,U) A := γ.toAlgebra
  have : IsLocalization S A := hU.isLocalization_stalk x
  obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj S v
  change v * γ d.val = γ b at hd
  have hx' : c η ∈ W.S.basicOpen d.val :=
    (hU.mem_basicOpen_iff_notMem_primeIdealOf x d.val).mpr d.property
  have := varietyFiniteType W
  have := LocallyOfFiniteType.jacobsonSpace W.toSpec
  obtain ⟨z,⟨hz,hz'⟩,hzc⟩ := nonempty_inter_closedPoints
    (Z := closure ({c η} : Set W.S) ∩ (W.S.basicOpen d.val : Set W.S))
    ⟨c η,subset_closure (Set.mem_singleton _),hx'⟩
    (isClosed_closure.isLocallyClosed.inter (W.S.basicOpen d.val).isOpen.isLocallyClosed)
  obtain ⟨φ,hφ⟩ := rationalValue hU (W.S.basicOpen_le d.val hz') hzc
  refine ⟨φ,b,d.val,?_,(hφ _).mpr hz',?_,?_⟩
  · change α.toRingHom b = δ v * α.toRingHom d.val
    rw [hδ]
    exact (congrArg δ hd.symm).trans (map_mul δ _ _)
  · intro t ht
    by_contra h
    exact ((onModel_nonzero hk hx t).mpr ((specializes_iff_mem_closure.mpr hz).mem_open
      (W.S.basicOpen t).isOpen ((hφ _).mp h))) ht
  intro p hp
  change Polynomial.eval₂ α.toRingHom (δ v) p = 0 at hp
  change Polynomial.eval₂ β.toRingHom (ε v) p = 0
  rw [hδ,← Polynomial.hom_eval₂] at hp
  have hi : Function.Injective δ := a.pull.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  rw [hε,← Polynomial.hom_eval₂,hi (hp.trans (map_zero δ).symm),map_zero]

end BCHM.NR.Projection
end
