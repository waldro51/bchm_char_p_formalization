module

public import BCHM.Types.NefReduction
import BCHM.Session5.Avoid
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField

/-! Uniform finiteness for dimensions of endpoints. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Cardinal
open scoped Classical
namespace BCHM.NR
universe u
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
attribute [local instance] Variety.scalars

theorem functionFieldFinite (X : Variety k) : Algebra.EssFiniteType k X.F := by
  have := varietyFiniteType X
  let η := genericPoint X.S
  let : Algebra k (X.S.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation η).hom.toAlgebra
  let r : X.F →+* X.S.residueField η := (X.S.residue η).hom
  let e := RingEquiv.ofBijective r ⟨r.injective, X.S.residue_surjective η⟩
  have he : algebraMap k X.F = e.symm.toRingHom.comp (algebraMap k (X.S.residueField η)) := by
    ext a
    exact (e.symm_apply_apply (algebraMap k X.F a)).symm
  rw [← RingHom.essFiniteType_algebraMap, he]
  apply RingHom.EssFiniteType.respectsIso.1
  exact RingHom.essFiniteType_algebraMap.mpr (residueField_essFiniteType k X.toSpec η)

private theorem generatedBound (K E : Type u) [Field K] [Field E] [Algebra K E] (s : Set E)
    (hs : IntermediateField.adjoin K s = ⊤) : Algebra.trdeg K E ≤ #s := by
  let R := Algebra.adjoin K s
  have : Algebra.IsAlgebraic R E := by
    constructor
    intro a
    obtain ⟨r, hr, t, ht, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp
      (show a ∈ IntermediateField.adjoin K s by rw [hs]; trivial)
    rw [eq, div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (A := E) (⟨r, hr⟩ : R)).mul
      (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap (A := E) (⟨t, ht⟩ : R)))
  exact Algebra.IsAlgebraic.trdeg_le_cardinalMk K s

variable {X : Variety k}

theorem dimensionBound (x : X.F →ₐ[k] Ω) :
    ∃ n : ℕ, ∀ y : X.F →ₐ[k] Ω, EndpointDimension x y ≤ n := by
  obtain ⟨s, hs⟩ := IntermediateField.fg_top_iff.mpr (functionFieldFinite X)
  refine ⟨s.card, fun y => ?_⟩
  let A := IntermediateField.adjoin x.fieldRange (Set.range y)
  let z (a : X.F) : A := ⟨y a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩
  let B := IntermediateField.adjoin x.fieldRange (z '' (s : Set X.F))
  have hz (a : X.F) : z a ∈ B := by
    have ha : a ∈ IntermediateField.adjoin k (s : Set X.F) := by rw [hs]; trivial
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha => exact IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩
    | algebraMap c =>
      let t : x.fieldRange := ⟨x (algebraMap k X.F c), AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩⟩
      have ez : z (algebraMap k X.F c) = algebraMap x.fieldRange A t :=
        Subtype.ext ((y.commutes c).trans (x.commutes c).symm)
      rw [ez]
      exact B.algebraMap_mem _
    | add a b _ _ ha hb =>
      rw [show z (a + b) = z a + z b from Subtype.ext (map_add y a b)]
      exact B.add_mem ha hb
    | inv a _ ha =>
      rw [show z a⁻¹ = (z a)⁻¹ from Subtype.ext (map_inv₀ y a)]
      exact B.inv_mem ha
    | mul a b _ _ ha hb =>
      rw [show z (a * b) = z a * z b from Subtype.ext (map_mul y a b)]
      exact B.mul_mem ha hb
  have hB : B = ⊤ := by
    have h : A ≤ B.map A.val := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨a, rfl⟩
      exact ⟨z a, hz a, rfl⟩
    refine top_unique (fun t _ => ?_)
    obtain ⟨b, hb, he⟩ := h t.property
    exact (show b = t from Subtype.ext he) ▸ hb
  refine (generatedBound x.fieldRange A _ hB).trans (mk_image_le.trans ?_)
  exact le_of_eq mk_coe_finset
end BCHM.NR
