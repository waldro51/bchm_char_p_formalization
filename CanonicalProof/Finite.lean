module

public import BCHM.Definitions
public import Mathlib.RingTheory.Adjoin.FG
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero

/-! Over the spectrum of k the relative notion of finite generation
amounts to finite generation as a k-subalgebra of the polynomial ring. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory BCHM Stacks.HProjective
universe u
namespace CanonicalProof

variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

def base (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

theorem fg_over_field (K : Divisor X)
    (h : FinitelyGeneratedOver (U := base k) X.toSpec K) :
    (Algebra.adjoin k {q : Polynomial X.F | ∀ m, IsSection K ⊤ m (q.coeff m)}).FG := by
  let V : (base k).S.affineOpens :=
    ⟨⊤, isAffineOpen_top (Spec (.of k))⟩
  have hV : Nonempty (X.toSpec ⁻¹ᵁ V.val) := inferInstanceAs (Nonempty (⊤ : X.S.Opens))
  obtain ⟨G, hfin, hG, heq⟩ := @h V hV
  refine Subalgebra.fg_def.mpr ⟨G,hfin,le_antisymm (Algebra.adjoin_mono hG) ?_⟩
  apply Algebra.adjoin_le
  change SectionAlgebra (U := base k) X.toSpec K V.val ⊆ _
  rw [heq]
  apply (show Subring.closure _ ≤ (Algebra.adjoin k G).toSubring from
    Subring.closure_le.mpr (Set.union_subset ?_ Algebra.subset_adjoin))
  rintro _ ⟨s,rfl⟩
  let c : k := (Scheme.ΓSpecIso (CommRingCat.of k)).hom s
  have hc : (Scheme.ΓSpecIso (CommRingCat.of k)).inv c = s :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id s
  have H := (Algebra.adjoin k G).algebraMap_mem c
  change Polynomial.C (X.S.germToFunctionField ⊤
    (X.toSpec.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))) ∈ Algebra.adjoin k G at H
  rw [hc] at H
  exact H

end CanonicalProof
end
