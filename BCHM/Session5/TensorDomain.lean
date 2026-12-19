module

public import BCHM.Session5.Fresh
public import Mathlib.FieldTheory.LinearDisjoint

/-! Testing integrality of a tensor square by a pair of field embeddings. -/

@[expose] public noncomputable section
open Cardinal
open scoped Classical TensorProduct
universe u
namespace BCHM.NR
variable {k H L Ω : Type u} [Field k] [Field H] [Field L] [Field Ω]
  [Algebra k H] [Algebra k L] [Algebra k Ω]

theorem tensorDomainOfCopies (p : H →ₐ[k] L) (a b : L →ₐ[k] Ω)
    (hp : a.comp p = b.comp p)
    (hind : ∀ (n : ℕ) (t : Fin n → L),
      (∀ c : Fin n → H, ∑ i, p (c i) * t i = 0 → ∀ i, c i = 0) →
      ∀ c : Fin n → L, ∑ i, a (c i) * b (t i) = 0 → ∀ i, c i = 0) :
    IsDomain (L ⊗[p.fieldRange] L) := by
  let K := p.fieldRange
  let : Algebra K Ω := (a.comp K.val).toAlgebra
  let fa : L →ₐ[K] Ω := {a.toRingHom with commutes' := fun _ => rfl}
  let fb : L →ₐ[K] Ω := {b.toRingHom with
    commutes' := by
      intro x
      obtain ⟨z,hz⟩ := AlgHom.mem_fieldRange.mp x.property
      change b x.val = a x.val
      rw [← hz]
      exact DFunLike.congr_fun hp.symm z }
  apply IntermediateField.LinearDisjoint.isDomain' (fa := fa) (fb := fb)
  let B := Module.Free.chooseBasis K L
  apply IntermediateField.LinearDisjoint.of_basis_right (B.map fb.equivFieldRange.toLinearEquiv)
  apply linearIndependent_iff_linearIndepOn_finset.mpr
  intro s
  let e := (Fintype.equivFin ↥s).symm
  let t := fun i => B (e i).val
  have ht : LinearIndependent K t :=
    B.linearIndependent.comp _ (Subtype.val_injective.comp e.injective)
  refine (linearIndependent_equiv e).mp (Fintype.linearIndependent_iff.mpr ?_)
  intro c hc i
  have hi (v : Fin (Fintype.card ↥s) → H) (hv : ∑ j, p (v j) * t j = 0) :
      ∀ j, v j = 0 := by
    intro j
    have h := Fintype.linearIndependent_iff.mp ht (p.equivFieldRange ∘ v)
      (by simp only [Algebra.smul_def]; exact hv) j
    exact (map_eq_zero_iff _ p.equivFieldRange.injective).mp h
  let d := fa.equivFieldRange.symm ∘ c
  have he (j) : a (d j) = (c j).val :=
    congrArg Subtype.val (fa.equivFieldRange.apply_symm_apply _)
  have hz : ∑ j, a (d j) * b (t j) = 0 := by
    simp_rw [he]
    simp only [Algebra.smul_def] at hc
    exact hc
  exact (map_eq_zero_iff _ fa.equivFieldRange.symm.injective).mp (hind _ t hi d hz i)

theorem copiesOfTensorDomain [IsAlgClosed Ω] [FinTrdeg k L]
    (hΩ : ℵ₀ ≤ Algebra.trdeg k Ω) (p : H →ₐ[k] L)
    (h : IsDomain (L ⊗[p.fieldRange] L)) :
    ∃ a b : L →ₐ[k] Ω, a.comp p = b.comp p ∧
      ∀ (n : ℕ) (t : Fin n → L),
      (∀ c : Fin n → H, ∑ i, p (c i) * t i = 0 → ∀ i, c i = 0) →
      ∀ c : Fin n → L, ∑ i, a (c i) * b (t i) = 0 → ∀ i, c i = 0 := by
  let K := p.fieldRange
  obtain ⟨E,hE,hKE,fa,fb,hd⟩ :=
    IntermediateField.LinearDisjoint.exists_field_of_isDomain K L L
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a := fa.restrictScalars k
  let b := fb.restrictScalars k
  let B := IntermediateField.adjoin a.fieldRange (Set.range b)
  let D := B.restrictScalars k
  have := finiteFieldRange a
  have : FinTrdeg a.fieldRange B :=
    finiteAdjoin k a.fieldRange L E b.toRingHom (by
      ext t
      exact (IsScalarTower.algebraMap_apply k a.fieldRange E t).symm.trans (b.commutes t).symm)
  have : FinTrdeg k D := FinTrdeg.trans k a.fieldRange B
  obtain ⟨i⟩ := finiteEmbedding k D Ω hΩ
  let u : L →ₐ[k] D := a.codRestrict D.toSubalgebra
    (fun z => B.algebraMap_mem (a.equivFieldRange z))
  let v : L →ₐ[k] D := b.codRestrict D.toSubalgebra
    (fun z => IntermediateField.subset_adjoin _ _ ⟨z,rfl⟩)
  refine ⟨i.comp u,i.comp v,?_,?_⟩
  · ext z
    apply congrArg i
    apply Subtype.ext
    exact (fa.commutes (p.equivFieldRange z)).trans (fb.commutes (p.equivFieldRange z)).symm
  intro n t ht c hc j
  have hi : LinearIndependent K t := by
    apply Fintype.linearIndependent_iff.mpr
    intro d he m
    let e := p.equivFieldRange.symm ∘ d
    have he' (r) : p (e r) = (d r).val :=
      congrArg Subtype.val (p.equivFieldRange.apply_symm_apply _)
    have hz : ∑ r, p (e r) * t r = 0 := by
      simp_rw [he']
      simp only [Algebra.smul_def] at he
      exact he
    exact (map_eq_zero_iff _ p.equivFieldRange.symm.injective).mp (ht e hz m)
  have hb : LinearIndependent K (fb.equivFieldRange ∘ t) :=
    hi.map_injOn fb.equivFieldRange.toLinearEquiv.toLinearMap fb.equivFieldRange.injective.injOn
  have h0 : ∑ r, u (c r) * v (t r) = 0 := by
    apply i.injective
    rw [map_zero,map_sum]
    simp_rw [map_mul]
    exact hc
  have h1 : ∑ r, fa (c r) * fb (t r) = 0 := by
    have h' := congrArg D.val h0
    rw [map_zero,map_sum] at h'
    simp_rw [map_mul] at h'
    exact h'
  apply (map_eq_zero_iff _ fa.equivFieldRange.injective).mp
  exact Fintype.linearIndependent_iff.mp (hd.linearIndependent_right hb)
    (fa.equivFieldRange ∘ c) (by simp only [Algebra.smul_def]; exact h1) j

end BCHM.NR
end
