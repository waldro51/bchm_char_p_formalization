module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Extending isomorphisms of subfields of finite transcendence degree. -/
@[expose] public noncomputable section
open Cardinal IntermediateField
open scoped Classical
namespace BCHM.NR
universe u

section
variable {A B E L : Type u} [Field A] [Field B] [Field E] [Field L]
  [Algebra A E] [Algebra B L] [IsAlgClosed E] [IsAlgClosed L]

set_option maxHeartbeats 900000 in
theorem extendEquiv (e : A ≃+* B) (hd : Algebra.trdeg A E = Algebra.trdeg B L) :
    ∃ f : E ≃+* L, ∀ a, f (algebraMap A E a) = algebraMap B L (e a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis B L
  obtain ⟨i⟩ := Cardinal.eq.mp
    (hs.cardinalMk_eq_trdeg.trans (hd.trans ht.cardinalMk_eq_trdeg.symm))
  let y : s → L := fun a => (i a).val
  have hy : IsTranscendenceBasis B y := ht.comp_equiv i
  let x : s → E := Subtype.val
  let R := Algebra.adjoin A (Set.range x)
  let S := Algebra.adjoin B (Set.range y)
  let g : R ≃+* S := (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (MvPolynomial.mapEquiv s e)).trans hy.1.aevalEquiv.toRingEquiv
  have : IsAlgClosure R E := IsAlgClosed.isAlgClosure_of_transcendence_basis x hs
  have : IsAlgClosure S L := IsAlgClosed.isAlgClosure_of_transcendence_basis y hy
  refine ⟨IsAlgClosure.equivOfEquiv E L g, fun a => ?_⟩
  have hg : g (algebraMap A R a) = algebraMap B S (e a) := by
    change hy.1.aevalEquiv (MvPolynomial.map e.toRingHom
      (hs.1.aevalEquiv.symm (algebraMap A (Algebra.adjoin A (Set.range x)) a))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    exact hy.1.aevalEquiv.commutes (e a)
  rw [IsScalarTower.algebraMap_apply A R E, IsAlgClosure.equivOfEquiv_algebraMap,
    hg, ← IsScalarTower.algebraMap_apply]

end

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem extendEmbedding (A : IntermediateField K Ω) [FinTrdeg K A] (g : A →ₐ[K] Ω) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ a : A, σ a = g a := by
  let B := g.fieldRange
  let e : A ≃ₐ[K] B := g.equivFieldRange
  have he : Algebra.trdeg K A = Algebra.trdeg K B :=
    (trdeg_le_of_injective e.toAlgHom e.injective).antisymm
      (trdeg_le_of_injective e.symm.toAlgHom e.symm.injective)
  have hd : Algebra.trdeg A Ω = Algebra.trdeg B Ω := by
    apply (Cardinal.add_right_inj_of_lt_aleph0 (trdeg_lt_aleph0 K A)).mp
    rw [add_comm, trdeg_add_eq K A, add_comm, he, trdeg_add_eq K B]
  obtain ⟨f, hf⟩ := extendEquiv e.toRingEquiv hd
  have hc (c : K) : f (algebraMap K Ω c) = algebraMap K Ω c := by
    rw [IsScalarTower.algebraMap_apply K A Ω, hf]
    exact (congrArg (algebraMap B Ω) (e.commutes c)).trans
      (IsScalarTower.algebraMap_apply K B Ω c).symm
  exact ⟨AlgEquiv.ofCommutes f hc, hf⟩

theorem fixedPower (K : Type u) [Field K] [Algebra K Ω] (q : ℕ) [ExpChar K q]
    (z : Ω) (h : ∀ σ : Ω ≃ₐ[K] Ω, σ z = z) :
    ∃ n : ℕ, z ^ q ^ n ∈ (algebraMap K Ω).range := by
  let A := IntermediateField.adjoin K ({z} : Set Ω)
  have hs (g : A →ₐ[K] Ω) : g = A.val := by
    obtain ⟨σ, hσ⟩ := extendEmbedding A g
    apply IntermediateField.adjoin_algHom_ext
    rintro a (rfl : a = z)
    rw [← hσ]
    exact h _
  let j : AlgebraicClosure A →ₐ[A] Ω := IsAlgClosed.lift
  have : IsPurelyInseparable K A := by
    apply (isPurelyInseparable_iff_subsingleton_emb K A).mpr
    constructor
    intro f g
    have he := (hs ((j.restrictScalars K).comp f)).trans (hs ((j.restrictScalars K).comp g)).symm
    exact AlgHom.ext fun a => j.injective (DFunLike.congr_fun he a)
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K q
    (⟨z, IntermediateField.subset_adjoin _ _ (Set.mem_singleton z)⟩ : A)
  exact ⟨n, a, congrArg Subtype.val ha⟩

end BCHM.NR
