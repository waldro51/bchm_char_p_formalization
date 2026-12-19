module

public import BCHM.Session5.Rows
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleFibres

/-! Choosing a copy of a finitely generated field independent of new parameters. -/
@[expose] public noncomputable section
open Cardinal
open scoped Classical TensorProduct
namespace BCHM.NR
universe u
variable {A B C Ω : Type u} [Field A] [Field B] [Field C] [Field Ω]

theorem infiniteOver (A B Ω : Type u) [Field A] [Field B] [Field Ω]
    [Algebra A B] [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω] [FinTrdeg A B]
    (h : ℵ₀ ≤ Algebra.trdeg A Ω) : ℵ₀ ≤ Algebra.trdeg B Ω := by
  by_contra! he
  rw [← trdeg_add_eq A B] at h
  exact h.not_gt (Cardinal.add_lt_aleph0_iff.mpr ⟨trdeg_lt_aleph0 A B, he⟩)

theorem finiteAdjoin (A B C Ω : Type u) [Field A] [Field B] [Field C] [Field Ω]
    [Algebra A B] [Algebra A C] [Algebra B Ω] [FinTrdeg A C] (f : C →+* Ω)
    (hf : (algebraMap B Ω).comp (algebraMap A B) = f.comp (algebraMap A C)) :
    FinTrdeg B (IntermediateField.adjoin B (Set.range f)) := by
  obtain ⟨ι, g, hg, hi, he⟩ := adjoinBasis B Ω (Set.range f)
  choose v hv using hg
  have hi' : AlgebraicIndependent B (f ∘ v) := (show f ∘ v = g from funext hv).symm ▸ hi
  have hu := hi'.of_ringHom_of_comp_eq _ f (algebraMap A B).injective hf
  rw [finTrdeg_iff_trdeg, he]
  exact hu.cardinalMk_le_trdeg.trans_lt (trdeg_lt_aleph0 A C)

theorem finiteEmbedding (B C Ω : Type u) [Field B] [Field C] [Field Ω]
    [Algebra B C] [Algebra B Ω] [IsAlgClosed Ω] [FinTrdeg B C]
    (h : ℵ₀ ≤ Algebra.trdeg B Ω) : Nonempty (C →ₐ[B] Ω) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis B C
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis B Ω
  obtain ⟨j⟩ : Nonempty (s ↪ t) := (show #s ≤ #t by
    rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg]
    exact (trdeg_lt_aleph0 B C).le.trans h)
  let v : s → Ω := fun a => (j a).val
  have hi : AlgebraicIndependent B v := ht.1.comp _ j.injective
  let R := Algebra.adjoin B (Set.range (Subtype.val : s → C))
  let g : R →ₐ[B] Ω := (Algebra.adjoin B (Set.range v)).val.comp
    ((hs.1.aevalEquiv.symm.trans hi.aevalEquiv).toAlgHom)
  have hg : Function.Injective g :=
    Subtype.val_injective.comp (hs.1.aevalEquiv.symm.trans hi.aevalEquiv).injective
  let := g.toAlgebra
  have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).mpr hg
  have : IsScalarTower B R Ω := IsScalarTower.of_algebraMap_eq fun b => (g.commutes b).symm
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : C →ₐ[R] Ω).restrictScalars B⟩

/-- A linear map realizing the specialization of a list of elements. -/
private theorem linearSpecialization [Algebra A C] [Algebra A Ω]
    {n : ℕ} (v : Fin n → C) (w : Fin n → Ω)
    (h : ∀ c : Fin n → A, ∑ i, c i • v i = 0 → ∑ i, c i • w i = 0) :
    ∃ φ : C →ₗ[A] Ω, ∀ i, φ (v i) = w i := by
  let f := Fintype.linearCombination A v
  let g := Fintype.linearCombination A w
  obtain ⟨r, hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨φ, he⟩ := (g.comp r).exists_extend
  have hp (c) : φ (f c) = g c := by
    have hv : f (r (f.rangeRestrict c) - c) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val (DFunLike.congr_fun hr (f.rangeRestrict c))
    have hw : g (r (f.rangeRestrict c) - c) = 0 := h _ hv
    rw [map_sub, sub_eq_zero] at hw
    exact (DFunLike.congr_fun he (f.rangeRestrict c)).trans hw
  exact ⟨φ, fun i => by simpa [f,g] using hp (Pi.single i 1)⟩

set_option maxHeartbeats 950000 in
/-- A copy of C in Ω independent of a field B over the algebraically
closed field A. Every A-linear specialization still respects any B-linear
relation of the new copy. -/
theorem independentCopy (A B C Ω : Type u) [Field A] [Field B] [Field C] [Field Ω]
    [Algebra A B] [Algebra A C] [Algebra A Ω] [Algebra B Ω] [IsScalarTower A B Ω]
    [IsAlgClosed A] [IsAlgClosed Ω] [FinTrdeg A C] (h : ℵ₀ ≤ Algebra.trdeg B Ω) :
    ∃ g : C →ₐ[A] Ω, ∀ (n : ℕ) (v : Fin n → C) (w : Fin n → Ω),
      (∀ c : Fin n → A, ∑ i, c i • v i = 0 → ∑ i, c i • w i = 0) →
      ∀ d : Fin n → B, ∑ i, d i • g (v i) = 0 → ∑ i, d i • w i = 0 := by
  let T := B ⊗[A] C
  have : IsDomain T := isDomain_tensorProduct_of_isAlgClosed A B C
  let K := FractionRing T
  let j : T →ₐ[B] K := IsScalarTower.toAlgHom B T K
  have hj : Function.Injective j := IsFractionRing.injective T K
  let a : C →ₐ[A] K := (j.restrictScalars A).comp Algebra.TensorProduct.includeRight
  let D := IntermediateField.adjoin B (Set.range a)
  have : FinTrdeg B D := finiteAdjoin A B C K a.toRingHom
    (by ext x; exact (IsScalarTower.algebraMap_apply A B K x).symm.trans (a.commutes x).symm)
  let f : C →ₐ[A] D := a.codRestrict (D.restrictScalars A).toSubalgebra
    (fun c => IntermediateField.subset_adjoin B (Set.range a) ⟨c,rfl⟩)
  obtain ⟨i⟩ := finiteEmbedding B D Ω h
  refine ⟨(i.restrictScalars A).comp f, fun n v w hl d hd => ?_⟩
  have ht : ∑ l, d l • f (v l) = 0 := by
    apply i.injective
    rw [map_sum, map_zero]
    exact (Finset.sum_congr rfl (fun l _ =>
      i.toLinearMap.map_smul (d l) (f (v l)))).trans hd
  have hz : ∑ l, d l ⊗ₜ[A] v l = 0 := by
    have he := congrArg D.val ht
    rw [map_sum, map_zero] at he
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes] at he
    apply hj
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) he
    change j (d l ⊗ₜ[A] v l) = algebraMap B K (d l) * j (1 ⊗ₜ[A] v l)
    rw [← j.commutes, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  obtain ⟨φ, hp⟩ := linearSpecialization v w hl
  simpa only [map_sum, map_zero, LinearMap.liftBaseChange_tmul, hp] using
    congrArg (φ.liftBaseChange B) hz


section
variable {k E : Type u} [Field k] [Field E] [Algebra k E] [Algebra k Ω]
  [IsAlgClosed Ω] [FinTrdeg k E]

theorem closureFinite (K F : Type u) [Field K] [Field F] [Algebra K F] :
    FinTrdeg K (algebraicClosure K F) :=
  finTrdeg_iff_trdeg.mpr (by
    rw [trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic K F)]
    exact Cardinal.aleph0_pos)

omit [IsAlgClosed Ω] in
theorem finiteFieldRange (x : E →ₐ[k] Ω) : FinTrdeg k x.fieldRange := by
  rw [finTrdeg_iff_trdeg]
  exact (trdeg_le_of_injective x.equivFieldRange.symm.toAlgHom
    x.equivFieldRange.symm.injective).trans_lt (trdeg_lt_aleph0 k E)

set_option maxHeartbeats 1400000 in
theorem freshConjugate {E' : Type u} [Field E'] [Algebra k E'] [FinTrdeg k E']
    {K : Type u} [Field K] [Algebra k K] [FinTrdeg k K]
    (hΩ : ℵ₀ ≤ Algebra.trdeg k Ω) (x : K →ₐ[k] Ω) (y : E →ₐ[k] Ω) (x' : E' →ₐ[k] Ω) :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ a, IsAlgebraic x.fieldRange a → σ a = a) ∧
      ∀ (n : ℕ) (v : Fin n → E) (w : Fin n → Ω),
        (∀ c : Fin n → Ω, (∀ i, IsAlgebraic x.fieldRange (c i)) →
          ∑ i, c i * y (v i) = 0 → ∑ i, c i * w i = 0) →
        ∀ d : Fin n → Ω, (∀ i, IsAlgebraic x'.fieldRange (d i)) →
          ∑ i, d i * σ (y (v i)) = 0 → ∑ i, d i * w i = 0 := by
  let A := (algebraicClosure x.fieldRange Ω).restrictScalars k
  have : IsAlgClosed A := by
    exact IsAlgClosure.isAlgClosed x.fieldRange (K := ↥(algebraicClosure x.fieldRange Ω))
  have := finiteFieldRange x
  have := closureFinite x.fieldRange Ω
  have : FinTrdeg k A := FinTrdeg.trans k x.fieldRange (algebraicClosure x.fieldRange Ω)
  let D := IntermediateField.adjoin A (Set.range x')
  let B := (algebraicClosure D Ω).restrictScalars A
  let C := IntermediateField.adjoin A (Set.range y)
  have hf {F : Type u} [Field F] [Algebra k F] [FinTrdeg k F] (u : F →ₐ[k] Ω) : FinTrdeg A (IntermediateField.adjoin A (Set.range u)) :=
    finiteAdjoin k A F Ω u.toRingHom <| by
      ext a
      exact (IsScalarTower.algebraMap_apply k A Ω a).symm.trans (u.commutes a).symm
  have : FinTrdeg A C := hf y
  have : FinTrdeg A D := hf x'
  have := closureFinite D Ω
  have : FinTrdeg A B := FinTrdeg.trans A D (algebraicClosure D Ω)
  obtain ⟨g, hg⟩ := independentCopy A B C Ω
    (infiniteOver A B Ω (infiniteOver k A Ω hΩ))
  obtain ⟨σ,hσ⟩ := extendEmbedding C g
  refine ⟨σ.restrictScalars k, fun a ha =>
    σ.commutes (⟨a,mem_algebraicClosure_iff.mpr ha⟩ : A), ?_⟩
  intro n v w hw d hd he
  let r : x'.fieldRange →+* D := (algebraMap x'.fieldRange Ω).codRestrict D <| by
    intro a
    exact IntermediateField.subset_adjoin _ _ (AlgHom.mem_fieldRange.mp a.property)
  let c (i : Fin n) : B := ⟨d i, mem_algebraicClosure_iff.mpr
    ((hd i).ringHom_of_comp_eq r (RingHom.id Ω) r.injective rfl)⟩
  let t (i : Fin n) : C := ⟨y (v i), IntermediateField.subset_adjoin _ _ ⟨_,rfl⟩⟩
  suffices ∑ i, c i • w i = 0 by
    simp only [Algebra.smul_def] at this
    exact this
  refine hg n t w ?_ c ?_
  · intro a ha
    have h := congrArg C.val ha
    rw [map_sum, map_zero] at h
    simp only [Algebra.smul_def, map_mul] at h
    simp only [Algebra.smul_def]
    exact hw (fun i => a i) (fun i => mem_algebraicClosure_iff.mp (a i).property) h
  · simp only [Algebra.smul_def, ← hσ]
    exact he

end

end BCHM.NR
