module

public import BCHM.Session5.Fresh
public import BCHM.Session5.Endpoint

/-! Fresh copies of a family over the algebraic closure of the parameter field.
The specialization assertion does not require separability. -/
@[expose] public noncomputable section
open Cardinal
open scoped Classical
universe u
namespace BCHM.NR
variable {k K E H Ω : Type u} [Field k] [Field K] [Field E] [Field H] [Field Ω]
    [Algebra k K] [Algebra k E] [Algebra k H] [Algebra k Ω]

theorem extendPoint [IsAlgClosed Ω] [FinTrdeg k H] [FinTrdeg k E]
    (hi : ℵ₀ ≤ Algebra.trdeg k Ω) (p : H →ₐ[k] E) (x : H →ₐ[k] Ω) :
    ∃ a : E →ₐ[k] Ω, a.comp p = x := by
  obtain ⟨b⟩ := finiteEmbedding k E Ω hi
  let v := b.comp p
  have := finiteFieldRange v
  obtain ⟨σ,hσ⟩ := extendEmbedding v.fieldRange (x.comp v.equivFieldRange.symm.toAlgHom)
  refine ⟨σ.toAlgHom.comp b,?_⟩
  ext t
  have h := hσ (v.equivFieldRange t)
  rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] at h
  exact h

def PreservesRelations (p : K →ₐ[k] E) (a b : E →ₐ[k] Ω) (D : IntermediateField k Ω) : Prop :=
  ∀ (n : ℕ) (v : Fin n → E) (w : Fin n → Ω),
    (∀ c : Fin n → Ω, (∀ i, IsAlgebraic (a.comp p).fieldRange (c i)) →
      ∑ i, c i * a (v i) = 0 → ∑ i, c i * w i = 0) →
    ∀ d : Fin n → Ω, (∀ i, IsAlgebraic D (d i)) →
      ∑ i, d i * b (v i) = 0 → ∑ i, d i * w i = 0

theorem freshMember [IsAlgClosed Ω] [FinTrdeg k K] [FinTrdeg k E] [FinTrdeg k H]
    (hi : ℵ₀ ≤ Algebra.trdeg k Ω) (p : K →ₐ[k] E) (a : E →ₐ[k] Ω) (x : H →ₐ[k] Ω) :
    ∃ (b : E →ₐ[k] Ω) (D : IntermediateField k Ω), x.fieldRange ≤ D ∧ a.fieldRange ≤ D ∧
      a.comp p = b.comp p ∧ PreservesRelations p a b D := by
  let B := IntermediateField.adjoin a.fieldRange (Set.range x)
  let D := B.restrictScalars k
  have := finiteFieldRange a
  have : FinTrdeg a.fieldRange B :=
    finiteAdjoin k a.fieldRange H Ω x.toRingHom (by
      ext t
      exact (IsScalarTower.algebraMap_apply k a.fieldRange Ω t).symm.trans (x.commutes t).symm)
  have : FinTrdeg k D := FinTrdeg.trans k a.fieldRange B
  obtain ⟨σ,hσ,h⟩ := freshConjugate hi (a.comp p) a D.val
  refine ⟨σ.toAlgHom.comp a,D,fun _ ht => IntermediateField.subset_adjoin _ _
    (AlgHom.mem_fieldRange.mp ht),fun t ht => ?_,?_,?_⟩
  · exact B.algebraMap_mem (⟨t,ht⟩ : a.fieldRange)
  · ext t
    exact (hσ _ (isAlgebraic_algebraMap (A := Ω)
      (⟨_,AlgHom.mem_fieldRange.mpr ⟨t,rfl⟩⟩ : (a.comp p).fieldRange))).symm
  · intro n v w hw d hd he
    exact h n v w hw d (fun i => (hd i).ringHom_of_comp_eq
      D.val.equivFieldRange.toRingEquiv.toRingHom (RingHom.id Ω)
      D.val.equivFieldRange.injective rfl) he

theorem algebraicOfLe {D D' : IntermediateField k Ω} (h : D ≤ D') {t : Ω}
    (ha : IsAlgebraic D t) : IsAlgebraic D' t :=
  ha.ringHom_of_comp_eq (IntermediateField.inclusion h).toRingHom (RingHom.id Ω)
    (IntermediateField.inclusion h).injective rfl

theorem algebraicIn {D : IntermediateField k Ω} {t : Ω} (ht : t ∈ D) : IsAlgebraic D t :=
  isAlgebraic_algebraMap (A := Ω) (⟨t,ht⟩ : D)

variable {p : K →ₐ[k] E} {a b : E →ₐ[k] Ω} {D : IntermediateField k Ω}

theorem PreservesRelations.algebraic (h : PreservesRelations p a b D) (t : E)
    (ht : IsAlgebraic D (b t)) : IsAlgebraic p.fieldRange t := by
  let e := p.equivFieldRange.symm.trans (a.comp p).equivFieldRange
  have he : (algebraMap (a.comp p).fieldRange Ω).comp e.toRingEquiv.toRingHom =
      a.toRingHom.comp (algebraMap p.fieldRange E) := by
    ext z
    exact congrArg (fun t : p.fieldRange => a t.val) (p.equivFieldRange.apply_symm_apply z)
  apply (isAlgebraic_ringHom_iff_of_comp_eq e.toRingEquiv a.toRingHom a.injective he).mp
  change IsAlgebraic (a.comp p).fieldRange (a t)
  by_contra hn
  have hz := h 2 ![t,1] ![1,0] (by
    intro c hc h0
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,map_one,
      mul_one,mul_zero,add_zero] at h0 ⊢
    by_contra hc0
    have ht' : a t = -c 1 / c 0 := by
      apply (eq_div_iff hc0).mpr
      rw [mul_comm]
      exact eq_neg_of_add_eq_zero_left h0
    rw [ht',div_eq_mul_inv] at hn
    exact hn ((hc 1).neg.mul (IsAlgebraic.inv_iff.mpr (hc 0)))) ![1,-b t] (by
      rw [Fin.forall_fin_two]
      exact ⟨isAlgebraic_one,ht.neg⟩) (by simp [Fin.sum_univ_two])
  simp [Fin.sum_univ_two] at hz

/-- Independence over the parameter field survives scalar extension
to its algebraic closure in the chosen universal field. -/
def GeometricIndependence (p : K →ₐ[k] E) (a : E →ₐ[k] Ω) : Prop :=
  ∀ n (v : Fin n → E),
    (∀ c : Fin n → K, ∑ i, p (c i) * v i = 0 → ∀ i, c i = 0) →
    ∀ d : Fin n → Ω, (∀ i, IsAlgebraic (a.comp p).fieldRange (d i)) →
      ∑ i, d i * a (v i) = 0 → ∀ i, d i = 0

theorem PreservesRelations.independent (h : PreservesRelations p a b D) (hd : a.fieldRange ≤ D)
    (hi : GeometricIndependence p a) (n : ℕ) (v : Fin n → E)
    (hv : ∀ c : Fin n → K, ∑ i, p (c i) * v i = 0 → ∀ i, c i = 0)
    (c : Fin n → E) (he : ∑ i, a (c i) * b (v i) = 0) (j : Fin n) : c j = 0 := by
  have hz := h n v (Pi.single j 1) (by
    intro d hd he
    simp [hi n v hv d hd he]) (a ∘ c)
    (fun i => algebraicIn (hd (AlgHom.mem_fieldRange.mpr ⟨c i,rfl⟩))) he
  simpa [Pi.single_apply] using hz

end BCHM.NR
end
