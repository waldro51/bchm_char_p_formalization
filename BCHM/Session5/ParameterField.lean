module

public import BCHM.Session5.MemberCopy
public import BCHM.Session5.TensorRelations

/-! Algebraic parameter coordinates making an incidence geometrically integral. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NR
variable {k K E Ω : Type u} [Field k] [Field K] [Field E] [Field Ω]
  [Algebra k K] [Algebra k E] [Algebra k Ω]

theorem algebraicImage (p : K →ₐ[k] E) (a : E →ₐ[k] Ω) (z : E) :
    IsAlgebraic p.fieldRange z ↔ IsAlgebraic (a.comp p).fieldRange (a z) := by
  let e := p.equivFieldRange.symm.trans (a.comp p).equivFieldRange
  have he : (algebraMap (a.comp p).fieldRange Ω).comp e.toRingEquiv.toRingHom =
      a.toRingHom.comp (algebraMap p.fieldRange E) := by
    ext t
    exact congrArg (fun t : p.fieldRange => a t.val) (p.equivFieldRange.apply_symm_apply t)
  exact (isAlgebraic_ringHom_iff_of_comp_eq e.toRingEquiv a.toRingHom a.injective he).symm

theorem GeometricIndependence.closed {p : K →ₐ[k] E} {a : E →ₐ[k] Ω}
    (h : GeometricIndependence p a) (z : E) (hz : IsAlgebraic p.fieldRange z) :
    z ∈ p.fieldRange := by
  by_contra hn
  have hzero := h 2 ![z,1] (by
    intro c hc
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at hc
    have h0 : c 0 = 0 := by
      by_contra h0
      apply hn
      refine AlgHom.mem_fieldRange.mpr ⟨-c 1 / c 0,?_⟩
      rw [map_div₀,map_neg,div_eq_iff ((map_ne_zero p).mpr h0),mul_comm]
      exact (eq_neg_of_add_eq_zero_left hc).symm
    rw [Fin.forall_fin_two]
    exact ⟨h0,p.injective (by simpa [h0] using hc)⟩)
    ![1,-a z] (by
      rw [Fin.forall_fin_two]
      exact ⟨isAlgebraic_one,((algebraicImage p a z).mp hz).neg⟩)
    (by simp [Fin.sum_univ_two]) 0
  exact one_ne_zero hzero

theorem algebraicComposite {D L : IntermediateField k Ω}
    (h : ∀ z ∈ L, IsAlgebraic D z) {z : Ω} (hz : IsAlgebraic L z) : IsAlgebraic D z := by
  let A := algebraicClosure D Ω
  have hle : L ≤ A.restrictScalars k := fun t ht => mem_algebraicClosure_iff.mpr (h t ht)
  have h' : z ∈ algebraicClosure A Ω := mem_algebraicClosure_iff.mpr (algebraicOfLe hle hz)
  rw [algebraicClosure.algebraicClosure_eq_bot] at h'
  obtain ⟨x,rfl⟩ := IntermediateField.mem_bot.mp h'
  exact mem_algebraicClosure_iff.mp x.property

theorem parameterCoordinates [Algebra.EssFiniteType k E]
    (D : IntermediateField k Ω) (e : E →ₐ[k] Ω) :
    ∃ (n : ℕ) (s : ULift.{u} (Fin n) → Ω), (∀ i, IsAlgebraic D (s i)) ∧
    ∀ {P T : Type u} [Field P] [Field T] [Algebra k P] [Algebra k T]
      (p : P →ₐ[k] T) (a : T →ₐ[k] Ω),
      (∀ z ∈ (a.comp p).fieldRange, IsAlgebraic D z) →
      (∀ i, s i ∈ (a.comp p).fieldRange) →
      (∀ t, a t ∈ IntermediateField.adjoin (a.comp p).fieldRange (Set.range e)) →
      GeometricIndependence p a := by
  let A := (algebraicClosure D Ω).restrictScalars k
  obtain ⟨S,hS⟩ := TensorRelations.finiteDefinition A.val e
  let b := (Fintype.equivFin S).symm
  refine ⟨_,fun i => (b i.down).val.val,fun i =>
    mem_algebraicClosure_iff.mp (b i.down).val.property,?_⟩
  intro P T _ _ _ _ p a hl hs ht n v hv d hd he i
  let L := (a.comp p).fieldRange
  have hL : L ≤ A.val.fieldRange := fun z hz =>
    ⟨⟨z,mem_algebraicClosure_iff.mpr (hl z hz)⟩,rfl⟩
  have hc (z : A) (hz : z ∈ S) : A.val z ∈ L := by
    obtain ⟨i,hi⟩ := b.surjective ⟨z,hz⟩
    have h : (b i).val.val ∈ L := hs ⟨i⟩
    rw [hi] at h
    exact h
  let d' : Fin n → A := fun j => ⟨d j,mem_algebraicClosure_iff.mpr
    (algebraicComposite hl (hd j))⟩
  suffices d' i = 0 from congrArg Subtype.val this
  refine hS L hL hc n (a ∘ v) (fun j => ht _) ?_ d' he i
  intro c h j
  choose r hr using fun j => AlgHom.mem_fieldRange.mp (c j).property
  have hr' : ∑ i, p (r i) * v i = 0 := by
    apply a.injective
    simp only [map_sum,map_mul,map_zero]
    exact (Finset.sum_congr rfl fun i _ =>
      congrArg (· * a (v i)) (hr i)).trans h
  exact Subtype.ext ((hr j).symm.trans (by rw [hv r hr' j,map_zero]; rfl))

end BCHM.NR
end
