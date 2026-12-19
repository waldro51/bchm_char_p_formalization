module

public import BCHM.Session5.Fresh
import Mathlib.Algebra.MvPolynomial.Rename

/-! A strict specialization over a common coefficient field lowers the
transcendence degree. A nonzero relation that becomes zero would give
one more independent element than the dimension bound allows. -/
@[expose] public noncomputable section
open Cardinal MvPolynomial
open scoped Classical nonZeroDivisors
namespace BCHM.NR
universe u
variable {k E Ω : Type u} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra k Ω]
variable (K : Type u) [Field K] [Algebra K Ω]

def Relations (y z : E →ₐ[k] Ω) : Prop :=
  ∀ (n : ℕ) (v : Fin n → E) (c : Fin n → K), ∑ i, c i • y (v i) = 0 →
    ∑ i, c i • z (v i) = 0

variable {K} {y z : E →ₐ[k] Ω}

theorem Relations.poly (h : Relations K y z) (p : MvPolynomial E K)
    (hp : aeval y p = 0) : aeval z p = 0 := by
  let e := (Fintype.equivFin ↥p.support).symm
  let v (i : Fin (Fintype.card ↥p.support)) := (e i).val.prod (fun a n => a ^ n)
  let c (i : Fin (Fintype.card ↥p.support)) := p.coeff (e i).val
  have he (w : E →ₐ[k] Ω) : ∑ i, c i • w (v i) = aeval w p := by
    let f (d : E →₀ ℕ) := algebraMap K Ω (p.coeff d) * ∏ j ∈ d.support, w j ^ d j
    rw [aeval_def, eval₂_eq]
    refine Eq.trans ?_ ((e.sum_comp (fun d => f d.val)).trans (Finset.sum_attach p.support f))
    simp only [f,c,v,Finsupp.prod,Algebra.smul_def,map_prod,map_pow]
  rw [← he] at hp ⊢
  exact h _ v c hp

theorem toRelations (h : ∀ p : MvPolynomial E K, aeval y p = 0 → aeval z p = 0) :
    Relations K y z := by
  intro n v c he
  simp only [Algebra.smul_def] at he ⊢
  have hp := h (∑ i, C (c i) * X (v i)) (by
    simp only [map_sum, map_mul, aeval_C, aeval_X]
    exact he)
  simpa only [map_sum, map_mul, aeval_C, aeval_X] using hp

theorem adjoinBound (K : Type u) [Field K] [Algebra K Ω]
    (s : Set Ω) {ι : Type u} (v : ι → Ω) (hv : AlgebraicIndependent K v)
    (h : ∀ i, v i ∈ IntermediateField.adjoin K s) :
    #ι ≤ Algebra.trdeg K (IntermediateField.adjoin K s) := by
  let A := IntermediateField.adjoin K s
  let t : ι → A := fun i => ⟨v i,h i⟩
  exact (AlgebraicIndependent.of_comp (x := t) A.val hv).cardinalMk_le_trdeg

theorem strictSpecialization {ι : Type u} (h : Relations K y z)
    (v : ι → E) (hv : AlgebraicIndependent K (z ∘ v)) (hn : #ι < ℵ₀)
    (hd : Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) ≤ #ι) :
    Relations K z y := by
  have hy : AlgebraicIndependent K (y ∘ v) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply algebraicIndependent_iff.mp hv
    rw [← aeval_rename]
    exact h.poly _ (by rw [aeval_rename]; exact hp)
  apply toRelations
  intro p hp
  by_contra hne
  let a := aeval y p
  let R := Algebra.adjoin K (Set.range (y ∘ v))
  let S := Algebra.adjoin K (Set.range y)
  have ha : a ∈ S := by
    rw [show S = _ from Algebra.adjoin_range_eq_range_aeval K y]
    exact ⟨p,rfl⟩
  have hrs : R ≤ S := Algebra.adjoin_mono (Set.range_comp_subset_range v y)
  have halg : IsAlgebraic R a := by
    by_contra ht
    have hi := (hy.option_iff_transcendental a).mpr ht
    have hu := adjoinBound K (Set.range y) _ hi (by
      rintro (_ | i)
      · exact IntermediateField.algebra_adjoin_le_adjoin K (Set.range y) ha
      exact IntermediateField.subset_adjoin _ _ ⟨v i,rfl⟩)
    obtain ⟨m,hm⟩ := Cardinal.lt_aleph0.mp hn
    have hh := hu.trans hd
    rw [Cardinal.mk_option, hm, ← Nat.cast_add_one] at hh
    exact (Nat.not_succ_le_self m) (Nat.cast_le.mp hh)
  obtain ⟨b,hb,r,hr,hab⟩ := halg.exists_ne_zero_eq_adjoin_mul
    (mem_nonZeroDivisors_iff_ne_zero.mpr hne)
  have hb' : b ∈ S := by
    clear hab
    induction hb using Algebra.adjoin_induction with
    | mem b h => exact (Set.mem_singleton_iff.mp h).symm ▸ ha
    | algebraMap r => exact hrs r.property
    | add _ _ _ _ h₁ h₂ => exact S.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact S.mul_mem h₁ h₂
  have hr' : r.val ∈ Algebra.adjoin K (Set.range (y ∘ v)) := r.property
  change b ∈ Algebra.adjoin K (Set.range y) at hb'
  rw [Algebra.adjoin_range_eq_range_aeval] at hb' hr'
  obtain ⟨q, rfl⟩ := hb'
  obtain ⟨t,ht⟩ := hr'
  change aeval (y ∘ v) t = r.val at ht
  have eq := h.poly (p*q - rename v t) (by
    rw [map_sub, map_mul, aeval_rename, ht]
    exact sub_eq_zero.mpr hab)
  rw [map_sub, map_mul, hp, zero_mul, aeval_rename, zero_sub, neg_eq_zero] at eq
  have hz := algebraicIndependent_iff.mp hv t eq
  rw [hz,map_zero] at ht
  exact hr (Subtype.ext ht.symm)


/-- A tuple specialized to independent values is itself independent. -/
theorem Relations.independent {ι : Type u} (h : Relations K y z) {v : ι → E}
    (hv : AlgebraicIndependent K (z ∘ v)) : AlgebraicIndependent K (y ∘ v) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply algebraicIndependent_iff.mp hv
  rw [← aeval_rename]
  exact h.poly _ (by rw [aeval_rename]; exact hp)

/-- A change of coefficient fields inside a common ambient field. -/
theorem adjoinBoundOfLe (F L : IntermediateField k Ω) (hf : F ≤ L)
    (y : E →ₐ[k] Ω) :
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range y)) ≤
      Algebra.trdeg F (IntermediateField.adjoin F (Set.range y)) := by
  obtain ⟨ι, v, hv, hi, hd⟩ := adjoinBasis L Ω (Set.range y)
  let r := IntermediateField.inclusion hf
  have hh : AlgebraicIndependent F v :=
    AlgebraicIndependent.of_ringHom_of_comp_eq (x := v) r (RingHom.id Ω) hi r.injective rfl
  rw [hd]
  exact adjoinBound _ _ v hh fun i => IntermediateField.subset_adjoin _ _ (hv i)

end BCHM.NR
