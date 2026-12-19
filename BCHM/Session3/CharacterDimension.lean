module

public import BCHM.Session3.CharacterLocalization
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.Algebraic.LinearIndependent
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A complement algebra is contained in the ring of a single principal
affine chart. Its dimension over the constants is at most countable, so
over uncountable algebraically closed constants all its maximal ideals
are rational. -/
@[expose] public noncomputable section
open scoped Classical Cardinal
universe u
namespace BCHM.Session3.Descent
variable {k L : Type u} [Field k] [Field L] {j : k →+* L} {R C : Subring L}

theorem Charts.scalar_mem (h : Charts j R C) (c : k) : j c ∈ C := by
  obtain ⟨F,hF⟩ := h.finite
  apply h.contains
  rw [SetLike.coe_injective hF]
  exact Subring.subset_closure (Or.inl (Set.mem_range_self c))

theorem Charts.small [Algebra k L] (h : Charts (algebraMap k L) R C) :
    ∃ F : Finset L, (C : Set L) ⊆ Algebra.adjoin k (F : Set L) := by
  obtain ⟨D,⟨d,hd⟩,hne,ho⟩ := h.opens
  obtain ⟨F,hF⟩ := h.finite
  let A := Algebra.adjoin k (↑(insert d⁻¹ F) : Set L)
  refine ⟨insert d⁻¹ F,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := (ho x).mp hx d hd
  have h₁ : d^n*x ∈ A := by
    apply Algebra.adjoin_mono (s := (F : Set L)) (by simp)
    rw [Algebra.mem_adjoin_iff,← SetLike.coe_injective hF]
    exact hn
  have h₂ : d⁻¹ ∈ A := Algebra.subset_adjoin (Finset.mem_insert_self ..)
  change x ∈ A
  simpa only [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero n (hne d hd))]
    using A.mul_mem (A.pow_mem h₂ n) h₁

theorem Charts.rank [Algebra k L] (B : Subalgebra k L)
    (h : Charts (algebraMap k L) R B.toSubring) : Module.rank k B ≤ ℵ₀ := by
  obtain ⟨F,hF⟩ := h.small
  let g := Subalgebra.inclusion (show B ≤ Algebra.adjoin k (F : Set L) from hF)
  have hg : Function.Injective g.toLinearMap := fun _ _ e =>
    Subtype.ext (congrArg (fun u : Algebra.adjoin k (F : Set L) => u.val) e)
  exact (g.toLinearMap.rank_le_of_injective hg).trans
    ((Algebra.rank_adjoin_le _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))

theorem quotient_character [Uncountable k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [Algebra k B] (hb : Module.rank k B ≤ ℵ₀)
    (P : Ideal B) [P.IsMaximal] :
    ∃ χ : B →ₐ[k] k, ∀ x ∈ P, χ x = 0 := by
  letI := Ideal.Quotient.field P
  have hdim : Module.rank k (B ⧸ P) ≤ ℵ₀ :=
    ((Ideal.Quotient.mkₐ k P).toLinearMap.rank_le_of_surjective
      Ideal.Quotient.mk_surjective).trans hb
  have : Algebra.IsAlgebraic k (B ⧸ P) := by
    constructor
    intro x
    by_contra ht
    exact Cardinal.aleph0_lt_mk (α := k) |>.not_ge
      ((Transcendental.linearIndependent_sub_inv ht).cardinal_le_rank.trans hdim)
  let φ : (B ⧸ P) →ₐ[k] k := IsAlgClosed.lift
  exact ⟨φ.comp (Ideal.Quotient.mkₐ k P),fun x hx =>
    (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero φ)⟩

theorem Charts.unctbl [Uncountable k] [IsAlgClosed k]
    (h : Charts j R C) (hn : ¬FiniteOver (Set.range j) (C : Set L)) :
    ∃ χ : L → k, (∀ t : k, χ (j t) = t) ∧
      (∀ x ∈ C, ∀ y ∈ C, χ (x+y) = χ x + χ y ∧ χ (x*y) = χ x * χ y) ∧
      ∀ s ∈ C, χ s ≠ 0 → ¬FiniteOver (Set.range j) (PrincipalOpen C s) := by
  letI := j.toAlgebra
  let B : Subalgebra k L := { C with algebraMap_mem' := h.scalar_mem }
  have hc (c : j.fieldRange) : c.val ∈ C := by
    obtain ⟨t,ht⟩ := c.property
    rw [← ht]
    exact h.scalar_mem t
  obtain ⟨P,hP,hJ⟩ := Ideal.exists_le_maximal _ (goodIdeal j.fieldRange C hc hn)
  obtain ⟨φ,hφ⟩ := quotient_character (k := k) B (Charts.rank B h) P
  let χ (x : L) := if hx : x ∈ C then φ ⟨x,hx⟩ else 0
  have hχ {x : L} (hx : x ∈ C) : χ x = φ ⟨x,hx⟩ := dif_pos hx
  refine ⟨χ,fun t => (hχ (h.scalar_mem t)).trans (φ.commutes t),
    fun x hx y hy => ?_, fun s hs hs' hf => ?_⟩
  · rw [hχ (C.add_mem hx hy),hχ (C.mul_mem hx hy),hχ hx,hχ hy]
    exact ⟨map_add φ ⟨x,hx⟩ ⟨y,hy⟩,map_mul φ ⟨x,hx⟩ ⟨y,hy⟩⟩
  rw [hχ hs] at hs'
  have h0 : (⟨s,hs⟩ : C) ≠ 0 := fun he => hs' ((congrArg φ he).trans (map_zero φ))
  exact hs' (hφ _ (hJ (Ideal.subset_span ⟨h0,hf⟩)))

theorem Charts.allConstants [IsAlgClosed k] (hk : Large k)
    (h : Charts j R C) (hn : ¬FiniteOver (Set.range j) (C : Set L)) :
    ∃ χ : L → k, (∀ t : k, χ (j t) = t) ∧
      (∀ x ∈ C, ∀ y ∈ C, χ (x+y) = χ x + χ y ∧ χ (x*y) = χ x * χ y) ∧
      ∀ s ∈ C, χ s ≠ 0 → ¬FiniteOver (Set.range j) (PrincipalOpen C s) := by
  by_cases hc : Countable k
  · exact h.constantCharacter hk hn
  have := not_countable_iff.mp hc
  exact h.unctbl hn

end BCHM.Session3.Descent
end
