module
public import BCHM.Session3.GenericPrime

/-! Tests for finite generation on the generic scheme. Clear the
denominators of a proposed finite generating list before prescribing
coordinates. In the other direction, finite type on any principal base
open implies finite type over the generic field. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Session3.Descent
variable {k : Type u} [Field k] {T : Variety k} {A C R : Subring T.F}

theorem finite_on_generic (ha : Set.range (scalar T) ⊆ (A : Set T.F))
    (h : A ≤ C) {s : T.F} (hs : s ∈ A) (hz : s ≠ 0)
    (hf : FiniteType T (Invert C s)) : OverGeneric A (Localized C A) := by
  obtain ⟨E,hE⟩ := hf
  let B := Subring.closure (Localized A A ∪ (E : Set T.F))
  have hc : (Invert C s : Set T.F) ⊆ Localized C A := by
    rintro x ⟨m,hm⟩
    exact ⟨s^m,A.pow_mem hs m,pow_ne_zero _ hz,hm⟩
  have hB : Invert C s ⊆ B := by
    rw [hE]
    apply Subring.closure_mono
    exact Set.union_subset_union (fun x hx => base_fractions _ (ha hx)) Set.Subset.rfl
  refine ⟨E,Set.Subset.antisymm ?_ (show B ≤ loc C A h from Subring.closure_le.mpr ?_)⟩
  · rintro x ⟨d,hd,hd0,hm⟩
    have hi : d⁻¹ ∈ B := Subring.subset_closure (.inl
      (show d⁻¹ ∈ Localized A A from ⟨d,hd,hd0,by rw [mul_inv_cancel₀ hd0]; exact A.one_mem⟩))
    have hdx := hB (show d*x ∈ Invert C s from ⟨0,by simpa using hm⟩)
    exact (inv_mul_cancel_left₀ hd0 x) ▸ B.mul_mem hi hdx
  · rintro x (hx|hx)
    · exact base_loc h ⟨x,hx⟩
    · apply hc
      rw [hE]
      exact Subring.subset_closure (.inr hx)

/-- A prime in the non-finite-type locus with generic image in the base. -/
theorem prime_over_generic (ha : Set.range (scalar T) ⊆ (A : Set T.F))
    (h : A ≤ C) (hn : ¬OverGeneric A (Localized C A)) :
    ∃ P : Ideal C, P.IsPrime ∧ (∀ s : C, s.val ∈ A → s ∈ P → s = 0) ∧
      ∀ s : C, s ∉ P → ¬FiniteType T (Invert C s.val) := by
  let M : Submonoid C :=
    { carrier := {s | s.val ∈ A ∧ s ≠ 0}
      one_mem' := ⟨A.one_mem,one_ne_zero⟩
      mul_mem' := fun x y => ⟨A.mul_mem x.1 y.1,mul_ne_zero x.2 y.2⟩ }
  have hC : Set.range (scalar T) ⊆ (C : Set T.F) := fun _ h' => h (ha h')
  obtain ⟨P,hP,hd,hp⟩ := bad_prime_avoiding C hC M
    (fun s hs => ⟨hs.2,fun hf => hn (finite_on_generic ha h hs.1
      (fun e => hs.2 (Subtype.ext e)) hf)⟩)
  exact ⟨P,hP,fun s hs hsp => Classical.byContradiction fun hz =>
    Set.disjoint_left.mp hd hsp ⟨hs,hz⟩,hp⟩

/-- An affine successor regularizing any finite list must still carry a
pole that no nonzero base scalar can clear. -/
def PoleTest (A C : Subring T.F) : Prop :=
  ∀ F : Finset T.F, (F : Set T.F) ⊆ C →
    ∃ (s : T.F) (R : Subring T.F), s ∈ C ∧ s ≠ 0 ∧ s⁻¹ ∈ R ∧ A ≤ R ∧
      (F : Set T.F) ⊆ R ∧ ∃ x ∈ Invert C s, x ∉ Localized R A

theorem not_finite (h : PoleTest A C) : ¬ OverGeneric A (Localized C A) := by
  rintro ⟨E,hE⟩
  have denom (e : E) : ∃ d ∈ A, d ≠ 0 ∧ d*e.val ∈ C := by
    change e.val ∈ Localized C A
    rw [hE]
    exact Subring.subset_closure (.inr e.property)
  choose d hd hz he using denom
  let num := fun e : E => d e * e.val
  obtain ⟨s,R,_,hs,hi,hA,hF,x,⟨m,hm⟩,hx⟩ := h (Finset.univ.image num)
    (by rintro t ht; obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht; exact he e)
  let B := loc R A hA
  have hl : Localized C A ⊆ B := by
    rw [hE]
    apply Subring.closure_le.mpr
    rintro y (hy|hy)
    · exact base_loc hA ⟨y,hy⟩
    · let e : E := ⟨y,hy⟩
      exact ⟨d e,hd e,hz e,hF (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)⟩
  have hb : s⁻¹ ∈ B := ⟨1,A.one_mem,one_ne_zero,by simpa using hi⟩
  have ht := B.mul_mem (B.pow_mem hb m)
    (hl (show s^m*x ∈ Localized C A from ⟨1,A.one_mem,one_ne_zero,by simpa using hm⟩))
  rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hs)] at ht
  exact hx ht

end BCHM.Graphs.Generic
end
