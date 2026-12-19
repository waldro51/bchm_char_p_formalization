module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! Local algebra for exposing a given divisorial valuation by one blowup. -/

@[expose] public section
noncomputable section
open scoped Classical
universe u
namespace BCHM.Resolution
variable {R S A D : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing D]

/-- Clear the denominators of a finite family simultaneously. -/
theorem common_denominator [IsDomain S] (u : R →+* S)
    (h : ∀ x : S, ∃ a b : R, u b ≠ 0 ∧ u a = u b * x) (F : Finset S) :
    ∃ b : R, u b ≠ 0 ∧ ∀ x ∈ F, ∃ a : R, u a = u b * x := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert x F _ ih =>
    obtain ⟨a, b, hb, ha⟩ := h x
    obtain ⟨c, hc, hF⟩ := ih
    refine ⟨b * c, by rw [map_mul]; exact mul_ne_zero hb hc, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨c * a, by rw [map_mul, ha, map_mul, ← mul_assoc, mul_comm (u c)]⟩
    obtain ⟨d, hd⟩ := hF y hy
    exact ⟨b * d, by rw [map_mul, hd, map_mul, mul_assoc]⟩

/-- If a local subring of an essentially finite type local extension
contains the essential generators, it contains every element. -/
private theorem surjective_of_generators (u : R →+* S) (hu : u.EssFiniteType)
    (i : A →+* D) [IsLocalHom i] (j : S →+* D) (hj : Function.Surjective j)
    (hbase : ∀ r, ∃ a, i a = j (u r)) (hgen : ∀ x ∈ hu.finset, ∃ a, i a = j x) :
    Function.Surjective i := by
  let _ := u.toAlgebra
  have : Algebra.EssFiniteType R S := hu
  have h (x : S) (hx : x ∈ Algebra.adjoin R (hu.finset : Set S)) : ∃ a, i a = j x := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact hgen y hy
    | algebraMap r => exact hbase r
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [map_mul, map_mul, ha, hb]⟩
  intro d
  obtain ⟨s, rfl⟩ := hj d
  obtain ⟨t, ht, htunit, hst⟩ := (Algebra.essFiniteType_cond_iff R S hu.finset).mp
    (Algebra.EssFiniteType.isLocalization R S) s
  obtain ⟨a, ha⟩ := h t ht
  obtain ⟨b, hb⟩ := h (s * t) hst
  obtain ⟨v, rfl⟩ := isUnit_of_map_unit i a (ha.symm ▸ htunit.map j)
  refine ⟨b * ↑v⁻¹, (htunit.map j).mul_left_inj.mp ?_⟩
  rw [← ha, ← map_mul, mul_assoc, Units.inv_mul, mul_one, hb, map_mul, ha]

/-- Write finitely many essential generators of the valuation ring S
with denominator b. On a model where the contraction of (b) is principal,
its generator at the centre already differs from b by a unit. Thus every
essential generator is regular there. D allows a renamed copy of S, e.g.
the local ring of a further model lying over the original prime. -/
theorem surjective_of_principal [IsDomain D] (u : R →+* S) (hu : u.EssFiniteType)
    (b : R) (hb : u b ≠ 0)
    (hgen : ∀ x ∈ hu.finset, ∃ a : R, u a = u b * x)
    (f : R →+* A) (i : A →+* D) [IsLocalHom i] (j : S →+* D)
    (hj : Function.Bijective j) (hc : ∀ r, i (f r) = j (u r))
    (h : ∃ c : A, ((Ideal.span {u b}).comap u).map f = Ideal.span {c}) :
    Function.Surjective i := by
  obtain ⟨c, hc'⟩ := h
  have hle : (Ideal.span {c}).map i ≤ Ideal.span {i (f b)} := by
    rw [← hc', Ideal.map_map, hc]
    have eq : i.comp f = j.comp u := RingHom.ext hc
    rw [eq, ← Ideal.map_map]
    have ht := Ideal.map_mono (f := j) (Ideal.map_comap_le (f := u) (K := Ideal.span {u b}))
    exact ht.trans (le_of_eq (by rw [Ideal.map_span, Set.image_singleton]))
  have hcdiv := Ideal.mem_span_singleton.mp
    (hle (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨v, hv⟩ := hcdiv
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp
    (show f b ∈ Ideal.span {c} by
      rw [← hc']
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  have hne : i (f b) ≠ 0 := by rw [hc]; exact (map_ne_zero_iff j hj.injective).mpr hb
  have hunit : IsUnit t := by
    apply isUnit_of_map_unit i
    apply isUnit_of_dvd_one
    exact ⟨v, mul_left_cancel₀ hne (by
      rw [mul_one, mul_comm (i t), ← mul_assoc, ← hv, ← map_mul]
      exact congrArg i ht)⟩
  rw [← Ideal.span_singleton_mul_right_unit hunit, ← ht] at hc'
  apply surjective_of_generators u hu i j hj.surjective (fun r => ⟨f r, hc r⟩)
  intro x hx
  obtain ⟨a, ha⟩ := hgen x hx
  have ha' : f a ∈ Ideal.span {f b} := by
    rw [← hc']
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.mpr ⟨x, ha⟩)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ha'
  refine ⟨z, mul_left_cancel₀ hne ?_⟩
  rw [← map_mul, ← hz, hc, ha, map_mul, hc]

end BCHM.Resolution
end
end
