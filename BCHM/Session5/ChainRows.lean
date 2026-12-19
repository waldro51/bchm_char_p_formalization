module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! Equations of a finite collection of functions can be recovered from
its unique coordinate rows on a maximal independent subcollection. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.NR

theorem rowsDetermine {E Ω : Type u} [Field Ω] (Z : Set (E → Ω))
    (w : E → Ω)
    (h : ∀ (m : ℕ) (g : Fin m → E) (a : E) (d : Fin m → Ω),
        (∀ z ∈ Z, z a = ∑ j, d j * z (g j)) →
        (∀ e : Fin m → Ω, (∀ z ∈ Z, z a = ∑ j, e j * z (g j)) → e = d) →
        w a = ∑ j, d j * w (g j))
    {n : ℕ} (f : Fin n → E) (c : Fin n → Ω) (he : ∀ z ∈ Z, ∑ i, c i * z (f i) = 0) :
    ∑ i, c i * w (f i) = 0 := by
  let v (i : Fin n) (z : Z) := z.val (f i)
  obtain ⟨ι,b,hb,hs,hi⟩ := exists_linearIndependent' Ω v
  letI := Fintype.ofInjective b hb
  let m := Fintype.card ι
  let a : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let g (j : Fin m) := f (b (a j))
  let u := (v ∘ b) ∘ a
  have hu : LinearIndependent Ω u := hi.comp _ a.injective
  have hm (i : Fin n) : v i ∈ Submodule.span Ω (Set.range u) := by
    rw [show Set.range u = Set.range (v ∘ b) from a.surjective.range_comp (v ∘ b),hs]
    exact Submodule.subset_span ⟨_,rfl⟩
  choose d hd using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hm i)
  have ho (i : Fin n) (z) (hz : z ∈ Z) : z (f i) = ∑ j, d i j * z (g j) := by
    have h' := congrFun (hd i).symm ⟨z,hz⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
    exact h'
  have hw (i) : w (f i) = ∑ j, d i j * w (g j) := by
    refine h m g _ _ (ho i) (fun e h' => ?_)
    have hh : ∑ j, (e j - d i j) • u j = 0 := by
      funext z
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      change ∑ j, (e j - d i j) * z.val (g j) = 0
      simp only [sub_mul,Finset.sum_sub_distrib,← ho i z.val z.property,
        ← h' z.val z.property,sub_self]
    exact funext fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu _ hh j)
  have hsum : ∑ j, (∑ i, c i * d i j) • u j = 0 := by
    funext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    change ∑ j, (∑ i, c i * d i j) * z.val (g j) = 0
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum,← ho _ z.val z.property] using
      (show ∑ i, c i * z.val (f i) = 0 from he _ z.property)
  have hh := Fintype.linearIndependent_iff.mp hu _ hsum
  simp_rw [hw,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hh,zero_mul,Finset.sum_const_zero]

end BCHM.NR
end
