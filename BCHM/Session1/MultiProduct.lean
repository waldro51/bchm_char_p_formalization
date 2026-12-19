module

public import BCHM.Session1.MultiLimit
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! The multigraded rank is the dimension of a power of a product of linear systems. -/
@[expose] public noncomputable section
open scoped Classical Pointwise
namespace BCHM.Session1.Multi
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {r s : ℕ}

private lemma decompose (x : Fin s → F) {m : ℕ} {z : F} (h : z ∈ Set.range x ^ m) :
    ∃ e : Fin s → ℕ, (∑ j, e j) = m ∧ ∏ j, x j ^ e j = z := by
  induction m generalizing z with
  | zero =>
    rw [pow_zero,Set.mem_one] at h
    exact ⟨fun _ => 0,by simp,by simp [h]⟩
  | succ m ih =>
    rw [pow_succ,Set.mem_mul] at h
    obtain ⟨y,hy,_,⟨i,rfl⟩,rfl⟩ := h
    obtain ⟨e,he,rfl⟩ := ih hy
    refine ⟨fun j => e j + if j = i then 1 else 0,?_,?_⟩
    · simp [Finset.sum_add_distrib,he]
    · simp only [pow_add,Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ h
        simp [h]
      · simp

lemma product_description (x : Fin r → Fin s → F) (d : Fin r → ℕ) :
    (value x '' {e | weight e = d}) = ∏ i, (Set.range (x i))^(d i) := by
  ext z
  constructor
  · rintro ⟨e,he,rfl⟩
    refine Set.finsetProd_mem_finsetProd _ _ _ (fun i _ => ?_)
    rw [← show weight e = d from he,weight,← Finset.prod_pow_eq_pow_sum]
    exact Set.finsetProd_mem_finsetProd _ _ _ fun j _ => Set.pow_mem_pow (Set.mem_range_self j)
  · intro h
    obtain ⟨g,hg,rfl⟩ := (Set.mem_finsetProd _ _ _).mp h
    choose e he hf using fun i => decompose (x i) (hg (Finset.mem_univ i))
    exact ⟨e,funext he, Finset.prod_congr rfl fun i _ => hf i⟩

theorem product_rank (k : Type*) [Field k] [Algebra k F] (x : Fin r → Fin s → F)
    (p : Fin r → ℕ) (m : ℕ) :
    rank k x p m =
      Module.finrank k ((∏ i, (Submodule.span k (Set.range (x i))) ^ p i) ^ m : Submodule k F) := by
  unfold rank
  rw [product_description,← Finset.prod_pow]
  apply congrArg (fun A : Submodule k F => Module.finrank k A)
  rw [← Submodule.prod_span]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.mul_comm m,← Submodule.span_pow,pow_mul]

end BCHM.Session1.Multi
end
