module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! A rational function in one variable has the same value as a
polynomial in any fixed nonconstant parameter, somewhere outside any
prescribed finite set. We use only integer coefficients, so the test
also works over finite ground fields. -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
universe u
namespace BCHM.Comparison.PencilRoots
variable {L : Type u} [Field L]

def test (d l n : ℕ) (x : L) : L := (x * (x^d-1))^l * x^n

private theorem exponents {x : L} (hx : x ≠ 0)
    (h : ¬ ∃ n : ℕ, 0 < n ∧ x^n = 1) : Function.Injective (fun n : ℕ => x^n) := by
  have ht (a b : ℕ) (ha : a < b) (he : x^a = x^b) : False := by
    apply h
    refine ⟨b-a,by omega,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero a hx)
    rw [← pow_add,Nat.add_sub_of_le ha.le,mul_one,he]
  intro a b he
  rcases lt_trichotomy a b with h'|h'|h'
  · exact False.elim (ht a b h' he)
  · exact h'
  · exact False.elim (ht b a h' he.symm)

private theorem isolate (S : Finset L) (u : L[X]) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ S, u.eval x * ((u.eval x)^d-1) ≠ 0 →
      Function.Injective (fun n : ℕ => (u.eval x)^n) := by
  have one (x : L) : ∃ d : ℕ, 0 < d ∧
      ((∃ m : ℕ, 0 < m ∧ (u.eval x)^m = 1) → (u.eval x)^d = 1) := by
    by_cases h : ∃ m : ℕ, 0 < m ∧ (u.eval x)^m = 1
    · obtain ⟨n,hn,h'⟩ := h
      exact ⟨n,hn,fun _ => h'⟩
    exact ⟨1,one_pos,fun ht => False.elim (h ht)⟩
  choose d hd he using one
  refine ⟨∏ x ∈ S, d x,Finset.prod_pos fun x _ => hd x,fun x hx h => ?_⟩
  refine exponents (left_ne_zero_of_mul h) (fun e => h ?_)
  obtain ⟨l,hl⟩ := Finset.dvd_prod_of_mem d hx
  rw [hl,pow_mul,he x e,one_pow,sub_self,mul_zero]

private theorem normalized {a b t : L[X]} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0)
    (l : ℕ) (hl : a.natDegree < l) :
    ∃ A B : L[X], B ≠ 0 ∧ A * (b * t^l) = a * B ∧
      (∀ x, B.eval x = 0 → A.eval x ≠ 0) ∧ (∀ x, t.eval x = 0 → A.eval x ≠ 0) := by
  let z : RatFunc L := algebraMap L[X] (RatFunc L) a / algebraMap L[X] (RatFunc L) (b*t^l)
  have he : z.num * (b*t^l) = a * z.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (mul_ne_zero hb (pow_ne_zero l ht))).mpr rfl
  have hcop := RatFunc.isCoprime_num_denom z
  refine ⟨z.num,z.denom,RatFunc.denom_ne_zero z,he,?_,?_⟩
  · intro x hx h
    obtain ⟨p,q,hpq⟩ := hcop
    have h' := congrArg (eval x) hpq
    simp [hx,h] at h'
  intro x hx h
  have hd : Polynomial.X-Polynomial.C x ∣ z.num := dvd_iff_isRoot.mpr h
  have hu : Polynomial.X-Polynomial.C x ∣ t := dvd_iff_isRoot.mpr hx
  have hv : IsCoprime ((Polynomial.X-Polynomial.C x)^l) z.denom :=
    (hcop.of_isCoprime_of_dvd_left hd).pow_left
  have h' : (Polynomial.X-Polynomial.C x)^l ∣ a := by
    apply hv.dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu _) _) _
  have hm := natDegree_le_of_dvd h' ha
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hm
  exact hl.not_ge hm

theorem witness [IsAlgClosed L] (S : Finset L) (u a b : L[X])
    (hu : 0 < u.natDegree) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (d l n : ℕ) (x : L), x ∉ S ∧ 0 < d ∧ a.natDegree < l ∧ a.eval x = b.eval x * test d l n (u.eval x) := by
  obtain ⟨d,hd,hseparate⟩ := isolate S u
  let t := u * (u^d-1)
  have h0 : u ≠ 0 := fun h => by simp [h] at hu
  have h1 : u^d ≠ 1 := by
    intro h
    have h' : 0 < (u^d).natDegree := by rw [natDegree_pow];exact Nat.mul_pos hd hu
    simp [h] at h'
  let l := a.natDegree+1
  obtain ⟨A,B,hB,he,hcop,ht⟩ := normalized ha hb (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    l (Nat.lt_succ_self _)
  have one (x : S) : ∃ m : ℕ, ∀ n > m, A.eval x.val ≠ B.eval x.val * t.eval x.val * (u.eval x.val)^n := by
    by_cases hh : ∃ m : ℕ, 0 < m ∧ A.eval x.val = B.eval x.val * t.eval x.val * (u.eval x.val)^m
    case neg => exact ⟨0,fun n hn he => hh ⟨n,hn,he⟩⟩
    obtain ⟨m,hm,h⟩ := hh
    have hb' : B.eval x.val ≠ 0 := fun e => hcop _ e (by rw [h,e,zero_mul,zero_mul])
    refine ⟨m,fun n hn e => ?_⟩
    have hsep := hseparate x x.property
    by_cases ht' : u.eval x.val * ((u.eval x.val)^d - 1) = 0
    · have hx' : t.eval x.val = 0 := by simpa [t] using ht'
      exact ht _ hx' (by rw [h,hx',mul_zero,zero_mul])
    have htx : t.eval x.val ≠ 0 := by simpa [t] using ht'
    exact hn.ne (hsep ht' (mul_left_cancel₀ (mul_ne_zero hb' htx) (h.symm.trans e)))
  choose m hm using one
  let n := max (Finset.univ.sup m) A.natDegree + 1
  have hn : A.natDegree < n := Nat.lt_succ_of_le (le_max_right _ _)
  have hl : A.natDegree < (B*t*u^n).natDegree := by
    rw [natDegree_mul (mul_ne_zero hB (mul_ne_zero h0 (sub_ne_zero.mpr h1))) (pow_ne_zero n h0),natDegree_pow]
    exact hn.trans_le ((Nat.le_mul_of_pos_right _ hu).trans (Nat.le_add_left _ _))
  have hdeg : 0 < (A-B*t*u^n).natDegree := by
    rw [natDegree_sub_eq_right_of_natDegree_lt hl]
    exact (Nat.zero_le _).trans_lt hl
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (A-B*t*u^n)
    (fun heq => hdeg.ne' (natDegree_eq_zero_iff_degree_le_zero.mpr heq.le))
  rw [IsRoot,eval_sub,sub_eq_zero,eval_mul,eval_mul,eval_pow] at hx
  have hx' : B.eval x ≠ 0 := fun e => hcop _ e (by rw [hx,e,zero_mul,zero_mul])
  refine ⟨d,l+1,n,x,fun h => hm ⟨x,h⟩ n ?_ hx,hd, Nat.lt_succ_of_lt (Nat.lt_succ_self _),?_⟩
  · exact Nat.lt_succ_of_le ((Finset.le_sup (Finset.mem_univ _)).trans (le_max_left _ _))
  apply mul_left_cancel₀ hx'
  have eq := congrArg (eval x) he
  simp only [eval_mul,eval_pow,t,eval_sub,eval_one,hx] at eq
  unfold test
  rw [pow_succ,mul_comm _ (a.eval x),← eq]
  ring

end BCHM.Comparison.PencilRoots
end
end
