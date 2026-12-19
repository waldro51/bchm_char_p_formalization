module
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open scoped Classical
open Finset
universe u
namespace BCHM.BPF.Patch
section
variable {A B : Type u} [CommRing A] [CommRing B]

def geo (n : ℕ) (x : A) : A := ∑ i ∈ range (n+1), x ^ i

theorem geo_zero (n : ℕ) : geo n (0 : A) = 1 := by
  rw [geo,geom_sum_succ,zero_mul,zero_add]

@[simp] theorem map_geo (f : A →+* B) (n : ℕ) (x : A) : f (geo n x) = geo n (f x) := by
  simp [geo,map_sum,map_pow]

theorem geo_succ (n : ℕ) (x : A) : geo (n+1) x = x * geo n x + 1 :=
  geom_sum_succ

theorem geo_difference (n : ℕ) (x y : A) :
    ∃ a, geo n x - geo n y = (x-y)*a := by
  induction n with
  | zero => exact ⟨0,by simp [geo]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨geo n x+y*a,by rw [geo_succ,geo_succ]; linear_combination y * ha⟩

theorem simple_zero (f : A →+* B) {x y : A} (hx : f x = 0) (hy : f y = 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ a, geo n x - geo n y = (x-y)*a ∧ f a = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨a,ha⟩ := geo_difference m x y
  exact ⟨geo m x+y*a,by rw [geo_succ,geo_succ]; linear_combination y * ha,
    by simp [hx,hy,geo_zero]⟩

/-- The degree-balanced ratio has simple first variation at a common
zero, over a field of any characteristic. -/
theorem geo_separates [IsDomain A] [Nontrivial B] (f : A →+* B) {x y : A}
    (hx : f x = 0) (hy : f y = 0) {n : ℕ} (hn : 0 < n)
    (he : geo n x ^ 2 * geo (2*n) y = geo n y ^ 2 * geo (2*n) x) : x = y := by
  obtain ⟨a,ha,ha'⟩ := simple_zero f hx hy hn
  obtain ⟨b,hb,hb'⟩ := simple_zero f hx hy (mul_pos (by decide : 0 < 2) hn)
  let c := a * (geo n x + geo n y) * geo (2*n) y - geo n y ^ 2 * b
  have hc : f c = 1 := by
    simp only [c,map_sub,map_mul,map_pow,map_add,map_geo,ha',hb',hx,hy,geo_zero]
    ring
  have hc' : c ≠ 0 := fun h => one_ne_zero (hc.symm.trans (by rw [h,map_zero]))
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-y)*c = 0 from ?_)).resolve_right hc'
  unfold c
  linear_combination he - ((geo n x + geo n y) * geo (2*n) y)*ha + geo n y^2*hb

end

section
variable {K : Type u} [Field K]

/-- All selected partial sums are nonzero on one arithmetic progression. -/
theorem geo_period (x : K) : ∃ d : ℕ, 0 < d ∧ ∀ n, d ∣ n → geo n x ≠ 0 := by
  by_cases hx : x = 1
  · subst x
    by_cases h : ∃ d : ℕ, 0 < d ∧ (d : K) = 0
    · obtain ⟨d,hd,hzero⟩ := h
      exact ⟨d,hd,by rintro _ ⟨m,rfl⟩; simp [geo,hzero]⟩
    · exact ⟨1,one_pos,fun n _ hn => h ⟨n+1,Nat.succ_pos _,by simpa [geo] using hn⟩⟩
  have htest (n : ℕ) (h : geo n x = 0) : x^(n+1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,show ∑ i ∈ range (n+1), x^i = 0 from h,zero_mul]
  by_cases h : ∃ d : ℕ, 0 < d ∧ x^d = 1
  · obtain ⟨d,hd,he⟩ := h
    refine ⟨d,hd,?_⟩
    rintro _ ⟨m,rfl⟩ hu
    exact hx (by simpa only [pow_succ,pow_mul,he,one_pow,one_mul] using htest (d*m) hu)
  · exact ⟨1,one_pos,fun n _ hn => h ⟨n+1,Nat.succ_pos _,htest n hn⟩⟩

theorem geo_inv (x : K) (hx : x ≠ 0) (n : ℕ) :
    x ^ n * geo n x⁻¹ = geo n x := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo_succ, pow_succ,mul_add,← mul_assoc,mul_assoc _ x x⁻¹,
      mul_inv_cancel₀ hx,mul_one,ih,mul_one]
    simpa only [geo,add_comm,pow_succ] using
      (sum_range_succ (fun i => x ^ i) (n+1)).symm

end
end BCHM.BPF.Patch
end
