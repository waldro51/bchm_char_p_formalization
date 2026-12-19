module

public import BCHM.Session2.TraceCoordinates
public import BCHM.Session2.FoundationsDuality
import StacksFrontier.FieldTheory.FrobeniusDegree
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.Ring.Fin
import Mathlib.RingTheory.Smooth.Field

/-!
# The top coefficient on a polynomial chart

A p-basis of the base, followed by independent affine coordinates,
is a p-basis of the rational function field. Multiplication by the
complementary monomials recovers all the coordinates of a function
from its one top coefficient.
-/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Foundations.Projection Comparison.Frobenius

variable {k L F E : Type u} [Field k] [Field L] [Field F] [Field E]
  {n r s p : ℕ}

def PicksTop (x : Fin n → F) (j : Fin p) (A : F →+ F) : Prop :=
  ∀ α : Fin n → Fin p,
    A (∏ i, x i ^ (α i).val) = if α = (fun _ => j) then 1 else 0

theorem top_of_evaluate {x : Fin n → F} {j : Fin p} {A : F →+ F}
    (h : ∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j)) : PicksTop x j A := by
  have hp : p ≠ 0 := (Nat.zero_lt_of_lt j.isLt).ne'
  intro α
  let c := fun i : Fin n → Fin p => if α = i then (1 : F) else 0
  have he : BCHM.Comparison.Frobenius.evaluate x p c = ∏ i, x i ^ (α i).val := by
    unfold BCHM.Comparison.Frobenius.evaluate
    rw [Finset.sum_eq_single α]
    · simp [c]
    · intro i _ hi
      simp [c,Ne.symm hi,zero_pow hp]
    · simp
  rw [← he,h]

theorem PicksTop.apply_eval {x : Fin n → F} {j : Fin p} {A : F →+ F} (h : PicksTop x j A)
    (rule : ∀ a z, A (a^p*z) = a * A z) (c : (Fin n → Fin p) → F) :
    A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j) := by
  unfold BCHM.Comparison.Frobenius.evaluate
  rw [map_sum,Finset.sum_eq_single (fun _ => j)]
  · rw [rule,h,if_pos rfl,mul_one]
  · intro i _ hi
    rw [rule,h,if_neg hi,mul_zero]
  · simp

private theorem shift [NeZero p] (x : Fin n → F) (c : (Fin n → Fin p) → F)
    (γ : Fin n → Fin p) :
    (∏ l, x l ^ (γ l).val) * BCHM.Comparison.Frobenius.evaluate x p c =
      BCHM.Comparison.Frobenius.evaluate x p (fun i => c (i-γ) * ∏ l, x l ^ (((i l - γ l).val + (γ l).val) / p)) := by
  unfold BCHM.Comparison.Frobenius.evaluate
  rw [← Equiv.sum_comp (Equiv.addRight γ)
    (fun i => (c (i-γ) * ∏ l, x l ^ (((i l - γ l).val + (γ l).val) / p)) ^ p *
      ∏ j, x j ^ (i j).val), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,Pi.add_apply,mul_pow]
  symm
  rw [mul_assoc,mul_left_comm _ (c i ^ p),← Finset.prod_pow,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply congrArg (c i ^ p * ·)
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul,← pow_add,← pow_add,Fin.val_add,Nat.mul_comm,Nat.add_comm
    (p * _),Nat.mod_add_div,Nat.add_comm]

variable [Algebra k L] [PerfectField k] [CharP k p] [CharP L p]
  [Fact p.Prime] [Algebra L F] [CharP F p]

private theorem recover {x : Fin n → F} (hs : Function.Surjective (BCHM.Comparison.Frobenius.evaluate x p))
    {A : F →+ F} {j : Fin p} (hj : j.val+1 = p) (h : PicksTop x j A)
    (rule : ∀ a z, A (a^p*z) = a * A z) {z : F}
    (hz : ∀ u ∈ Algebra.adjoin L (Set.range x), A (u*z) ∈ Algebra.adjoin L (Set.range x)) :
    z ∈ Algebra.adjoin L (Set.range x) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let R := Algebra.adjoin L (Set.range x)
  have hm (α : Fin n → Fin p) : (∏ i, x i ^ (α i).val) ∈ R :=
    Subalgebra.prod_mem _ fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self _)) _
  obtain ⟨c,rfl⟩ := hs z
  have hc (i) : c i ∈ R := by
    let γ : Fin n → Fin p := (fun _ => j) - i
    have he : (fun _ => j) - γ = i := sub_sub_cancel _ _
    have hf (l : Fin n) : ((j - γ l).val + (γ l).val) / p = 0 := by
      have hu := (γ l).isLt
      rw [Fin.coe_sub_iff_le.mpr (show γ l ≤ j from Fin.le_iff_val_le_val.mpr (by omega))]
      exact Nat.div_eq_of_lt (by omega)
    have ha := hz _ (hm γ)
    rw [shift,h.apply_eval rule,he] at ha
    simpa only [hf,pow_zero,Finset.prod_const_one,mul_one] using ha
  exact Subalgebra.sum_mem _ fun i _ => mul_mem (pow_mem (hc i) _) (hm i)

private theorem evaluated {x : Fin n → F} {A : F →+ F} {j : Fin p} (h : PicksTop x j A)
    (rule : ∀ a z, A (a^p*z) = a * A z) (e : Fin n → ℕ) :
    A (∏ i, x i ^ e i) ∈ Algebra.adjoin L (Set.range x) := by
  let q := fun i => e i / p
  let α : Fin n → Fin p := fun i => ⟨e i % p,Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  have he : (∏ i, x i ^ e i) = (∏ i, x i ^ q i)^p * ∏ i, x i ^ (α i).val := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul,← pow_add]
    exact congrArg (x i ^ ·) (by simpa [q,α,Nat.mul_comm,Nat.add_comm] using
      (Nat.mod_add_div (e i) p).symm)
  rw [he,rule,h]
  apply mul_mem
  · exact Subalgebra.prod_mem _ fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self _)) _
  · split
    · exact one_mem _
    · exact zero_mem _

private theorem regular {x : Fin n → F} {b : Fin r → L} (hb : PBasis k b p)
    (hx : ∀ l, ∃ i, x i = algebraMap L F (b l)) {A : F →+ F} {j : Fin p} (h : PicksTop x j A)
    (rule : ∀ a z, A (a^p*z) = a * A z) {z : F} (hz : z ∈ Algebra.adjoin L (Set.range x)) :
    A z ∈ Algebra.adjoin L (Set.range x) := by
  let R := Algebra.adjoin L (Set.range x)
  let Good (y : F) := ∀ e : Fin n → ℕ, A ((∏ i, x i ^ e i)*y) ∈ R
  have good_mul (l : Fin n) (y : F) (hy : Good y) : Good (x l * y) := by
    intro e
    have he : (∏ i, x i ^ e i)*x l = ∏ i, x i ^ (e i + if i = l then 1 else 0) := by
      simp only [pow_add,Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single l (f := fun i => x i ^ (if i = l then 1 else 0 : ℕ))]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [← mul_assoc,he]; exact hy _
  have good_pow (l : Fin n) (d : ℕ) (y : F) (hy : Good y) : Good (x l ^ d * y) := by
    induction d with
    | zero => simpa using hy
    | succ d ih => rw [pow_succ',mul_assoc];exact good_mul l _ ih
  have good_const (a : L) (y : F) (hy : Good y) : Good (algebraMap L F a * y) := by
    have hs : Function.Surjective (BCHM.Comparison.Frobenius.evaluate b p) :=
      (coordinatesOfBasis b hb).2
    obtain ⟨c,rfl⟩ := hs a
    unfold BCHM.Comparison.Frobenius.evaluate
    intro e
    rw [map_sum,Finset.sum_mul,Finset.mul_sum,map_sum]
    refine Subalgebra.sum_mem _ fun α _ => ?_
    have hm (s : Finset (Fin r)) : Good ((∏ l ∈ s, algebraMap L F (b l) ^ (α l).val) * y) := by
      induction s using Finset.induction_on with
      | empty => simpa using hy
      | @insert l s hl ih =>
        obtain ⟨i,hi⟩ := hx l
        rw [Finset.prod_insert hl,← hi,mul_assoc]
        exact good_pow i _ _ ih
    simp only [map_mul (algebraMap L F),map_pow (algebraMap L F),map_prod (algebraMap L F)]
    rw [mul_assoc _ _ y,mul_left_comm _ ((algebraMap L F (c α))^p),rule]
    exact mul_mem (R.algebraMap_mem _) (hm _ e)
  have stable : ∀ y, Good y → Good (z*y) := by
    induction hz using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨l,rfl⟩ := ha; exact good_mul l
    | algebraMap a => exact good_const a
    | add a b _ _ ha hb =>
      intro y hy e
      rw [add_mul,mul_add,map_add]
      exact add_mem (ha _ hy e) (hb _ hy e)
    | mul a b _ _ ha hb =>
      intro y hy
      rw [mul_assoc]
      exact ha _ (hb _ hy)
  have ho : Good 1 := fun e => by rw [mul_one];exact evaluated h rule e
  simpa [R] using stable 1 ho (fun _ => 0)

theorem detects [Algebra k F] {x : Fin n → F} (hxb : PBasis k x p)
    {b : Fin r → L} (hb : PBasis k b p) (hx : ∀ l, ∃ i, x i = algebraMap L F (b l))
    {A : F →+ F} {j : Fin p} (hj : j.val+1 = p) (h : PicksTop x j A)
    (rule : ∀ a z, A (a^p*z) = a * A z) (z : F) :
    z ∈ Algebra.adjoin L (Set.range x) ↔
      ∀ u ∈ Algebra.adjoin L (Set.range x), A (u*z) ∈ Algebra.adjoin L (Set.range x) :=
  ⟨fun hz _ hu => regular hb hx h rule (mul_mem hu hz),
    recover (coordinatesOfBasis x hxb).2 hj h rule⟩

end BCHM.Graphs.Canonical
end
