module

public import BCHM.Session1.PositiveGrid
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Fin.Tuple.Basic

/-! Positivity of the *difference* of two multigraded Hilbert forms. Enlarge
the first space after multiplying it by a common nonzero field element.
Putting the additional generators first in lexicographic order preserves
every old standard monomial. The difference is counted by the new patterns. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Topology
namespace BCHM.Bounded.Comparison
open BCHM.Session1.Multi
variable {k F : Type*} [Field k] [Field F] [Algebra k F] {r s n : ℕ}

private lemma zero_earlier {a : ℕ} {e f : Exponents (r+1) s}
    (he : ∀ j : Fin s, j.val < a → e 0 j = 0) (h : key f < key e) :
    ∀ j : Fin s, j.val < a → f 0 j = 0 := by
  obtain ⟨i,hi,hlt⟩ := h
  by_cases h0 : i = 0
  · subst i
    obtain ⟨u,hu,hl⟩ := hlt
    change f 0 u < e 0 u at hl
    have ha : a ≤ u.val := le_of_not_gt fun h => Nat.not_lt_zero _ (he u h ▸ hl)
    intro j hj
    exact (hu j (show j < u from hj.trans_le ha)).trans (he j hj)
  have heq : f 0 = e 0 := congrArg ofLex (hi 0 (Fin.pos_iff_ne_zero.mpr h0))
  rwa [heq]

private lemma bad_of_bad {x y : Fin (r+1) → Fin s → F} {a : ℕ} {z : F}
    (hz : z ≠ 0) (hx : ∀ j : Fin s, j.val < a → x 0 j = 0)
    (hy : ∀ j : Fin s, a ≤ j.val → y 0 j = z * x 0 j)
    (ht : ∀ i : Fin r, y i.succ = x i.succ)
    (e : Exponents (r+1) s) (h : bad k y e) : bad k x e := by
  have mul (f : Exponents (r+1) s) (hf : ∀ j : Fin s, j.val < a → f 0 j = 0) :
      value y f = z ^ weight f 0 * value x f := by
    unfold value
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ (f := fun i => ∏ j, x i j ^ f i j)]
    simp only [ht,← mul_assoc]
    congr 1
    rw [weight,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rcases lt_or_ge j.val a with h|h
    · simp [hf _ h]
    rw [hy _ h,mul_pow]
  by_cases h0 : ∀ j : Fin s, j.val < a → e 0 j = 0
  · let b := z ^ weight e 0
    have hb : b ≠ 0 := pow_ne_zero _ hz
    suffices hh : b⁻¹ * value y e ∈ Submodule.span k (earlier x e) by
      rw [mul e h0, inv_mul_cancel_left₀ hb] at hh
      exact hh
    unfold bad at h
    generalize value y e = v at h ⊢
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨f,hw,hlt,rfl⟩ := hv
      rw [mul f (zero_earlier h0 hlt),hw,inv_mul_cancel_left₀ hb]
      exact Submodule.subset_span ⟨f,hw,hlt,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  push Not at h0
  obtain ⟨j,hj,he⟩ := h0
  unfold bad value
  rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (r+1)))
    (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hx j hj,zero_pow he]))]
  exact zero_mem _

theorem positive_difference (k : Type*) [Field k] [Algebra k F]
    (x y : Fin r → Fin s → F) (h : ∀ e, bad k y e → bad k x e)
    (u v : (Fin r → ℕ) → ℝ)
    (hu : ∀ p, (∀ i, 0 < p i) → Tendsto
      (fun m : ℕ => (rank k x p m : ℝ) / (m : ℝ)^n) atTop (𝓝 (u p)))
    (hv : ∀ p, (∀ i, 0 < p i) → Tendsto
      (fun m : ℕ => (rank k y p m : ℝ) / (m : ℝ)^n) atTop (𝓝 (v p))) :
    Positive n (fun p => v p - u p) := by
  obtain ⟨M,hM⟩ := bounded_test k x
  obtain ⟨L,hL⟩ := bounded_test k y
  let N := max M L
  have aux (w : Fin r → Fin s → F) (l : ℕ) (hl : l ≤ N)
      (ht : ∀ e, bad k w e ↔ bad k w (base (trim l e))) :
      ∀ e, bad k w e ↔ bad k w (base (trim N e)) := by
    intro e
    exact ⟨fun he => bad_mono k w ((ht e).mp he) (fun i j => min_le_min_left _ hl),
      fun he => bad_mono k w he (fun i j => min_le_left _ _)⟩
  let p : Valid k y N → Prop := fun a => ¬ bad k x (base a.val)
  let E : {a // p a} ≃ Valid k x N :=
    ⟨fun a => ⟨a.val.val,a.property⟩, fun a => ⟨⟨a.val,mt (h _) a.property⟩,a.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  let term (a : Pattern r s N) (q : Fin r → ℕ) := coeff n a * mon (powers a) q
  refine (Positive.sum (fun a : {a // ¬p a} => term a.val.val)
    (fun a => term_positive _)).congr ?_
  intro q hq
  have hs := Fintype.sum_subtype_add_sum_subtype p (fun a => term a.val q)
  have hd := E.sum_comp (fun a => term a.val q)
  change (∑ a : {a // p a}, term a.val.val q) = _ at hd
  rw [hd] at hs
  rw [leading (aux x M (le_max_left _ _) hM) hq (hu q hq),
    leading (aux y L (le_max_right _ _) hL) hq (hv q hq)]
  exact sub_eq_iff_eq_add.mpr (hs.symm.trans (add_comm _ _))

private lemma padding (A : Fin r → Submodule k F) (ha : ∀ i, (A i).FG) :
    ∃ (s : ℕ) (x : Fin r → Fin s → F), ∀ i, Submodule.span k (Set.range (x i)) = A i := by
  choose t y hy using fun i => Submodule.fg_iff_exists_fin_generating_family.mp (ha i)
  let s := Finset.univ.sup t
  let x (i : Fin r) (j : Fin s) := if h : j.val < t i then y i ⟨j.val,h⟩ else 0
  refine ⟨s,x,fun i => ?_⟩
  rw [← hy]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    unfold x
    split
    · exact Submodule.subset_span (Set.mem_range_self _)
    · exact zero_mem _
  · refine Submodule.span_mono ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j.val, j.isLt.trans_le (Finset.le_sup (f := t) (Finset.mem_univ i))⟩,
      dite_eq_left j.isLt⟩

theorem positive_product_difference
    (A B : Fin (r+1) → Submodule k F) (ha : ∀ i, (A i).FG) (hb : (B 0).FG)
    (ht : ∀ i : Fin r, B i.succ = A i.succ)
    {z : F} (hz : z ≠ 0) (hm : ∀ w ∈ A 0, z * w ∈ B 0)
    (u v : (Fin (r+1) → ℕ) → ℝ)
    (hu : ∀ p, (∀ i, 0 < p i) → Tendsto
      (fun m : ℕ => (Module.finrank k ((∏ i, A i ^ p i) ^ m : Submodule k F) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 (u p)))
    (hv : ∀ p, (∀ i, 0 < p i) → Tendsto
      (fun m : ℕ => (Module.finrank k ((∏ i, B i ^ p i) ^ m : Submodule k F) : ℝ) / (m : ℝ)^n)
      atTop (𝓝 (v p))) :
    Positive n (fun p => v p - u p) := by
  obtain ⟨s,f,hf⟩ := padding A ha
  obtain ⟨a,g,hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hb
  let x (i : Fin (r+1)) := Fin.append (fun _ : Fin a => (0 : F)) (f i)
  let y := Function.update x 0 (Fin.append g (fun j => z * f 0 j))
  have hx (i) : Submodule.span k (Set.range (x i)) = A i := by
    rw [← hf]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      induction j using Fin.addCases with
      | left j => simp [x]
      | right j => simpa only [x,Fin.append_right] using
          (Submodule.subset_span (R := k) (Set.mem_range_self j) :
            f i j ∈ Submodule.span k (Set.range (f i)))
    · apply Submodule.span_mono
      rintro _ ⟨j,rfl⟩
      exact ⟨j.natAdd a,Fin.append_right ..⟩
  have hy (i) : Submodule.span k (Set.range (y i)) = B i := by
    induction i using Fin.cases with
    | succ i => simp only [ht,y,Function.update_of_ne (Fin.succ_ne_zero i),hx]
    | zero =>
      simp only [y, Function.update_self]
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨j,rfl⟩
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left,← hg]
          exact Submodule.subset_span (Set.mem_range_self _)
        | right j =>
          rw [Fin.append_right]
          apply hm
          rw [← hf]
          exact Submodule.subset_span (Set.mem_range_self _)
      · rw [← hg]
        apply Submodule.span_mono
        rintro _ ⟨j,rfl⟩
        exact ⟨j.castAdd s,Fin.append_left ..⟩
  apply positive_difference k x y _ u v
  · intro p hp
    refine (hu p hp).congr' ?_
    filter_upwards with m
    have he : (∏ i, A i ^ p i) = ∏ i, (Submodule.span k (Set.range (x i))) ^ p i :=
      Finset.prod_congr rfl fun i _ => congrArg (· ^ p i) (hx i).symm
    rw [product_rank,he]
  · intro p hp
    refine (hv p hp).congr' ?_
    filter_upwards with m
    have he : (∏ i, B i ^ p i) = ∏ i, (Submodule.span k (Set.range (y i))) ^ p i :=
      Finset.prod_congr rfl fun i _ => congrArg (· ^ p i) (hy i).symm
    rw [product_rank,he]
  · apply bad_of_bad (a := a) hz
    · intro j hj
      rw [show j = Fin.castAdd s (⟨j.val,hj⟩ : Fin a) from Fin.ext rfl]
      exact Fin.append_left ..
    · intro j hj
      induction j using Fin.addCases with
      | left i => exact (Nat.not_le_of_lt i.isLt hj).elim
      | right i => simp [x,y]
    · intro i
      exact Function.update_of_ne (Fin.succ_ne_zero i) _ _

end BCHM.Bounded.Comparison
end
