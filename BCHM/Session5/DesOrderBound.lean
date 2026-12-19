module

public import BCHM.Divisors
public import BCHM.Session5.DesGrowth
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A linear upper bound on vanishing orders in spaces of products.
If a degree m expression vanishes to order N, its powers less than N,
multiplied by the first N powers of a uniformizer, have distinct orders.
The preceding growth bound limits their number. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k L : Type u} [Field k] [Field L] {X : Variety k} [Algebra L X.F]

lemma powersMono (V : Submodule L X.F) (h : 1 ∈ V) {i j : ℕ} (he : i ≤ j) :
    V^i ≤ V^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add]
  intro x hx
  simpa only [one_pow,mul_one] using Submodule.mul_mem_mul hx (Submodule.pow_mem_pow _ h m)

private lemma ord_gt_sum (hx : IsNormal X.S) (Q : Prime X) (h : ℤ)
    {ι : Type} (s : Finset ι) (z : ι → X.F)
    (hb : ∀ i ∈ s, z i ≠ 0 → h < ord Q (z i))
    (hne : ∑ i ∈ s, z i ≠ 0) : h < ord Q (∑ i ∈ s, z i) := by
  have := primeStalkDVR hx Q
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at hne ⊢
    have h₁ := hb i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    by_cases hz : z i = 0
    · rw [hz,zero_add] at hne ⊢
      exact h₂ hne
    by_cases ht : ∑ j ∈ t, z j = 0
    · rw [ht,add_zero]
      exact h₁ hz
    exact lt_of_lt_of_le (lt_min (h₁ hz) (h₂ ht)) (Scheme.ord_add (x := Q.val) hne)

private lemma independentByOrder (hx : IsNormal X.S) (Q : Prime X)
    (hL : ∀ a : L, a ≠ 0 → ord Q (algebraMap L X.F a) = 0)
    {ι : Type} [Fintype ι] (z : ι → X.F) (hz : ∀ i, z i ≠ 0)
    (h : Function.Injective fun i => ord Q (z i)) : LinearIndependent L z := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter fun j => c j ≠ 0
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun i => ord Q (z i))
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have h0 := (Finset.mem_filter.mp hj).2
  have he : ∑ l ∈ Finset.univ.erase j, c l • z l = -(c j • z j) :=
    eq_neg_iff_add_eq_zero.mpr ((Finset.sum_erase_add _ _ (Finset.mem_univ j)).trans hc)
  have hord (l) (hl : c l ≠ 0) : ord Q (c l • z l) = ord Q (z l) := by
    unfold ord at *
    rw [Algebra.smul_def,Scheme.ord_mul ((map_ne_zero _).mpr hl) (hz l),hL _ hl,zero_add]
  have hn : ∑ l ∈ Finset.univ.erase j, c l • z l ≠ 0 := by
    rw [he,neg_ne_zero]
    exact smul_ne_zero h0 (hz j)
  have hh := ord_gt_sum hx Q (ord Q (z j)) _ (fun l => c l • z l) (by
    intro l hl hm
    have hne : c l ≠ 0 := by rintro e; exact hm (by rw [e,zero_smul])
    rw [hord l hne]
    exact lt_of_le_of_ne (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩))
      (fun e => (Finset.mem_erase.mp hl).1 (h e).symm)) hn
  specialize hord j h0
  unfold ord at hh hord
  rw [he,Scheme.ord_neg,hord] at hh
  exact lt_irrefl _ hh

lemma boundedPolynomialOrder (hx : IsNormal X.S) (Q : Prime X)
    (hL : ∀ a : L, a ≠ 0 → ord Q (algebraMap L X.F a) = 0)
    (hd : Algebra.trdeg L X.F ≤ 1)
    {S : Set X.F} (hs : S.Finite) (h₁ : 1 ∈ S) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ z : X.F, z ≠ 0 → z ∈ (Submodule.span L S)^m →
      ord Q z ≤ (C : ℤ) * (m+1) := by
  have := primeStalkDVR hx Q
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk Q.val)
  let t := algebraMap (X.S.presheaf.stalk Q.val) X.S.functionField p
  have ht : Scheme.ord t Q.val = 1 := Scheme.ord_algebraMap_irreducible hp
  have ht0 : t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hp.ne_zero
  let V := Submodule.span L (insert t S)
  obtain ⟨C,hC⟩ := polynomialGrowth (hs.insert t) hd
  refine ⟨2*C, fun m z hz hm => ?_⟩
  by_cases hpos : 0 < ord Q z
  · let N := (ord Q z).toNat
    have hN : (N : ℤ) = ord Q z := Int.toNat_of_nonneg hpos.le
    have hN' : 0 < N := by omega
    let w := fun i : Fin N × Fin N => z ^ i.1.val * t ^ i.2.val
    have hw (i) : w i ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ ht0)
    have hw' (i : Fin N × Fin N) : ord Q (w i) = ((i.1.val*N+i.2.val : ℕ) : ℤ) := by
      simp only [w,ord,Scheme.ord_mul (pow_ne_zero _ hz) (pow_ne_zero _ ht0),
        Scheme.ord_pow,ht,mul_one,Nat.cast_add,Nat.cast_mul,hN]
    have hi : Function.Injective (fun i => ord Q (w i)) := by
      intro i j he
      simp only [hw',Int.natCast_inj] at he
      have hle (a b : Fin N × Fin N) (he' : a.1.val*N+a.2.val = b.1.val*N+b.2.val) :
          a.1.val ≤ b.1.val := by
        by_contra! hn
        have := Nat.mul_le_mul_right N hn
        rw [Nat.succ_mul] at this
        omega
      have h := le_antisymm (hle i j he) (hle j i he.symm)
      rw [h] at he
      exact Prod.ext (Fin.ext h) (Fin.ext (Nat.add_left_cancel he))
    have hv : 1 ∈ V := Submodule.subset_span (Set.mem_insert_of_mem _ h₁)
    have hv' : z ∈ V^m := by
      rw [Submodule.span_pow] at hm
      rw [show V = Submodule.span L (insert t S) from rfl,Submodule.span_pow]
      exact Submodule.span_mono (Set.pow_subset_pow_left (Set.subset_insert _ _)) hm
    have hb := hC ((m+1)*N) _ w (independentByOrder hx Q hL w hw hi) (by
      intro i
      have hle : m*i.1.val+i.2.val ≤ (m+1)*N := by
        rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left m i.1.isLt.le) i.2.isLt.le
      apply powersMono V hv hle
      rw [pow_add,pow_mul]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ hv' i.1.val)
        (Submodule.pow_mem_pow _ (show t ∈ V from Submodule.subset_span (Set.mem_insert _ _)) _))
    rw [Fintype.card_prod,Fintype.card_fin] at hb
    have he : N ≤ 2*C*(m+1) := by
      apply Nat.le_of_mul_le_mul_right _ hN'
      calc
        _ ≤ C * ((m+1)*N + 1) := hb
        _ ≤ C * ((m+1)*N + (m+1)*N) := Nat.mul_le_mul_left _
          (Nat.add_le_add_left (Nat.mul_pos (Nat.succ_pos _) hN') _)
        _ = _ := by ring
    rw [← hN]
    exact_mod_cast he
  exact (not_lt.mp hpos).trans (by positivity)

end BCHM.NV
