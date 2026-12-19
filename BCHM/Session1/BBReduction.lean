module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Reduction of ideals using the valuation criterion. -/

@[expose] public noncomputable section
open scoped Classical Pointwise
universe u
namespace BCHM.BB
variable {R : Type u} [CommRing R] {F : Type u} [Field F] [Algebra R F] {h N : ℕ}

section

open Submodule
variable {W V V' Z : Submodule R F} {m n r : ℕ}

private theorem timesPower (h : V ^ (m+1) ≤ W ^ m * Z)
    (hV : V ≤ W) (hV' : V' ≤ W) (hr : m+1 ≤ r) (hn : r ≤ n+1) :
    V ^ r * V' ^ (n+1-r) ≤ W ^ n * Z := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
  let b := n+1-(m+1+a)
  have ha := pow_le_pow_left' hV a
  have hb := pow_le_pow_left' hV' b
  have he : m + a + b = n := by unfold b; omega
  rw [pow_add]
  refine le_trans (mul_le_mul' (mul_le_mul' h ha) hb) ?_
  rw [mul_right_comm (W ^ m) Z,mul_right_comm _ Z,← pow_add,← pow_add,he]

private theorem supPower (h : V ^ (m+1) ≤ W ^ m * Z) (h' : V' ^ (n+1) ≤ W ^ n * Z)
    (hV : V ≤ W) (hV' : V' ≤ W) :
    (V ⊔ V') ^ (m+n+1) ≤ W ^ (m+n) * Z := by
  have hterm (i : ℕ) (hi : i ≤ m+n+1) :
      V ^ i * V' ^ (m+n+1-i) ≤ W ^ (m+n) * Z := by
    by_cases he : m+1 ≤ i
    · exact timesPower h hV hV' he hi
    rw [mul_comm]
    simpa only [Nat.sub_sub_self hi] using timesPower (n := m+n) (r := m+n+1-i)
      h' hV' hV (by omega) (by omega)
  rw [← Submodule.add_eq_sup, add_pow]
  have hcoef {A B : Submodule R F} (h : A ≤ B) (d : ℕ) : A * d ≤ B := by
    induction d with
    | zero => simpa using (bot_le : (⊥ : Submodule R F) ≤ B)
    | succ d ih =>
      rw [Nat.cast_succ,mul_add,mul_one,Submodule.add_eq_sup]
      exact sup_le ih h
  generalize hs : Finset.range (m+n+1+1) = S
  have hS (i) (hi : i ∈ S) : i ≤ m+n+1 := by rw [← hs] at hi; exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  clear hs
  induction S using Finset.induction_on with
  | empty => simpa using (bot_le : (⊥ : Submodule R F) ≤ W ^ (m+n) * Z)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Submodule.add_eq_sup]
    exact sup_le (hcoef (hterm i (hS i (Finset.mem_insert_self _ _))) _)
      (ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)))

theorem powers (u : Fin h → F) (hu : W = span R (Set.range u))
    (hb : ∀ j, ∃ m : ℕ, u j ^ (m+1) ∈ W ^ m * Z) :
    ∃ m : ℕ, W ^ (m+1) ≤ W ^ m * Z := by
  have hp (s : Finset (Fin h)) :
      ∃ m : ℕ, (span R (u '' (s : Set (Fin h)))) ^ (m+1) ≤ W ^ m * Z := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0,?_⟩
      simp
    | @insert j s _ ih =>
      obtain ⟨m,hm⟩ := hb j
      obtain ⟨n,hn⟩ := ih
      have hm' : (span R {u j}) ^ (m+1) ≤ W ^ m * Z := by
        rw [span_pow, Set.singleton_pow, span_singleton_le_iff_mem]
        exact hm
      rw [Finset.coe_insert, Set.image_insert_eq, span_insert]
      refine ⟨m+n,supPower hm' hn ?_ ?_⟩
      · rw [hu,span_singleton_le_iff_mem]
        exact subset_span (Set.mem_range_self j)
      · rw [hu]; exact span_mono (Set.image_subset_range _ _)
  simpa only [Finset.coe_univ, Set.image_univ, ← hu] using hp Finset.univ

private theorem homogeneousClear {u : F} (hu : u ∈ W) (hz : u ≠ 0) (z : F)
    (hy : z ∈ Algebra.adjoin R ((· / u) '' (W : Set F))) :
    ∃ m : ℕ, z * u^m ∈ W ^ m := by
  induction hy using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨b,hb,rfl⟩ := ha
    exact ⟨1,by simpa [div_mul_cancel₀ _ hz] using hb⟩
  | algebraMap a =>
    refine ⟨0,?_⟩
    rw [pow_zero,pow_zero,mul_one]
    exact Submodule.algebraMap_mem a
  | add x y hx hy h h' =>
    obtain ⟨m,hm⟩ := h
    obtain ⟨n,hn⟩ := h'
    refine ⟨m+n,?_⟩
    rw [add_mul,pow_add,pow_add,← mul_assoc,← mul_assoc, mul_right_comm y]
    exact add_mem (mul_mem_mul hm (W.pow_mem_pow hu n))
      (by rw [mul_comm _ (W ^ n)]; exact mul_mem_mul hn (W.pow_mem_pow hu m))
  | mul x y hx hy h h' =>
    obtain ⟨m,hm⟩ := h
    obtain ⟨n,hn⟩ := h'
    refine ⟨m+n,?_⟩
    rw [pow_add,pow_add,mul_mul_mul_comm]
    exact mul_mem_mul hm hn

theorem powerOfSpan {u : F} (hu : u ∈ W) (hz : u ≠ 0)
    (x : Fin N → F)
    (hZ : Z = span R (Set.range x))
    (A : Subalgebra R F) (hA : A = Algebra.adjoin R ((· / u) '' (W : Set F)))
    (α : Fin N → A.toSubring) (hα : ∀ i, (α i).val = x i/u)
    (hs : (1 : A.toSubring) ∈ Ideal.span (Set.range α)) :
    ∃ m : ℕ, u^(m+1) ∈ W^m * Z := by
  suffices h : ∀ z ∈ Ideal.span (Set.range α), ∃ m : ℕ, z.val * u^(m+1) ∈ W^m * Z by
    simpa using h 1 hs
  intro z hz'
  induction hz' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    refine ⟨0,?_⟩
    rw [hα,pow_one,pow_zero,one_mul,div_mul_cancel₀ _ hz,hZ]
    exact subset_span (Set.mem_range_self i)
  | zero => exact ⟨0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    refine ⟨m+n,?_⟩
    change (a.val + b.val) * _ ∈ _
    rw [add_mul]
    apply add_mem
    · rw [show m+n+1=m+1+n by omega,pow_add,pow_add,← mul_assoc,mul_right_comm (W ^ m)]
      exact mul_mem_mul hm (W.pow_mem_pow hu n)
    · rw [add_comm m, show n+m+1=n+1+m by omega, pow_add,pow_add,← mul_assoc,mul_right_comm (W ^ n)]
      exact mul_mem_mul hn (W.pow_mem_pow hu m)
  | smul c a _ ha =>
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := homogeneousClear hu hz c.val (hA ▸ (show c.val ∈ A from c.property))
    refine ⟨n+m,?_⟩
    change c.val * a.val * _ ∈ _
    rw [add_assoc,pow_add,pow_add,mul_mul_mul_comm,mul_assoc (W ^ n)]
    exact mul_mem_mul hn hm

end

open Submodule
theorem valuationReduction (W Z : Submodule R F) (hw : W.FG) (hz : Z.FG) (hle : Z ≤ W)
    (hv : ∀ V : ValuationSubring F, (∀ r : R, algebraMap R F r ∈ V) →
      ∀ u ∈ W, ∃ t ∈ Z, t ≠ 0 ∧ u/t ∈ V) :
    ∃ n : ℕ, W^(n+1) = W^n * Z := by
  obtain ⟨m,a,ha⟩ := fg_iff_exists_fin_generating_family.mp hw
  obtain ⟨l,b,hb⟩ := fg_iff_exists_fin_generating_family.mp hz
  suffices h : ∃ n : ℕ, W^(n+1) ≤ W^n * Z by
    obtain ⟨n,hn⟩ := h
    exact ⟨n, le_antisymm hn (by rw [pow_succ]; exact mul_le_mul' le_rfl hle)⟩
  apply powers a ha.symm
  intro i
  let u := a i
  have hu : u ∈ W := ha ▸ subset_span (Set.mem_range_self i)
  by_cases h0 : u = 0
  · exact ⟨0,by rw [pow_one,show a i = 0 from h0]; exact zero_mem _⟩
  let A := Algebra.adjoin R ((· / u) '' (W : Set F))
  let α : Fin l → A.toSubring := fun j =>
    ⟨b j/u,Algebra.subset_adjoin ⟨b j,hle (hb ▸ subset_span (Set.mem_range_self j)),rfl⟩⟩
  apply powerOfSpan hu h0 b hb.symm A rfl α (fun _ => rfl)
  by_contra h
  obtain ⟨V,hA,hV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (Ideal.span (Set.range α)) (fun ht => h (ht.symm ▸ (show (1 : A.toSubring) ∈ (⊤ : Ideal _) from trivial)))
  obtain ⟨t,ht,ht0,ht'⟩ := hv V (fun r => hA (A.algebraMap_mem r)) u hu
  have ht'' : t/u ∈ V.nonunits := by
    suffices ∃ y ∈ Ideal.span (Set.range α), y.val = t/u by
      exact hV this
    clear ht0 ht'
    rw [← hb] at ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact ⟨α j,Ideal.subset_span (Set.mem_range_self j),rfl⟩
    | zero => exact ⟨0,zero_mem _,by simp⟩
    | add x y _ _ h h' =>
      obtain ⟨s,hs,hs'⟩ := h
      obtain ⟨t,ht,ht'⟩ := h'
      exact ⟨s+t,add_mem hs ht,by rw [add_div,← hs',← ht'];rfl⟩
    | smul c x _ hx =>
      obtain ⟨s,hs,hs'⟩ := hx
      let t : A.toSubring := ⟨algebraMap R F c,A.algebraMap_mem c⟩
      exact ⟨t*s,Ideal.mul_mem_left _ _ hs,by rw [Algebra.smul_def,mul_div_assoc,← hs'];rfl⟩
  exact (V.inv_mem_nonunits_iff.mp (by rw [inv_div]; exact ht'')).elim
    (div_ne_zero h0 ht0) (fun h => h ht')

theorem idealReduction [IsNoetherianRing R] (hinj : Function.Injective (algebraMap R F))
    (W Z : Ideal R) (hle : Z ≤ W)
    (hv : ∀ V : ValuationSubring F, (∀ r : R, algebraMap R F r ∈ V) →
      ∀ u ∈ W, ∃ t ∈ Z, algebraMap R F t ≠ 0 ∧ algebraMap R F u / algebraMap R F t ∈ V) :
    ∃ n : ℕ, W^(n+1) = W^n * Z := by
  let ι := Algebra.ofId R F
  have hfg (J : Ideal R) : (Submodule.map ι.toLinearMap J).FG :=
    (IsNoetherian.noetherian J).map _
  obtain ⟨n,hn⟩ := valuationReduction _ _ (hfg W) (hfg Z) (Submodule.map_mono hle) (by
    rintro V hV _ ⟨u,hu,rfl⟩
    obtain ⟨t,ht,h1,h2⟩ := hv V hV u hu
    exact ⟨_,⟨t,ht,rfl⟩,h1,h2⟩)
  rw [← Submodule.map_pow,← Submodule.map_pow,← Submodule.map_mul] at hn
  exact ⟨n,Submodule.map_injective_of_injective (show Function.Injective ι.toLinearMap from hinj) hn⟩

end BCHM.BB
