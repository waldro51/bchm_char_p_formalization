module

public import BCHM.Session1.BBReduction
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterated approximation in a filtration with two reductions.
The first reduction proves surjectivity on successive graded pieces,
the second converts the filtration to a jet-order bound. -/
@[expose] public noncomputable section
open scoped Classical
open Filter
universe u
namespace BCHM.BB
variable {R : Type u} [CommRing R]

private theorem reducedPowers (W V : Ideal R) (b : ℕ) (hb : W^(b+1) = W^b*V) (i : ℕ) :
    W^(b+i) = W^b * V^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show b+(i+1) = b+1+i by omega,pow_add,hb,mul_right_comm,
      ← pow_add,ih,mul_assoc,pow_succ V]

private theorem enlarge (W V : Ideal R)
    (P : ℕ → Set R) (m n b j : ℕ)
    (hb : W^(b+1) = W^b*V) (S : Set R) (hS : V = Ideal.span S)
    (h0 : 0 ∈ P (m+n)) (ha : ∀ x ∈ P (m+n), ∀ y ∈ P (m+n), x+y ∈ P (m+n))
    (hm : ∀ x ∈ S, ∀ y ∈ P m, x*y ∈ P (m+n)) (hv : V ≤ W)
    (hc : ∀ x : R, ∃ y ∈ P (m+n), y-x ∈ W^(b+1))
    (h : ∀ x : R, ∃ y ∈ P m, y-x ∈ W^j) :
    ∀ x : R, ∃ y ∈ P (m+n), y-x ∈ W^(j+1) := by
  have hh (t : R) (ht : t ∈ V) : ∀ x : R, ∃ y ∈ P (m+n), y-t*x ∈ W^(j+1) := by
    rw [hS] at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      intro x
      obtain ⟨y,hy,hy'⟩ := h x
      refine ⟨t*y,hm t ht y hy,?_⟩
      rw [← mul_sub,pow_succ']
      exact Ideal.mul_mem_mul (hv (by rw [hS]; exact Ideal.subset_span ht)) hy'
    | zero => exact fun x => ⟨0,h0,by simp⟩
    | add a b _ _ h1 h2 =>
      intro x
      obtain ⟨y,hy,hy'⟩ := h1 x
      obtain ⟨z,hz,hz'⟩ := h2 x
      exact ⟨_,ha _ hy _ hz,by rw [add_mul,add_sub_add_comm];exact add_mem hy' hz'⟩
    | smul c a _ ih =>
      intro x
      rw [smul_eq_mul,mul_comm c,mul_assoc]
      exact ih _
  intro x
  obtain ⟨y,hy,hy'⟩ := hc x
  have hv' : W^(b+1) ≤ V := by rw [hb]; exact Ideal.mul_le_right
  have hh' : x-y ∈ V := hv' (by simpa using neg_mem hy')
  obtain ⟨z,hz,hz'⟩ := hh (x-y) hh' 1
  exact ⟨_,ha _ hz _ hy,by rw [show z+y-x = z-(x-y)*1 by ring];exact hz'⟩

private theorem orderMargin (n k b N a : ℕ) (r : ℚ) (hn : 0 < n) (hr : 0 < r)
    (hk : n*r < k) : ∀ᶠ m : ℕ in atTop, ⌊(m : ℚ)*r⌋₊ + a ≤ k*((m-N)/n-b) := by
  have hp : 0 < (k : ℚ) - n*r := sub_pos.mpr hk
  obtain ⟨d,hd⟩ := exists_nat_gt (((N + (b+1 : ℚ) * n) * k + n*a) / (k - n*r))
  filter_upwards [eventually_ge_atTop d] with m hm
  have h1 : ((N : ℚ)+(b+1 : ℚ)*n)*k + n*a < m*(k-n*r) :=
    (div_lt_iff₀ hp).mp (hd.trans_le (Nat.cast_le.mpr hm))
  let i := (m-N)/n-b
  have hh : m ≤ N + (b+1+i)*n := by
    have hh := Nat.mod_add_div (m-N) n
    have hh' := Nat.mod_lt (m-N) hn
    have hh'' := Nat.mul_le_mul_left n (show (m-N)/n ≤ b+i by unfold i; omega)
    rw [mul_comm _ n,mul_add,mul_add,mul_one]
    rw [mul_add] at hh''
    omega
  have h2 : (m : ℚ) ≤ N + (b+1+i : ℚ)*n := by exact_mod_cast hh
  apply (Nat.mul_le_mul_left_iff hn).mp
  have h3 : (⌊(m : ℚ)*r⌋₊ : ℚ) ≤ m*r := Nat.floor_le (by positivity)
  have h4 : (n : ℚ)*(⌊(m : ℚ)*r⌋₊+a : ℚ) ≤ n*(k*i : ℚ) := by
    linarith only [h1,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℚ) k),
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℚ) n)]
  exact_mod_cast h4

/-- If a fixed system of degree n generates an ideal with the same
integral closure as the kth power of the point ideal, then any family
of twists closed under multiplication by that system and separating
bounded jets eventually separates jets of every slope less than k/n. -/
theorem iterateJets (M W : Ideal R) (S : Set R) (P : ℕ → Set R)
    (n k : ℕ) (hn : 0 < n) (r : ℚ) (hr : 0 < r) (hk : n*r < k)
    (hMW : M^k ≤ W) (hSW : Ideal.span S ≤ W)
    (hM : ∃ b : ℕ, W^(b+1) = W^b * M^k) (hS : ∃ b : ℕ, W^(b+1) = W^b * Ideal.span S)
    (h0 : ∀ m, 0 ∈ P m) (ha : ∀ m, ∀ x ∈ P m, ∀ y ∈ P m, x+y ∈ P m)
    (hm : ∀ m, ∀ x ∈ S, ∀ y ∈ P m, x*y ∈ P (m+n))
    (hc : ∀ b, ∀ᶠ m : ℕ in atTop, ∀ x : R, ∃ y ∈ P m, y-x ∈ M^b) (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : R, ∃ y ∈ P m, y-x ∈ M^(⌊(m : ℚ)*r⌋₊+a) := by
  obtain ⟨b,hb⟩ := hM
  obtain ⟨d,hd⟩ := hS
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc (k*(d+1)))
  have hW (m : ℕ) (hm : N ≤ m) (x : R) : ∃ y ∈ P m, y-x ∈ W^(d+1) := by
    obtain ⟨y,hy,hy'⟩ := hN m hm x
    rw [pow_mul] at hy'
    exact ⟨y,hy,pow_le_pow_left' hMW (d+1) hy'⟩
  have hup (i m : ℕ) (hi : N + i*n ≤ m) : ∀ x : R, ∃ y ∈ P m, y-x ∈ W^i := by
    induction i generalizing m with
    | zero => exact fun x => ⟨0,h0 _,by rw [pow_zero,Ideal.one_eq_top];trivial⟩
    | succ i ih =>
      rw [Nat.succ_mul] at hi
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
      rw [add_comm n] at hi ⊢
      exact enlarge W _ P m n d i hd S rfl (h0 _) (ha _) (hm m) hSW (hW _ (by omega))
        (ih m (by omega))
  filter_upwards [eventually_ge_atTop N,orderMargin n k b N a r hn hr hk] with m hmn hmargin
  let i := (m-N)/n
  have hi : N + i*n ≤ m := by have := Nat.div_mul_le_self (m-N) n; unfold i; omega
  have hle : W^i ≤ M^(k*(i-b)) := by
    by_cases h : b ≤ i
    · have he := reducedPowers W _ b hb (i-b)
      rw [Nat.add_sub_of_le h,← pow_mul] at he
      rw [he]
      exact Ideal.mul_le_right
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge h),Ideal.one_eq_top]
  intro x
  obtain ⟨y,hy,hy'⟩ := hup i m hi x
  exact ⟨y,hy,Ideal.pow_le_pow_right hmargin (hle hy')⟩

open IsLocalRing
variable [IsLocalRing R] [IsNoetherianRing R]

theorem boundedJets {k : Type u} [Field k] (f : k →+* R)
    (hf : Function.Surjective ((residue R).comp f))
    (P : ℕ → Set R) (h0 : ∀ m, 0 ∈ P m)
    (ha : ∀ m, ∀ x ∈ P m, ∀ y ∈ P m, x+y ∈ P m)
    (hc : ∀ m, ∀ c, ∀ x ∈ P m, f c*x ∈ P m)
    (ht : ∀ t : R, ∀ᶠ m : ℕ in atTop, ∃ u : R, IsUnit u ∧ t*u ∈ P m) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : R, ∃ y ∈ P m, y-x ∈ maximalIdeal R^b := by
  let M := maximalIdeal R
  induction b with
  | zero => exact Eventually.of_forall fun m x => ⟨0,h0 _,by rw [pow_zero,Ideal.one_eq_top];trivial⟩
  | succ b ih =>
    obtain ⟨S,hS⟩ := IsNoetherian.noetherian (M^b)
    filter_upwards [ih,S.finite_toSet.eventually_all.mpr (fun x _ => ht x)] with m hm hu
    have hl (t : R) (ht : t ∈ M^b) : ∀ a : R, ∃ y ∈ P m, y-t*a ∈ M^(b+1) := by
      rw [← hS] at ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        intro a
        obtain ⟨u,hu,h⟩ := hu t ht
        obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
        obtain ⟨c,hc'⟩ := hf (residue R (a*v))
        change residue R (f c) = _ at hc'
        have hm : f c * u - a ∈ M := by
          rw [show M = RingHom.ker (residue R) from ker_residue.symm,RingHom.mem_ker,
            map_sub,map_mul,hc',← map_mul,mul_assoc,mul_comm v,hv,mul_one,sub_self]
        refine ⟨_,hc _ c _ h,?_⟩
        rw [mul_left_comm,← mul_sub,pow_succ]
        exact Ideal.mul_mem_mul (by rw [← hS];exact Submodule.subset_span ht) hm
      | zero => exact fun a => ⟨0,h0 _,by simp⟩
      | add x y _ _ h1 h2 =>
        intro a
        obtain ⟨s,hs,hs'⟩ := h1 a
        obtain ⟨t,ht,ht'⟩ := h2 a
        exact ⟨_,ha _ _ hs _ ht,by rw [add_mul,add_sub_add_comm];exact add_mem hs' ht'⟩
      | smul c x _ hx =>
        intro a
        rw [smul_eq_mul,mul_comm c,mul_assoc]
        exact hx _
    intro x
    obtain ⟨y,hy,hy'⟩ := hm x
    obtain ⟨z,hz,hz'⟩ := hl (x-y) (by simpa using neg_mem hy') 1
    exact ⟨_,ha _ _ hz _ hy,by rw [show z+y-x = z-(x-y)*1 by ring];exact hz'⟩

end BCHM.BB
