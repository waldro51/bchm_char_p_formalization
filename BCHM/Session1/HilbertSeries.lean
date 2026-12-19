module

public import BCHM.Session1.Hilbert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Polynomial.Roots

/-! Passing from Hilbert polynomials on progressions to one polynomial.
Large multiples of two consecutive periods can be chosen consecutive. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped Classical
namespace BCHM.Session1
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Series
variable {S : ℕ → Submodule k F}

def Powers (S : ℕ → Submodule k F) (r : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → S (n*r) = S r ^ n

def Period (S : ℕ → Submodule k F) (r : ℕ) : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, S ((m+1)*r) ≤ S r * S (m*r)

lemma power_bound (hm : ∀ i j, S i * S j ≤ S (i+j)) (r : ℕ) :
    ∀ m : ℕ, 0 < m → S r ^ m ≤ S (m*r) := by
  intro m h
  induction m,h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (Submodule.smul_mono_left ih).trans (hm _ _)

lemma powers_of_period (hm : ∀ i j, S i * S j ≤ S (i+j)) {d : ℕ}
    (h : Period S d) : ∃ M : ℕ, ∀ r ≥ M, Powers S (r*d) := by
  obtain ⟨M,h⟩ := h
  have iter (b : ℕ) (hb : M ≤ b) (a : ℕ) : S ((a+b)*d) ≤ S d ^ a * S (b*d) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_add, pow_succ', mul_assoc]
      exact (h _ (by omega)).trans (Submodule.smul_mono le_rfl ih)
  refine ⟨M+1, fun r hr m hpos => le_antisymm ?_ (power_bound hm _ _ hpos)⟩
  induction m,hpos using Nat.le_induction with
  | base => simp
  | succ m hp ih =>
    rw [pow_succ', ← Nat.mul_assoc, Nat.succ_mul, Nat.add_comm]
    have hb : M ≤ m*r := by nlinarith
    exact (iter _ hb r).trans <| Submodule.smul_mono (power_bound hm d r (by omega))
      (by rwa [Nat.mul_assoc])

private lemma shifted_pieces (hm : ∀ i j, S i * S j ≤ S (i+j)) {r : ℕ}
    (hr : Powers S r) (hf : (S r).FG)
    (j c b : ℕ) (hc : 0 < c) (he : j+b = c*r)
    {w : F} (hw : w ≠ 0) (hw' : w ∈ S b) :
    ∃ P : Polynomial ℚ, ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) = Module.finrank k (S (m*r+j)) := by
  let f := LinearMap.mulLeft k w
  have hi : Function.Injective f := fun _ _ e => mul_left_cancel₀ hw e
  let B (n : ℕ) := if c ≤ n then (S ((n-c)*r+j)).map f else ⊥
  have hb (m : ℕ) : B (m+c) = (S (m*r+j)).map f := by simp [B]
  have hle (n : ℕ) : B n ≤ S r ^ n := by
    by_cases hn : c ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [hb, ← hr _ (by omega)]
      rintro _ ⟨z,hz,rfl⟩
      have e : (m+c)*r = b+(m*r+j) := by rw [Nat.add_mul, ← he]; omega
      rw [e]
      exact hm _ _ (Submodule.mul_mem_mul hw' hz)
    · simp [B,hn]
  have hmul (n : ℕ) : S r * B n ≤ B (n+1) := by
    by_cases hn : c ≤ n
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [hb, show m+c+1 = m+1+c by omega, hb, Submodule.mul_le]
      rintro x hx _ ⟨y,hy,rfl⟩
      refine ⟨x*y, ?_, ?_⟩
      · rw [show (m+1)*r+j = r+(m*r+j) by ring]
        exact hm _ _ (Submodule.mul_mem_mul hx hy)
      · change w*(x*y) = x*(w*y)
        ring
    · simp [B,hn]
  obtain ⟨P,hP⟩ := hilbert_submodule hf B hle hmul
  refine ⟨P.comp (Polynomial.X+C (c : ℚ)), ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_ge_atTop M] with m hm
  rw [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
    hM _ (by omega), hb, ← (Submodule.equivMapOfInjective f hi _).finrank_eq]

private lemma on_residue (hm : ∀ i j, S i * S j ≤ S (i+j)) {r : ℕ}
    (hr : Powers S r) (hr' : 0 < r) (hf : (S r).FG)
    (hw : ∀ᶠ b : ℕ in atTop, ∃ w ∈ S b, w ≠ 0) (j : ℕ) :
    ∃ P : Polynomial ℚ, ∀ᶠ m : ℕ in atTop,
      P.eval ((m*r+j : ℕ) : ℚ) = Module.finrank k (S (m*r+j)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  let c := N+j+1
  have h : N+j+1 ≤ c*r := Nat.le_mul_of_pos_right _ hr'
  obtain ⟨w,hw,hw'⟩ := hN (c*r-j) (by omega)
  obtain ⟨P,hP⟩ := shifted_pieces hm hr hf j c (c*r-j) (by unfold c; omega)
    (by omega) hw' hw
  refine ⟨P.comp ((Polynomial.X-C (j : ℚ))*C (r : ℚ)⁻¹), ?_⟩
  filter_upwards [hP] with m h
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast hr'.ne'
  rw [eval_comp,eval_mul,eval_sub,eval_X,eval_C,eval_C,Nat.cast_add,Nat.cast_mul,
    add_sub_cancel_right,mul_inv_cancel_right₀ hrq,h]

private lemma agreement (f : ℕ → ℕ) {P Q : Polynomial ℚ} {r j : ℕ} (hr : 0 < r)
    (hp : ∀ᶠ m : ℕ in atTop, P.eval ((m*r+j : ℕ) : ℚ) = f (m*r+j))
    (hq : ∀ᶠ m : ℕ in atTop, Q.eval ((m*(r+1) : ℕ) : ℚ) = f (m*(r+1))) :
    P = Q := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hp.and hq)
  let t (i : ℕ) := ((i+M)*r+j)*(r+1)
  have ht : StrictMono (fun i => (t i : ℚ)) := by
    intro i l hil
    change (t i : ℚ) < (t l : ℚ)
    exact_mod_cast (show t i < t l by
      unfold t
      gcongr)
  apply P.eq_of_infinite_eval_eq Q
  apply (Set.infinite_range_of_injective ht.injective).mono
  rintro _ ⟨i,rfl⟩
  have e : t i = ((i+M)*(r+1)+j)*r+j := by unfold t; ring
  have h1 : M ≤ (i+M)*(r+1)+j := by nlinarith
  have h2 : M ≤ (i+M)*r+j := by nlinarith
  change P.eval (t i : ℚ) = Q.eval (t i : ℚ)
  rw [show Q.eval (t i : ℚ) = f (t i) from (hM _ h2).2, e, (hM _ h1).1]

theorem polynomial_of_powers (hm : ∀ i j, S i * S j ≤ S (i+j))
    (hf : ∀ n, (S n).FG) (hw : ∀ᶠ b : ℕ in atTop, ∃ w ∈ S b, w ≠ 0)
    {r : ℕ} (hr : 0 < r) (h : Powers S r) (h' : Powers S (r+1)) :
    ∃ P : Polynomial ℚ, ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) = Module.finrank k (S m) := by
  obtain ⟨Q,hQ⟩ := on_residue hm h' (by omega) (hf _) hw 0
  simp only [Nat.add_zero] at hQ
  have hres (j : Fin r) : ∃ M : ℕ, ∀ m ≥ M,
      Q.eval ((m*r+j.val : ℕ) : ℚ) = Module.finrank k (S (m*r+j.val)) := by
    obtain ⟨P,hP⟩ := on_residue hm h hr (hf _) hw j.val
    rw [← agreement (fun n => Module.finrank k (S n)) hr hP hQ]
    exact eventually_atTop.mp hP
  choose M hM using hres
  refine ⟨Q, ?_⟩
  filter_upwards [eventually_ge_atTop (Finset.univ.sup M * r)] with n hn
  let j : Fin r := ⟨n%r,Nat.mod_lt _ hr⟩
  have hmi := Finset.le_sup (f := M) (Finset.mem_univ j)
  have he : n/r*r+j.val = n := Nat.div_add_mod' n r
  have hh := hM j (n/r) (hmi.trans ((Nat.le_div_iff_mul_le hr).mpr hn))
  rw [he] at hh
  exact hh

theorem consecutive_powers (hm : ∀ i j, S i * S j ≤ S (i+j)) {d : ℕ}
    (hd : 0 < d) (h : Period S d) (h' : Period S (d+1)) :
    ∃ r > 0, Powers S r ∧ Powers S (r+1) := by
  obtain ⟨M,hM⟩ := powers_of_period hm h
  obtain ⟨N,hN⟩ := powers_of_period hm h'
  let a := M+N
  refine ⟨(a*(d+1)+1)*d, by positivity, hM _ (by unfold a; nlinarith), ?_⟩
  rw [show (a*(d+1)+1)*d+1 = (a*d+1)*(d+1) by ring]
  exact hN _ (by unfold a; nlinarith)

end Series
end BCHM.Session1
