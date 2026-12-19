module

public import BCHM.Session1.KleimanStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A section count using a single fixed hyperplane. On a sufficiently
large scale where doubling costs at most 2^(n+1), convexity bounds the
cost of adding a fixed number of copies of the hyperplane. -/

@[expose] public noncomputable section
open Filter
namespace BCHM.Session1.Kleiman

/-- A function of polynomial growth admits arbitrarily large scales with
a bounded doubling ratio. -/
theorem doubling (A : ℕ → ℕ) (n : ℕ)
    (h : ∃ R, ∀ᶠ m in atTop, A m ≤ R * m^n)
    (hp : ∀ᶠ m in atTop, 0 < A m) (b : ℕ) (hb : 0 < b) (N : ℕ) :
    ∃ j, N ≤ j ∧ A (2*(b*j)) ≤ 2^(n+1) * A (b*j) := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hR.and hp)
  let L := M+N+1
  have hL : 0 < L := by unfold L; omega
  have hM' : M ≤ b*L := le_trans (show M ≤ L by unfold L; omega)
    (Nat.le_mul_of_pos_left L hb)
  by_contra! hn
  have hi (i : ℕ) : 2^i * (2^i)^n ≤ A (b*(2^i*L)) := by
    induction i with
    | zero => simpa using (show 1 ≤ A (b*L) from (hM _ hM').2)
    | succ i ih =>
      have h' := hn (2^i*L) (le_trans (show N ≤ L by unfold L; omega)
        (Nat.le_mul_of_pos_left _ (by positivity)))
      rw [pow_succ 2 i,show b*(2^i*2*L) = 2*(b*(2^i*L)) by ring]
      refine le_trans ?_ h'.le
      calc
        _ = 2^(n+1)*(2^i*(2^i)^n) := by rw [mul_pow,pow_succ 2 n]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ ih
  let i := R*(b*L)^n
  have hle : i < 2^i := Nat.lt_pow_self (by decide)
  have hmax := (hM (b*(2^i*L)) (hM'.trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left L (by positivity))))).1
  have e : R * (b*(2^i*L))^n = i * (2^i)^n := by
    rw [show b*(2^i*L) = b*L*2^i by ring,mul_pow,← mul_assoc]
  rw [e] at hmax
  exact (Nat.mul_lt_mul_of_pos_right hle (show 0 < (2^i)^n by positivity)).not_ge
    ((hi i).trans hmax)

theorem telescope (A B : ℕ → ℕ) (D : ℕ)
    (h : ∀ᶠ m in atTop, B (m+1) + A (m+D) ≤ A (m+1+D) + B m) :
    ∃ C, ∀ᶠ m in atTop, B m ≤ A (m+D) + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨B N,eventually_atTop.mpr ⟨N,fun m hm => ?_⟩⟩
  induction m,hm using Nat.le_induction with
  | base => omega
  | succ m hm ih => have := hN m hm; omega

/-- Convexity from a pencil, iterated in either direction. -/
theorem convex_steps (Z : ℕ → ℕ) (prior : ℕ)
    (hz : 2*Z 0 ≤ Z 1 + prior) (h : ∀ j, 2*Z (j+1) ≤ Z (j+2) + Z j) (m : ℕ) :
    (m+1)*Z 0 ≤ Z m + m*prior := by
  have hh (i : ℕ) : 2*Z 0 + Z i ≤ Z (i+1) + prior + Z 0 := by
    induction i with
    | zero => rw [Nat.zero_add]; omega
    | succ i ih =>
      change 2*Z 0 + Z (i+1) ≤ Z (i+2) + prior + Z 0
      have := h i
      omega
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul m prior]
    have := hh m
    omega

/-- The cost of a single step in a convex sequence is bounded by a
secant through a later point. -/
theorem secant (A : ℕ → ℕ) (M D k : ℕ)
    (h : ∀ t, 2*A (t+D) ≤ A t + A (t+D+D)) :
    k*A (M+D) + A M ≤ A (M+k*D) + k*A M := by
  have step (i : ℕ) : A (M+D) + A (M+i*D) ≤ A M + A (M+(i+1)*D) := by
    induction i with
    | zero => simp [add_comm]
    | succ i ih =>
      have h' := h (M+i*D)
      simp only [Nat.succ_mul,← Nat.add_assoc] at ih ⊢
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    have := step k
    rw [Nat.succ_mul k (A (M+D)),Nat.succ_mul k (A M)]
    omega

/-- Pass from a convexity estimate and eventual comparison on a
fixed divisor to the existence of a section after subtraction. -/
theorem survives (A B : ℕ → ℕ) (n d a r c q : ℕ)
    (hd : 0 < d) (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) (hq : 0 < q)
    (hgap : (2*(2^(n+1)+1))*d*c < r*a)
    (hhi : ∃ R, ∀ᶠ m in atTop, A m ≤ R*m^n)
    (hlo : ∀ C : ℕ, ∀ᶠ m in atTop, C*m ≤ A m)
    (hcv : ∀ t, 2*A (t+q*d) ≤ A t + A (t+q*d+q*d))
    (hfix : ∀ᶠ m in atTop, B (m+1) + A (m+q*d) ≤ A (m+1+q*d) + B m) :
    ∃ j, 0 < j ∧
      ((j*d*c+1)+1)*A (r*a*(q*d)*j) > (j*d*c+1)*B (r*a*(q*d)*j) := by
  obtain ⟨C,hC⟩ := telescope A B (q*d) hfix
  have hp : ∀ᶠ m in atTop, 0 < A m := by
    filter_upwards [hlo 1,eventually_gt_atTop 0] with m h hm
    simpa using lt_of_lt_of_le (show 0 < 1*m by positivity) h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hC.and ((hlo C).and hp))
  let b := r*a*(q*d)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨j,hj,hu⟩ := doubling A n hhi hp b hb (N+1)
  have hj' : 0 < j := by omega
  let k := r*a*j
  let m := b*j
  have hk : 0 < k := by unfold k; positivity
  have he : m = k*(q*d) := by unfold m b k; ring
  have hm : N ≤ m := le_trans (by omega : N ≤ j) (Nat.le_mul_of_pos_left _ hb)
  obtain ⟨hf,hl,hp'⟩ := hN m hm
  have hs := secant A m (q*d) k hcv
  rw [← he,← two_mul] at hs
  have hkc : k*C ≤ A m := by
    rw [mul_comm]
    exact le_trans (Nat.mul_le_mul_left C (he.symm ▸ Nat.le_mul_of_pos_right k
      (show 0 < q*d by positivity))) hl
  have hstep : k*B m ≤ (2^(n+1)+1)*A m+k*A m := by
    have ht := Nat.mul_le_mul_left k hf
    rw [Nat.mul_add] at ht
    rw [Nat.succ_mul (2^(n+1))]
    change A (2*m) ≤ _ * A m at hu
    omega
  let l := j*d*c+1
  have hlt : l*(2^(n+1)+1) < k := by
    have h₁ : l ≤ 2*(j*d*c) := by
      have hh : 0 < j*d*c := by positivity
      unfold l
      omega
    refine (Nat.mul_le_mul_right _ h₁).trans_lt ?_
    rw [show 2*(j*d*c)*(2^(n+1)+1) = 2*(2^(n+1)+1)*d*c*j by ring]
    exact Nat.mul_lt_mul_of_pos_right hgap hj'
  refine ⟨j,hj',?_⟩
  change l*B m < (l+1)*A m
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le k)
  calc
    k*(l*B m) = l*(k*B m) := by ring
    _ ≤ l*((2^(n+1)+1)*A m+k*A m) := Nat.mul_le_mul_left l hstep
    _ = (l*(2^(n+1)+1))*A m+l*(k*A m) := by ring
    _ < k*A m+l*(k*A m) := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt hp') _
    _ = _ := by ring

/-- Bounds on Veronese pieces also bound the full sequence when
multiplication by a nonzero section makes it monotone. -/
theorem upper_of_multiple {A : ℕ → ℕ} {r b c d n : ℕ}
    (hm : Monotone A) (hb : 0 < b)
    (hh : ∀ m : ℕ, 0 < m → A (m*b) ≤ r*(m*c+d+1)^n) :
    ∃ R, ∀ᶠ m in atTop, A m ≤ R*m^n := by
  refine ⟨r*(c+d+1)^n,?_⟩
  filter_upwards [eventually_gt_atTop 0] with m h
  refine (hm (Nat.le_mul_of_pos_right m hb)).trans ((hh m h).trans ?_)
  rw [mul_assoc r,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [add_mul,add_mul,one_mul,mul_comm c]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_mul_of_pos_right d h) _) h

theorem lower_of_multiple {A : ℕ → ℕ} {r n : ℕ}
    (hm : Monotone A) (hr : 0 < r) (hn : 2 ≤ n)
    (hl : ∀ m : ℕ, (m+1)^n ≤ A (m*r)) (C : ℕ) :
    ∀ᶠ m in atTop, C*m ≤ A m := by
  filter_upwards [eventually_ge_atTop (C*r*r)] with m h
  let j := m / r
  have hj : C*r ≤ j := (Nat.le_div_iff_mul_le hr).mpr h
  have hh : m ≤ (j+1)*r := (Nat.lt_mul_div_succ m hr).le.trans_eq (mul_comm r _)
  calc
    C*m ≤ C*((j+1)*r) := Nat.mul_le_mul_left _ hh
    _ = C*r*(j+1) := by ring
    _ ≤ (j+1)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (hj.trans (Nat.le_succ _))
    _ ≤ (j+1)^n := Nat.pow_le_pow_right (Nat.succ_pos _) hn
    _ ≤ A (j*r) := hl j
    _ ≤ A m := hm (Nat.div_mul_le_self _ _)

end BCHM.Session1.Kleiman
end
