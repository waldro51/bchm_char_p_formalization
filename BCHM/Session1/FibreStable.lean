module

public import BCHM.Session1.FibreOperator
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith

/-! Valuation estimates from a stable ideal. At a prime of the
normalization the image of an element of smallest order bounds the
operator on the whole ring. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Transport
variable {F E : Type u} [Field F] [Field E] {p : ℕ}

variable {φ : Operator p F} {θ : Operator p E}

structure OrderTest (E : Type u) [Field E] where
  v : E → ℤ
  zero : v 0 = 0
  mul : ∀ {x y : E}, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y

lemma OrderTest.stable (w : OrderTest E) (S : Subring E) (hw : ∀ x ∈ S, 0 ≤ w.v x)
    (hp : 0 < p) (I : Set E) (hi : I ⊆ S) (hne : ∃ z ∈ I, z ≠ 0)
    (hsmul : ∀ z ∈ I, ∀ y ∈ S, y*z ∈ I)
    (t : E) (hs : ∀ z ∈ I, θ.fn (t*z) ∈ I) :
    ∀ x ∈ S, 0 ≤ w.v (θ.fn (t*x)) := by
  obtain ⟨z,hz,hz0⟩ := hne
  obtain ⟨m,⟨a,ha,h0,rfl⟩,hmin⟩ := Int.exists_least_of_bdd
    (P := fun m => ∃ a ∈ I, a ≠ 0 ∧ w.v a = m)
    ⟨0,by rintro _ ⟨y,hy,_,rfl⟩; exact hw y (hi hy)⟩ ⟨_,z,hz,hz0,rfl⟩
  intro x hx
  by_cases he : θ.fn (t*x) = 0
  · rw [he,w.zero]
  have hb := hs _ (hsmul a ha _ (mul_mem hx (pow_mem (hi ha) (p-1))))
  rw [mul_assoc x,← pow_succ,Nat.sub_add_cancel hp,mul_comm x,mul_left_comm,θ.rule] at hb
  have hl := hmin _ ⟨_,hb,mul_ne_zero h0 he,rfl⟩
  rw [w.mul h0 he] at hl
  exact nonneg_of_le_add_right hl

lemma OrderTest.dual [Algebra F E] (w : OrderTest E) (A : Subring F) (S : Subring E)
    (hw : ∀ x ∈ S, 0 ≤ w.v x) (hp : 0 < p)
    (ψ : E →ₗ[F] F) (he : ∀ a x, ψ (a * θ.fn x) = φ.fn (ψ (a^p*x)))
    (hb : ∃ z : E, z ≠ 0 ∧ ∀ y ∈ S, ψ (y*z) ∈ A)
    (ht : ∀ z : E, (∀ y ∈ S, ψ (y*z) ∈ A) → z ∈ S)
    (t : F) (hs : ∀ z ∈ A, φ.fn (t*z) ∈ A) :
    ∀ x ∈ S, 0 ≤ w.v (θ.fn (algebraMap F E t*x)) := by
  let I := {z : E | ∀ y ∈ S, ψ (y*z) ∈ A}
  apply w.stable S hw hp I (fun z hz => ht z hz)
  · obtain ⟨z,hz,hz'⟩ := hb
    exact ⟨z,hz',hz⟩
  · intro z hz y hy a ha
    rw [← mul_assoc]
    exact hz _ (mul_mem ha hy)
  intro z hz y hy
  rw [he,mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul]
  exact hs _ (hz _ (pow_mem hy p))

lemma OrderTest.conductor (w : OrderTest E) (A S : Subring E) (ha : A ≤ S)
    (hw : ∀ x ∈ S, 0 ≤ w.v x) (hp : 0 < p)
    (hb : ∃ z : E, z ≠ 0 ∧ ∀ y ∈ S, y*z ∈ A)
    (t : E) (hs : ∀ z ∈ A, θ.fn (t*z) ∈ A) :
    ∀ x ∈ S, 0 ≤ w.v (θ.fn (t*x)) := by
  refine w.dual (φ := θ) A S hw hp LinearMap.id ?_ hb ?_ t hs
  · intro a x
    exact (θ.rule a x).symm
  · intro z hz
    exact ha (by simpa using hz 1 (one_mem S))

lemma OrderTest.localize (w : OrderTest E) (hp : 0 < p)
    (S : Subring E) (t : E) (h : ∀ x ∈ S, 0 ≤ w.v (θ.fn (t*x)))
    (x : E) (hs : ∃ a ∈ S, a ≠ 0 ∧ w.v a = 0 ∧ a*x ∈ S) :
    0 ≤ w.v (θ.fn (t*x)) := by
  obtain ⟨a,ha,ha0,hav,hx⟩ := hs
  by_cases he : θ.fn (t*x) = 0
  · rw [he,w.zero]
  have h' := h _ (mul_mem (pow_mem ha (p-1)) hx)
  rw [← mul_assoc (a^(p-1)) a,← pow_succ,Nat.sub_add_cancel hp,mul_left_comm,θ.rule,w.mul ha0 he,
    hav,zero_add] at h'
  exact h'

end BCHM.Session1.Transport
end
