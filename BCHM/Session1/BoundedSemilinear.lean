module

public import BCHM.Session1.BoundedTensor
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-! Tensor products and localizations of additive semilinear operators. -/

@[expose] public section
noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Powers
variable {k F L R A : Type u} [Field k] [Field F] [Field L] [CommRing R] [CommRing A]
    [Algebra k F] [Algebra k L] {q r : ℕ}

theorem powerFraction (ι : R →+* A) (ρ : A →+* F)
    (h : ∀ a : A, ∃ z s, ρ (ι s) ≠ 0 ∧ a * ι s = ι z) (hq : 0 < q) (a : A) :
    ∃ s z, ρ (ι s) ≠ 0 ∧ (ι s)^q * a = ι z := by
  obtain ⟨z,s,hs,hz⟩ := h a
  refine ⟨s,s^(q-1)*z,hs,?_⟩
  rw [map_mul,map_pow,← hz,← mul_assoc,mul_comm (ι s ^ (q-1)) a,mul_assoc,
    ← pow_succ,Nat.sub_add_cancel hq,mul_comm]

/-- A q to r power-linear map extends through any localization with this
denominator property. Its value on a fraction is uniquely determined by
clearing a qth power denominator. -/
theorem localize (ι : R →+* A) (ρ : A →+* F) (hinj : Function.Injective ι)
    (hu : ∀ s, ρ (ι s) ≠ 0 → IsUnit (ι s))
    (h : ∀ a : A, ∃ z s, ρ (ι s) ≠ 0 ∧ a * ι s = ι z)
    (hq : 0 < q) (ψ : R →+ A) (hf : ∀ s z, ψ (s^q*z) = ι s ^ r * ψ z) :
    ∃ S : A →+ A, (∀ z, S (ι z) = ψ z) ∧ ∀ s a, S (ι s ^ q * a) = ι s ^ r * S a := by
  have hex (a : A) : ∃ v : A, ∀ s z, ρ (ι s) ≠ 0 → ι s^q * a = ι z → ι s^r * v = ψ z := by
    obtain ⟨t,x,ht,hx⟩ := powerFraction ι ρ h hq a
    have hunit := (hu _ ht).pow r
    refine ⟨↑hunit.unit⁻¹ * ψ x,fun s z hs hz => hunit.mul_left_cancel ?_⟩
    have he : s^q*x = t^q*z := hinj (by simp only [map_mul,map_pow,←hx,←hz]; ring)
    rw [mul_left_comm,← mul_assoc (ι t ^ r),hunit.mul_val_inv,one_mul,← hf,← hf,he]
  choose f hf' using hex
  let S : A →+ A := {
    toFun := f
    map_zero' := by simpa using hf' 0 1 0 (by simp) (by simp)
    map_add' := by
      intro a b
      obtain ⟨s,x,hs,hx⟩ := powerFraction ι ρ h hq a
      obtain ⟨t,y,ht,hy⟩ := powerFraction ι ρ h hq b
      have hu' : ρ (ι (s*t)) ≠ 0 := by rw [map_mul,map_mul]; exact mul_ne_zero hs ht
      have hx' : ι (s*t)^q * a = ι (t^q*x) := by simp only [map_mul,map_pow,mul_pow,← hx]; ring
      have hy' : ι (s*t)^q * b = ι (s^q*y) := by simp only [map_mul,map_pow,mul_pow,← hy]; ring
      apply ((hu _ hu').pow r).mul_left_cancel
      rw [mul_add,hf' a _ _ hu' hx',hf' b _ _ hu' hy',← map_add]
      exact hf' _ _ _ hu' (by rw [mul_add,hx',hy',map_add]) }
  refine ⟨S,fun z => ?_,fun s a => ?_⟩
  · change f (ι z) = _
    simpa using hf' (ι z) 1 z (by simp) (by simp)
  · change f _ = _ * f _
    obtain ⟨t,x,ht,hx⟩ := powerFraction ι ρ h hq a
    apply ((hu _ ht).pow r).mul_left_cancel
    rw [mul_left_comm _ (ι s ^ r),hf' a _ _ ht hx,← hf]
    exact hf' _ _ _ ht (by rw [mul_left_comm,hx,map_mul,map_pow])

/-- Combining two additive maps with the same action on qth powers is
balanced over the perfect base field. -/
theorem tensor [IsAlgClosed k] (l : F →+* A) (u : L →+* A) (ι : F ⊗[k] L →+* A)
    (hι : ∀ x y, ι (x ⊗ₜ[k] y) = l x * u y)
    (hq : 0 < q) (hq' : ∀ x y : F ⊗[k] L, (x+y)^q = x^q + y^q)
    (hr : ∀ x y : A, (x+y)^r = x^r + y^r)
    (T : F →+ F) (U : L →+ L) (hT : ∀ x y, T (x^q*y) = x^r * T y)
    (hU : ∀ x y, U (x^q*y) = x^r * U y) :
    ∃ ψ : F ⊗[k] L →+ A, (∀ x y, ψ (x ⊗ₜ[k] y) = l (T x)* u (U y)) ∧
      ∀ s z, ψ (s^q*z) = ι s ^ r * ψ z := by
  let B : F →+ L →+ A := {
    toFun := fun x => {
      toFun := fun y => l (T x)* u (U y)
      map_zero' := by simp
      map_add' := by simp [mul_add] }
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul] }
  have hb (c : k) (x : F) (y : L) : B (c • x) y = B x (c • y) := by
    obtain ⟨d,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hq
    have he : l (algebraMap k F d) = u (algebraMap k L d) := by
      have e := congrArg ι (TensorProduct.smul_tmul (R := k) d (1 : F) (1 : L))
      simpa only [Algebra.smul_def,mul_one,hι,map_one,one_mul] using e
    change l (T _) * u (U y) = l (T x) * u (U _)
    simp only [Algebra.smul_def,map_pow,hT,hU,map_mul,he]
    ring
  let ψ := TensorProduct.liftAddHom B hb
  have hpure (x : F) (y : L) : ψ (x ⊗ₜ[k] y) = l (T x)* u (U y) := rfl
  refine ⟨ψ,hpure,fun s z => ?_⟩
  induction s using TensorProduct.inductionOn with
  | add s t hs ht => rw [hq',map_add,hr,add_mul,add_mul,map_add,hs,ht]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [mul_add,map_add,hz,hw,map_add,mul_add]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_mul_tmul,hpure,hpure,
        hι,hT,hU,map_mul,map_mul,map_pow,map_pow,mul_pow]
      ring

end BCHM.Bounded.Powers
