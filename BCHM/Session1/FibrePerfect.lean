module

import Mathlib.Algebra.CharP.Algebra
public import BCHM.Session1.FibreRoots
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Extension of a Frobenius operator to a tensor product with a perfect
field of constants. The dual coordinates ensure that the two
semilinearities agree on the overlap. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Transport
variable {F E : Type u} [Field F] [Field E] {p : ℕ}

open scoped TensorProduct
variable {K L : Type u} [Field K] [Field L] [Algebra K F] [Algebra K L]
  [Fact p.Prime] [CharP K p] [CharP L p] [PerfectRing L p]

variable (C : Coordinates (frobenius K p) (roots (K := K) (L := L) p) (algebraMap K L))
  (φ : Operator p F)

def onLeft : F →+ F ⊗[K] L where
  toFun x := ∑ i, φ.fn (algebraMap K F (C.d i) * x) ⊗ₜ[K] roots p (C.b i)
  map_add' x y := by simp [mul_add,TensorProduct.add_tmul,Finset.sum_add_distrib]
  map_zero' := by simp

theorem onLeft_nonzero : ∃ x, onLeft C φ x ≠ 0 := by
  let l : L →ₗ[K] K := { C.ℓ with
    map_smul' := by
      intro a x
      change C.ℓ (a • x) = a * C.ℓ x
      rw [Algebra.smul_def,C.lin] }
  let g := (TensorProduct.rid K F).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : F →ₗ[K] F) l)
  obtain ⟨u,hu⟩ := φ.onto
  let x := u / algebraMap K F (C.d C.j)
  have hx : algebraMap K F (C.d C.j) * x = u :=
    mul_div_cancel₀ _ ((map_ne_zero_iff _ (algebraMap K F).injective).mpr C.nz)
  have he (i) : l (roots p (C.b i)) = if i = C.j then 1 else 0 := C.detect i
  have hg : g (onLeft C φ x) = 1 := by
    change g (∑ i, φ.fn (algebraMap K F (C.d i) * x) ⊗ₜ[K] roots p (C.b i)) = _
    rw [map_sum]
    simp [g,he,ite_smul,hx,hu]
  exact ⟨x, fun h => by rw [h,map_zero] at hg; exact zero_ne_one hg⟩

theorem onLeft_base (a : K) (x : F) :
    onLeft C φ (a • x) = (1 ⊗ₜ[K] roots p a) * onLeft C φ x := by
  let r : K →+* L := roots p
  let u (i) := φ.fn (algebraMap K F (C.d i) * x)
  have h (k) : φ.fn (algebraMap K F (C.d k) * (a • x)) =
      ∑ m, C.c k (a * C.b m) • u m := by
    rw [Algebra.smul_def,← mul_assoc,← map_mul,← C.reverse,map_sum,Finset.sum_mul,map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul (algebraMap K F),frobenius_def,map_pow,mul_assoc,φ.rule,Algebra.smul_def]
  have h' (z : K) : r (frobenius K p z) = algebraMap K L z := by
    change (frobeniusEquiv L p).symm (algebraMap K L (z^p)) = _
    rw [map_pow,← frobeniusEquiv_def,RingEquiv.symm_apply_apply]
  change (∑ k, φ.fn (algebraMap K F (C.d k) * (a • x)) ⊗ₜ[K] r (C.b k)) =
    (1 ⊗ₜ[K] r a) * ∑ m, u m ⊗ₜ[K] r (C.b m)
  simp only [h,TensorProduct.sum_tmul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,← map_mul]
  conv_rhs => rw [← C.expand (a * C.b m)]
  simp only [map_sum,map_mul,h',TensorProduct.tmul_sum,TensorProduct.smul_tmul]
  simp only [Algebra.smul_def]

theorem onLeft_powers (a x : F) :
    onLeft C φ (a^p*x) = (a ⊗ₜ[K] (1:L)) * onLeft C φ x := by
  change (∑ k, φ.fn (algebraMap K F (C.d k) * (a^p*x)) ⊗ₜ[K] roots p (C.b k)) =
    (a ⊗ₜ[K] (1:L)) * ∑ k, φ.fn (algebraMap K F (C.d k) * x) ⊗ₜ[K] roots p (C.b k)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm,φ.rule,Algebra.TensorProduct.tmul_mul_tmul,one_mul]


theorem tensor_operator [CharP F p] :
    ∃ h : F ⊗[K] L →+ F ⊗[K] L, (∃ x, h x ≠ 0) ∧
      (∀ a x, h (a^p*x) = a*h x) ∧
      ∀ (x : F) (y : L), h (x ⊗ₜ[K] y) =
        (1 ⊗ₜ[K] (frobeniusEquiv L p).symm y) * onLeft C φ x := by
  let w := (Algebra.TensorProduct.includeRight (A := F) (R := K) (B := L)).toRingHom.comp
    (frobeniusEquiv L p).symm.toRingHom
  let f : F →+ L →+ F ⊗[K] L := {
    toFun := fun x => {
      toFun := fun y => w y * onLeft C φ x
      map_add' := by intro y z; rw [map_add,add_mul]
      map_zero' := by rw [map_zero,zero_mul] }
    map_zero' := by
      ext y
      change w y * onLeft C φ 0 = 0
      rw [map_zero,mul_zero]
    map_add' := by
      intro x z
      ext y
      change w y * onLeft C φ (x+z) = _ + _
      rw [map_add,mul_add]; rfl }
  have hbal (a : K) (x : F) (y : L) : f (a • x) y = f x (a • y) := by
    change w y * onLeft C φ (a • x) = w (a • y) * onLeft C φ x
    rw [onLeft_base,Algebra.smul_def,map_mul,mul_left_comm (w y),mul_assoc]
    rfl
  let h := TensorProduct.liftAddHom f hbal
  have ht (x y) : h (x ⊗ₜ[K] y) = w y * onLeft C φ x := rfl
  obtain ⟨x,hx⟩ := onLeft_nonzero C φ
  refine ⟨h,⟨x ⊗ₜ[K] 1,by rwa [ht,map_one,one_mul]⟩,?_,ht⟩
  have hw (y : L) : w (y^p) = 1 ⊗ₜ[K] y := by
    change 1 ⊗ₜ[K] (frobeniusEquiv L p).symm (y^p) = _
    rw [← frobeniusEquiv_def,RingEquiv.symm_apply_apply]
  have : Nontrivial (F ⊗[K] L) := ⟨_,_,hx⟩
  have : CharP (F ⊗[K] L) p := charP_of_injective_ringHom (algebraMap F (F ⊗[K] L)).injective p
  intro a z
  induction a using TensorProduct.induction_on with
  | zero => rw [zero_pow (Fact.out : p.Prime).ne_zero,zero_mul,map_zero,zero_mul]
  | add u v hu hv => rw [add_pow_char,add_mul,map_add,hu,hv,add_mul]
  | tmul u v =>
    induction z using TensorProduct.induction_on with
    | zero => rw [mul_zero,map_zero,mul_zero]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_pow,Algebra.TensorProduct.tmul_mul_tmul,ht,map_mul,hw,
        onLeft_powers,ht,mul_mul_mul_comm,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]

end BCHM.Session1.Transport
end
