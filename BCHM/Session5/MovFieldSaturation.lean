module

public import BCHM.Session5.MovFieldExtend
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-! Saturating by the complement of the chosen graph avoids selecting
a separable branch in the tensor product. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

section
variable {A F : Type u} [CommRing A] [Field F]

def sat (f : A →+* F) (I : Ideal A) : Ideal A where
  carrier := {a | ∃ b, f b ≠ 0 ∧ b * a ∈ I}
  add_mem' := by
    rintro a c ⟨b,hb,ha⟩ ⟨d,hd,hc⟩
    refine ⟨b*d,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [show b*d*(a+c) = d*(b*a)+b*(d*c) by ring]
    exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hc)
  zero_mem' := ⟨1,by simp,by simp⟩
  smul_mem' := by
    rintro a c ⟨b,hb,hc⟩
    exact ⟨b,hb,by rw [smul_eq_mul,mul_left_comm]; exact I.mul_mem_left _ hc⟩

lemma sat_pow (f : A →+* F) (I : Ideal A) (m : ℕ) :
    sat f I ^ m ≤ sat f (I ^ m) := by
  induction m with
  | zero =>
    intro a ha
    exact ⟨1,by simp,by simp⟩
  | succ m ih =>
    rw [pow_succ,pow_succ]
    refine Ideal.mul_le.mpr ?_
    rintro a ha c ⟨d,hd,hc⟩
    obtain ⟨b,hb,hb'⟩ := ih ha
    exact ⟨b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
      by rw [mul_mul_mul_comm]; exact Ideal.mul_mem_mul hb' hc⟩
end

variable {x : R →ₐ[K] Ω}

lemma cancel_pow {z t : Ω ⊗[K] R} {m : ℕ} (ht : augment x t ≠ 0)
    (hz : t*z ∈ ideal x^m) : z ∈ ideal x^m := by
  let b := algebraMap Ω (Ω ⊗[K] R) (augment x t)⁻¹
  have hm : 1-b*t ∈ ideal x := by
    rw [ideal,RingHom.mem_ker,map_sub,map_one,map_mul,show augment x b = _ from
      (augment x).commutes _,Algebra.algebraMap_self_apply,inv_mul_cancel₀ ht,sub_self]
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (Ideal.pow_le_pow_right m.le_succ hz)
    have h' : (1-b*t)*z ∈ ideal x^(m+1) := by
      rw [pow_succ']; exact Ideal.mul_mem_mul hm hi
    have hh := (ideal x^(m+1)).add_mem h' ((ideal x^(m+1)).mul_mem_left b hz)
    rwa [show (1-b*t)*z+b*(t*z)=z by ring] at hh

variable [Algebra R S] [IsScalarTower K R S]

def scalarLinear (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
    [Algebra K R] [Algebra K S] [IsScalarTower K R S]
    (l : S →ₗ[R] R) : Ω ⊗[K] S →ₗ[Ω] Ω ⊗[K] R :=
  (l.restrictScalars K).baseChange Ω

@[simp] lemma scalarLinear_tmul (l : S →ₗ[R] R) (a : Ω) (s : S) :
    scalarLinear K Ω l (a ⊗ₜ[K] s) = a ⊗ₜ[K] l s := rfl

lemma scalarLinear_mul (l : S →ₗ[R] R) (z : Ω ⊗[K] R) (w : Ω ⊗[K] S) :
    scalarLinear K Ω l (scalarMap Ω (IsScalarTower.toAlgHom K R S) z * w) =
      z * scalarLinear K Ω l w := by
  induction z using TensorProduct.inductionOn with
  | tmul a r =>
    induction w using TensorProduct.inductionOn with
    | tmul b s =>
      rw [scalarMap_tmul,Algebra.TensorProduct.tmul_mul_tmul,scalarLinear_tmul,
        scalarLinear_tmul,Algebra.TensorProduct.tmul_mul_tmul]
      change _ ⊗ₜ[K] l (algebraMap R S r * s) = _
      rw [← Algebra.smul_def,map_smul,smul_eq_mul]
    | add _ _ h g => simp only [mul_add,map_add,h,g]
  | add _ _ h g => simp only [add_mul,map_add,h,g]

lemma scalarLinear_map (l : S →ₗ[R] R) (I : Ideal (Ω ⊗[K] R)) {w : Ω ⊗[K] S}
    (h : w ∈ I.map (scalarMap Ω (IsScalarTower.toAlgHom K R S))) :
    scalarLinear K Ω l w ∈ I := by
  suffices ∀ v : Ω ⊗[K] S, scalarLinear K Ω l (w*v) ∈ I from by simpa using this 1
  change w ∈ Submodule.span (Ω ⊗[K] S) _ at h
  induction h using Submodule.span_induction with
  | mem w h =>
    obtain ⟨z,hz,rfl⟩ := h
    intro v
    rw [scalarLinear_mul]
    exact I.mul_mem_right _ hz
  | zero => simp
  | add x y _ _ hx hy =>
    intro v
    rw [add_mul,map_add]
    exact I.add_mem (hx v) (hy v)
  | smul a x _ hx =>
    intro v
    rw [smul_eq_mul,mul_comm a,mul_assoc]
    exact hx _

lemma scalarLinear_detect [FiniteDimensional R S] (y : S →ₐ[K] Ω) {w : Ω ⊗[K] S}
    (hw : augment y w ≠ 0) :
    ∃ l : S →ₗ[R] R, augment (y.comp (IsScalarTower.toAlgHom K R S)) (scalarLinear K Ω l w) ≠ 0 := by
  let b := Module.finBasis R S
  let i := IsScalarTower.toAlgHom K R S
  have h : (∑ j, scalarMap Ω i (scalarLinear K Ω (b.coord j) w) *
      (1 ⊗ₜ[K] b j)) = w := by
    clear hw
    induction w using TensorProduct.inductionOn with
    | tmul a s =>
      simp only [scalarLinear_tmul,scalarMap_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,show ∀ r, i r = algebraMap R S r from fun _ => rfl,← Algebra.smul_def]
      rw [← TensorProduct.tmul_sum]; exact congrArg (fun z => a ⊗ₜ[K] z) (b.sum_repr s)
    | add _ _ h g => simp only [map_add,add_mul,Finset.sum_add_distrib,h,g]
  by_contra! h'
  apply hw
  conv_lhs => rw [← h]
  simp only [map_sum,map_mul,aug_map,i,h',zero_mul,Finset.sum_const_zero]

lemma sat_reflect [FiniteDimensional R S] (y : S →ₐ[K] Ω) {N : ℕ}
    (h : ideal y ^ N ≤ sat (augment y).toRingHom
      ((ideal (y.comp (IsScalarTower.toAlgHom K R S))).map
        (scalarMap Ω (IsScalarTower.toAlgHom K R S)))) :
    Reflects (IsScalarTower.toAlgHom K R S) y N := by
  intro m z hz
  rw [pow_mul] at hz
  obtain ⟨t,ht,hz'⟩ := sat_pow _ _ m ((Ideal.pow_right_mono h m) hz)
  rw [← Ideal.map_pow,mul_comm] at hz'
  obtain ⟨l,hl⟩ := scalarLinear_detect (R := R) y ht
  have hr := scalarLinear_map l _ hz'
  rw [scalarLinear_mul,mul_comm] at hr
  exact cancel_pow hl hr

end BCHM.NV.FieldJet
end

