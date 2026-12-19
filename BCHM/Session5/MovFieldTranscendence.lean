module

public import BCHM.Session5.MovFieldAlgebraic
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! To adjoin algebraically independent elements, hold the new
coordinates fixed on the jet. Every nonzero denominator is invertible
on the whole infinitesimal neighbourhood. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.FieldJet
variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
    {R S E : Type u} [Field R] [Field S] [Field E]
    [Algebra K R] [Algebra K S] [Algebra K E]

open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open MvPolynomial

lemma aug_unit (x : R →ₐ[K] Ω) (m : ℕ) {z : Ω ⊗[K] R} (h : augment x z ≠ 0) :
    IsUnit (Ideal.Quotient.mk (ideal x ^ m) z) := by
  let q := Ideal.Quotient.mk (ideal x ^ m)
  let t := algebraMap Ω (Ω ⊗[K] R) (augment x z)⁻¹
  have ht : 1 - z*t ∈ ideal x := by
    rw [ideal,RingHom.mem_ker,map_sub,map_one,map_mul,show augment x t = _ from
      (augment x).commutes _,Algebra.algebraMap_self_apply,mul_inv_cancel₀ h,sub_self]
  have hn : IsNilpotent (q (1-z*t)) := by
    refine ⟨m,?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ht _)
  have he := hn.isUnit_one_sub
  rw [map_sub,map_one,map_mul,sub_sub_cancel] at he
  exact isUnit_of_mul_isUnit_left he

def residue (x : R →ₐ[K] Ω) {m : ℕ} (hm : 0 < m) :
    (Ω ⊗[K] R) ⧸ (ideal x ^ m) →+* Ω :=
  Ideal.Quotient.lift _ (augment x).toRingHom ((Ideal.pow_le_self hm.ne'))

@[simp] lemma residue_mk (x : R →ₐ[K] Ω) {m : ℕ} (hm : 0 < m) (z : Ω ⊗[K] R) :
    residue x hm (Ideal.Quotient.mk _ z) = augment x z := rfl

lemma of_lift (i : R →ₐ[K] S) (y : S →ₐ[K] Ω) {m : ℕ} (hm : 0 < m)
    (l : S →+* (Ω ⊗[K] R) ⧸ (ideal (y.comp i) ^ m))
    (he : ∀ r, l (i r) = Ideal.Quotient.mk _ (1 ⊗ₜ[K] r))
    (hl : ∀ s, residue (y.comp i) hm (l s) = y s)
    {z : Ω ⊗[K] R} (hz : scalarMap Ω i z ∈ ideal y ^ m) :
    z ∈ ideal (y.comp i) ^ m := by
  let x := y.comp i
  let D := (Ω ⊗[K] R) ⧸ (ideal x ^ m)
  let q : Ω ⊗[K] R →ₐ[Ω] D := Ideal.Quotient.mkₐ Ω _
  let b : S →ₐ[K] D := {
    l with
    commutes' a := by
      change l (algebraMap K S a) = _
      rw [← i.commutes,he]
      exact congrArg (Ideal.Quotient.mk _) (Algebra.TensorProduct.includeRight.commutes a) }
  let g : Ω ⊗[K] S →ₐ[Ω] D := Algebra.TensorProduct.lift
    (Algebra.ofId Ω D) b (fun _ _ => Commute.all _ _)
  have gg (a : Ω) (s : S) : g (a ⊗ₜ[K] s) = q (a ⊗ₜ[K] (1:R)) * l s := rfl
  have hc (w : Ω ⊗[K] S) : residue x hm (g w) = augment y w := by
    induction w using TensorProduct.inductionOn with
    | tmul a s =>
      rw [gg,map_mul,hl]
      change augment x (a ⊗ₜ[K] (1:R)) * y s = _
      simp
    | add _ _ h k => simp only [map_add,h,k]
  have hd (a : Ω ⊗[K] R) : g (scalarMap Ω i a) = q a := by
    induction a using TensorProduct.inductionOn with
    | tmul b r =>
      rw [scalarMap_tmul,gg,he]
      change q _ * q _ = _
      rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    | add _ _ h k => simp only [map_add,h,k]
  let J := (ideal x).map q
  have hI : (ideal y).map g ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro w hw
    change g w ∈ J
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (g w)
    apply ha ▸ Ideal.mem_map_of_mem q (show a ∈ ideal x from ?_)
    change augment x a = 0
    exact ((residue_mk x hm a).symm.trans (congrArg (residue x hm) ha)).trans ((hc w).trans hw)
  have hp := Ideal.mem_map_of_mem g hz
  rw [Ideal.map_pow,hd] at hp
  have h' := (Ideal.pow_right_mono hI m) hp
  unfold J at h'
  rw [← Ideal.map_pow] at h'
  have h0 : (ideal x ^ m).map q = ⊥ := (Ideal.map_eq_bot_iff_le_ker q).mpr fun w hw =>
    Ideal.Quotient.eq_zero_iff_mem.mpr hw
  rw [h0,Ideal.mem_bot] at h'
  exact Ideal.Quotient.eq_zero_iff_mem.mp h'

variable [Algebra R S] [IsScalarTower K R S]

local instance (L : IntermediateField R S) : IsScalarTower K L S :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

set_option maxHeartbeats 1500000 in
lemma pureReflects {ι : Type u} {t : ι → S} (ht : AlgebraicIndependent R t)
    (y : S →ₐ[K] Ω) :
    let L := IntermediateField.adjoin R (Set.range t)
    Reflects (IsScalarTower.toAlgHom K R L) (y.comp (IsScalarTower.toAlgHom K L S)) 1 := by
  intro L m z hz
  rw [one_mul] at hz
  by_cases hm : m = 0
  · simp [hm]
  have hm' := Nat.pos_of_ne_zero hm
  let i := IsScalarTower.toAlgHom K R L
  let j := IsScalarTower.toAlgHom K L S
  let x := (y.comp j).comp i
  let A := Algebra.adjoin R (Set.range t)
  let q := Ideal.Quotient.mk (ideal x ^ m)
  let h := (Algebra.TensorProduct.includeRight : R →ₐ[K] Ω ⊗[K] R).toRingHom
  let u : ι → Ω ⊗[K] R := fun a => y (t a) ⊗ₜ[K] (1:R)
  let p := eval₂Hom h u
  let a : A →+* Ω ⊗[K] R := p.comp ht.aevalEquiv.symm.toAlgHom.toRingHom
  have he (r : R) : a (algebraMap R A r) = h r := by
    change p (ht.aevalEquiv.symm (algebraMap R A r)) = _
    rw [ht.aevalEquiv.symm.commutes]
    exact eval₂Hom_C _ _ _
  have h₁ : (augment x).toRingHom.comp p = y.toRingHom.comp (aeval t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,RingHom.comp_apply,show p (C r) = h r from eval₂Hom_C _ _ _]
      change augment x (1 ⊗ₜ[K] r) = y (aeval t (C r))
      rw [aug_tmul,one_mul,aeval_C]
      rfl
    intro f
    rw [RingHom.comp_apply,RingHom.comp_apply,show p (X f) = u f from eval₂Hom_X' _ _ _]
    change augment x (y (t f) ⊗ₜ[K] (1:R)) = y (aeval t (X f))
    simp
  have h₂ (b : A) : augment x (a b) = y b.val := by
    obtain ⟨P,rfl⟩ := ht.aevalEquiv.surjective b
    change augment x (p (ht.aevalEquiv.symm (ht.aevalEquiv P))) = _
    rw [ht.aevalEquiv.symm_apply_apply]
    exact DFunLike.congr_fun h₁ P
  have hu (b : A⁰) : IsUnit ((q.comp a) b.val) := by
    refine aug_unit x _ ?_
    rw [h₂]
    exact (map_ne_zero y).mpr fun hb => (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
      (Subtype.ext hb)
  let l : L →+* _ := IsLocalization.lift hu
  have hl (b : A) : l (algebraMap A L b) = q (a b) := IsLocalization.lift_eq hu _
  refine of_lift i (y.comp j) hm' l ?_ ?_ hz
  · intro r
    change l (algebraMap R L r) = _
    rw [IsScalarTower.algebraMap_apply R A L,hl,he]
    rfl
  have hh : (residue x hm').comp l = (y.comp j).toRingHom := by
    apply IsLocalization.ringHom_ext A⁰
    ext b
    rw [RingHom.comp_apply,RingHom.comp_apply,hl]
    exact h₂ b
  exact DFunLike.congr_fun hh

theorem reflectsExists [Algebra.EssFiniteType K S] (y : S →ₐ[K] Ω) :
    ∃ N : ℕ, 0 < N ∧ Reflects (IsScalarTower.toAlgHom K R S) y N := by
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R S
  let L := IntermediateField.adjoin R (Set.range (Subtype.val : t → S))
  have : Algebra.IsAlgebraic L S := ht.isAlgebraic_field
  have : Algebra.EssFiniteType L S := Algebra.EssFiniteType.of_comp K L S
  have : FiniteDimensional L S := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨N,hN,h⟩ := finiteReflects (R := L) y
  refine ⟨N * 1,by simpa using hN,?_⟩
  have hf := h.comp (pureReflects ht.1 y)
  have he : (IsScalarTower.toAlgHom K L S).comp (IsScalarTower.toAlgHom K R L) =
      IsScalarTower.toAlgHom K R S := by
    ext r
    exact (IsScalarTower.algebraMap_apply R L S r).symm
  rwa [he] at hf

end BCHM.NV.FieldJet
end

