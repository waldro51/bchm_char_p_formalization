module

public import BCHM.Session1.FibrePerfect
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Ring

/-! Local regularity through a perfect extension of constants,
including the passage from the tensor product to its normalization. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Session1.Transport
variable {F E : Type u} [Field F] [Field E] {p : ℕ}

open scoped TensorProduct
variable {K L : Type u} [Field K] [Field L] [Algebra K F] [Algebra K L]

variable [Algebra F E] (e : (F ⊗[K] L) ≃ₐ[F] E)

def constants : L →+* E :=
  e.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

theorem tmul_eq (x : F) (y : L) :
    e (x ⊗ₜ[K] y) = algebraMap F E x * constants e y := by
  rw [← e.commutes]
  change _ = e (x ⊗ₜ[K] 1) * e (1 ⊗ₜ[K] y)
  rw [← map_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra R F] [Algebra R E]
  [IsFractionRing R F] [IsScalarTower R F E]

theorem tensor_fractions (S : Subalgebra R E) (hs : ∀ y, constants e y ∈ S) :
    IsFractionRing S E := by
  have he (z : F ⊗[K] L) : ∃ d : E, d ∈ S ∧ d ≠ 0 ∧ e z * d ∈ S := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1,S.one_mem,one_ne_zero,by simp⟩
    | tmul x y =>
      obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
      have h0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
        (nonZeroDivisors.ne_zero hb)
      have h1 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
      refine ⟨_,?_,h1,?_⟩
      · rw [← IsScalarTower.algebraMap_apply]; exact S.algebraMap_mem b
      rw [tmul_eq,map_div₀,mul_right_comm,div_mul_cancel₀ _ h1,← IsScalarTower.algebraMap_apply]
      exact S.mul_mem (S.algebraMap_mem a) (hs y)
    | add x y hx hy =>
      obtain ⟨a,ha,ha0,hx⟩ := hx
      obtain ⟨b,hb,hb0,hy⟩ := hy
      refine ⟨a*b,S.mul_mem ha hb,mul_ne_zero ha0 hb0,?_⟩
      rw [map_add,add_mul,← mul_assoc,mul_comm a b,← mul_assoc]
      exact S.add_mem (S.mul_mem hx hb) (S.mul_mem hy ha)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x,rfl⟩ := e.surjective z
  obtain ⟨d,hd,hd0,hx⟩ := he x
  exact ⟨⟨_,hx⟩,⟨_,hd⟩,(mul_div_cancel_right₀ (e x) hd0).symm⟩

lemma on_generators (t : F) (θ : Operator p E)
    (h : ∀ x ∈ (algebraMap R F).range, ∀ y : L,
      θ.fn (algebraMap F E t * e (x ⊗ₜ[K] y)) ∈
        Algebra.adjoin R (Set.range (constants e))) :
    ∀ z ∈ Algebra.adjoin R (Set.range (constants e)),
      θ.fn (algebraMap F E t * z) ∈ Algebra.adjoin R (Set.range (constants e)) := by
  let S := Algebra.adjoin R (Set.range (constants e))
  intro z hz
  change z ∈ S.toSubmodule at hz
  have hS : S.toSubmodule = Submodule.span R (Set.range (constants e)) := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun s : Submonoid E => Submodule.span R (s : Set E))
      (Submonoid.closure_eq (constants e).range.toSubmonoid)
  rw [hS] at hz
  suffices ∀ a : R, θ.fn (algebraMap F E t * (a • z)) ∈ S by simpa using this 1
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,rfl⟩ := hz
    intro a
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply R F E,← tmul_eq]
    exact h _ (RingHom.mem_range_self _ _) y
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add,mul_add,map_add]
    exact S.add_mem (hx a) (hy a)
  | smul c x _ hx =>
    intro a
    rw [smul_smul]
    exact hx _


def Preserves (φ : Operator p F) (θ : Operator p E) : Prop :=
  ∀ {A : Type u} [CommRing A] [IsDomain A] [Algebra A F] [Algebra A E]
    [IsFractionRing A F] [IsScalarTower A F E],
    (∀ a : K, algebraMap K F a ∈ (algebraMap A F).range) →
    (∀ y, IsIntegral A (constants e y)) →
    ∀ w : OrderTest E, (∀ z : E, IsIntegral A z → 0 ≤ w.v z) →
    ∀ t : F, (∀ z ∈ (algebraMap A F).range, φ.fn (t*z) ∈ (algebraMap A F).range) →
    ∀ x : E, IsIntegral A x → 0 ≤ w.v (θ.fn (algebraMap F E t*x))

variable [Fact p.Prime] [CharP E p]

theorem extend_finite [Module.Finite K L] (φ : Operator p F) :
    ∃ θ : Operator p E, Preserves e φ θ := by
  have : Module.Finite F E := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨ψ,hb⟩ := tensor_dual e
  obtain ⟨θ,he⟩ := liftFinite φ ψ hb.nonzero
  refine ⟨θ,?_⟩
  intro A _ _ _ _ _ _ _ hi w hw t hs x hx
  exact w.finite hw (Fact.out : p.Prime).pos he hb (by rintro _ ⟨y,rfl⟩; exact hi y) t hs hx

theorem extend_perfect [CharP F p] [CharP K p] [CharP L p] [PerfectRing L p]
    (hp : (frobenius K p).Finite) (φ : Operator p F) :
    ∃ θ : Operator p E, Preserves e φ θ := by
  obtain ⟨C⟩ := coordinatesFrob (L := L) hp
  obtain ⟨h,⟨b,hb⟩,hh,ht⟩ := tensor_operator C φ
  let g : E →+ E := e.toRingEquiv.toAddMonoidHom.comp (h.comp e.symm.toRingEquiv.toAddMonoidHom)
  have hg (z) : g (e z) = e (h z) := by
    change e (h (e.symm (e z))) = _
    rw [e.symm_apply_apply]
  have hr (a x) : g (a^p*x) = a*g x := by
    obtain ⟨u,rfl⟩ := e.surjective a
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [← map_pow,← map_mul,hg,hh,map_mul,hg]
  have hn : g (e b) ≠ 0 := by rw [hg]; exact (map_ne_zero_iff _ e.injective).mpr hb
  let θ : Operator p E := ⟨g,hr,onto_of_nonzero g hr hn⟩
  refine ⟨θ,?_⟩
  intro A _ _ _ _ _ _ hk hi w hw t hs x hx
  let S := Algebra.adjoin A (Set.range (constants e))
  have hc (y : L) : constants e y ∈ S := Algebra.subset_adjoin (Set.mem_range_self y)
  have : IsFractionRing S E := tensor_fractions e S hc
  have : Algebra.IsIntegral A S :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨y,rfl⟩; exact hi y)
  refine w.normalize (R := S) (Fact.out : p.Prime).pos _
    (fun z hz => hw _ (isIntegral_trans z hz)) ?_ hx.tower_top
  have he : (algebraMap S E).range = S.toSubring := by
    ext z
    exact ⟨by rintro ⟨a,rfl⟩; exact a.property, fun ha => ⟨⟨z,ha⟩,rfl⟩⟩
  rw [he]
  apply on_generators e
  intro z hz y
  change g (_ * _) ∈ S
  rw [tmul_eq,← mul_assoc,← map_mul,← tmul_eq,hg,ht,map_mul]
  apply S.mul_mem (hc _)
  change e (∑ i, φ.fn (algebraMap K F (C.d i) * (t*z)) ⊗ₜ[K] roots p (C.b i)) ∈ S
  rw [map_sum]
  apply Subalgebra.sum_mem
  intro i _
  rw [tmul_eq,mul_left_comm (algebraMap K F (C.d i)) t]
  apply S.mul_mem _ (hc _)
  obtain ⟨a,ha⟩ := hs _ (mul_mem (hk (C.d i)) hz)
  rw [← ha,← IsScalarTower.algebraMap_apply]
  exact S.algebraMap_mem _

end BCHM.Session1.Transport
end
