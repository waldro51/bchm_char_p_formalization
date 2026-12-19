module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Prod
import StacksFrontier.Algebra.MittagLeffler.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Isolating the component corresponding to a quotient field of a
reduced finite algebra. Multiplication by its idempotent turns the
projection into an inclusion which preserves integral elements. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality

variable {R S E F : Type u} [CommRing R] [CommRing S] [Field E] [Field F]

theorem component [IsArtinianRing S] [IsReduced S] (f : S →+* E)
    (hf : Function.Surjective f) :
    ∃ e : S, f e = 1 ∧ IsIdempotentElem e ∧ ∀ x : S, f x = 0 → e*x = 0 := by
  let M : MaximalSpectrum S := ⟨RingHom.ker f,RingHom.ker_isMaximal_of_surjective f hf⟩
  let g := IsArtinianRing.equivPi S
  let t : (m : MaximalSpectrum S) → S ⧸ m.asIdeal := fun m => if m = M then 1 else 0
  obtain ⟨e,he⟩ := g.surjective t
  have he' : e-1 ∈ RingHom.ker f := by
    change e-1 ∈ M.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,← IsArtinianRing.equivPi_apply]
    change g e M - 1 = 0
    simp [he,t]
  refine ⟨e,?_,?_,?_⟩
  · rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at he'
    exact he'
  · change e * e = e
    apply g.injective
    rw [map_mul,he]
    funext m
    by_cases h : m = M <;> simp [t,h]
  intro x hx
  apply g.injective
  rw [map_mul,map_zero,he]
  funext m
  by_cases h : m = M
  · subst m
    have hm : g x M = 0 := by
      change IsArtinianRing.equivPi S x M = 0
      rw [IsArtinianRing.equivPi_apply,Ideal.Quotient.eq_zero_iff_mem]
      exact hx
    simp [hm]
  simp [t,h]

variable [Algebra F S] [Algebra F E]

structure Component (f : S →ₐ[F] E) where
  e : S
  one : f e = 1
  idem : IsIdempotentElem e
  lift : E →ₗ[F] S
  eq : ∀ x, lift (f x) = e*x

theorem hasComponent [IsArtinianRing S] [IsReduced S] (f : S →ₐ[F] E)
    (hf : Function.Surjective f) : Nonempty (Component f) := by
  obtain ⟨e,he,hi,ha⟩ := component f.toRingHom hf
  have hk : f.toLinearMap.ker ≤ (LinearMap.mul F S e).ker :=
    fun x hx => ha x hx
  obtain ⟨l,hl⟩ := LinearMap.exists_comp_eq_of_ker_le (π := f.toLinearMap) hf hk
  exact ⟨⟨e,he,hi,l,fun x => DFunLike.congr_fun hl x⟩⟩

variable {f : S →ₐ[F] E} (C : Component f)

theorem Component.mul (x y : E) (hf : Function.Surjective f) :
    C.lift (x*y) = C.lift x * C.lift y := by
  obtain ⟨a,rfl⟩ := hf x
  obtain ⟨b,rfl⟩ := hf y
  rw [← map_mul,C.eq,C.eq,C.eq,mul_mul_mul_comm C.e a,C.idem.eq]

theorem Component.act (s : S) (x : E) (hf : Function.Surjective f) :
    C.lift (f s*x) = s * C.lift x := by
  obtain ⟨b,rfl⟩ := hf x
  rw [← map_mul,C.eq,C.eq,mul_left_comm]

theorem Component.integral [Algebra R F] [Algebra R E] [Algebra R S]
    [IsScalarTower R F E] [IsScalarTower R F S]
    (hf : Function.Surjective f) {x : E} (hx : IsIntegral R x) :
    IsIntegral R (C.lift x) := by
  let B := Algebra.adjoin R ({x} : Set E)
  have : Module.Finite R B := Algebra.finite_adjoin_simple_of_isIntegral hx
  have h1 : C.lift 1 = C.e := by simpa using C.eq 1
  have h0 (x : E) : (1-C.e) * C.lift x = 0 := by
    rw [sub_mul,one_mul,← h1,← C.mul _ _ hf,one_mul,sub_self]
  let g : B × R →ₐ[R] S := {
    toFun := fun t => C.lift t.1.val + (1-C.e)*algebraMap R S t.2
    map_zero' := by simp
    map_one' := by simp [h1]
    map_add' := by intro a b; simp only [Prod.fst_add,Prod.snd_add,Subalgebra.coe_add,
      map_add,mul_add]; abel
    map_mul' := by
      rintro ⟨a,r⟩ ⟨b,s⟩
      change C.lift (a.val*b.val) + (1-C.e)*algebraMap R S (r*s) =
        (C.lift a.val + (1-C.e)*algebraMap R S r)*(C.lift b.val + (1-C.e)*algebraMap R S s)
      rw [C.mul _ _ hf,map_mul,add_mul,mul_add,mul_add,
        mul_left_comm (C.lift a.val) (1-C.e),← mul_assoc (1-C.e) (C.lift a.val),h0,
        mul_right_comm (1-C.e) (algebraMap R S r) (C.lift b.val),h0,
        mul_mul_mul_comm (1-C.e),C.idem.one_sub.eq]
      ring
    commutes' := by
      intro r
      change C.lift (algebraMap R E r) + (1-C.e)*algebraMap R S r = algebraMap R S r
      rw [IsScalarTower.algebraMap_apply R F E,IsScalarTower.algebraMap_apply R F S]
      have he : C.lift (algebraMap F E (algebraMap R F r)) =
          C.e * algebraMap F S (algebraMap R F r) := by rw [← f.commutes,C.eq]
      rw [he]; ring }
  let a : B := ⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩
  have h : g (a,0) = C.lift x := by change C.lift x + (1-C.e)*algebraMap R S 0 = _; simp
  rw [← h]
  exact (IsIntegral.of_finite R (a, (0 : R))).map g


end BCHM.Session1.Duality
end
