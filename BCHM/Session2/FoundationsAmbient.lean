module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The field of the generic projection

Use independent coefficients T over k, and embed F[T] in F(Z)(T).
The extra variable Z records the homogeneous degree. Over k(T) this
increases transcendence degree by one.
-/

@[expose] public noncomputable section
open Algebra MvPolynomial
open scoped Classical
universe u

namespace BCHM.Foundations.Projection
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
    {ξ : Type} [Fintype ξ] {d : ℕ}

/-- Data used from the extension to the generic coefficient field. -/
structure Ambient (k F : Type u) [Field k] [Field F] [Algebra k F]
    (ξ : Type) (d : ℕ) where
  (K : Type u)
  (L : Type u)
  [fieldK : Field K]
  [fieldL : Field L]
  [algL : Algebra k L]
  [algK : Algebra K L]
  j : F →ₐ[k] L
  v : MvPolynomial ξ F →+* L
  v_inj : Function.Injective v
  constants : ∀ x, v (C x) = j x
  ground : ∀ p : MvPolynomial ξ k,
    v (MvPolynomial.map (algebraMap k F) p) ∈ Set.range (algebraMap K L)
  z : L
  nz : z ≠ 0
  rank : ((d+1 : ℕ) : Cardinal.{u}) ≤ trdeg K L
  generated : ∀ B : Subalgebra K L, (∀ x, IsAlgebraic B (j x)) → IsAlgebraic B z →
    Algebra.IsAlgebraic B L

attribute [instance] Ambient.fieldK Ambient.fieldL Ambient.algL Ambient.algK

theorem frac_rank (k : Type u) [Field k] (ξ : Type) [Fintype ξ] :
    trdeg k (FractionRing (MvPolynomial ξ k)) = (Fintype.card ξ : Cardinal.{u}) := by
  let P := MvPolynomial ξ k
  let K := FractionRing P
  have halg : Algebra.IsAlgebraic P K := by
    constructor
    intro x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective P x
    rw [div_eq_mul_inv]
    exact (isAlgebraic_algebraMap a).mul (isAlgebraic_algebraMap b).inv
  rw [← trdeg_add_eq k P (A := K),trdeg_eq_zero (R := P) (A := K),add_zero]
  simp [P,Cardinal.mk_fintype]

def ambient (hd : trdeg k F = (d : Cardinal.{u})) : Ambient k F ξ d := by
  let P := MvPolynomial ξ k
  let R := MvPolynomial ξ (RatFunc F)
  let K := FractionRing P
  let L := FractionRing R
  let e := algebraMap R L
  have he : Function.Injective e := IsFractionRing.injective R L
  let v := e.comp (MvPolynomial.map RatFunc.C : MvPolynomial ξ F →+* R)
  have hv : Function.Injective v := he.comp (MvPolynomial.map_injective _ RatFunc.C_injective)
  let j : F →ₐ[k] L := IsScalarTower.toAlgHom k F L
  let z := e (C RatFunc.X)
  let u := v.comp (MvPolynomial.map (algebraMap k F) : P →+* _)
  have hu : Function.Injective u := hv.comp (MvPolynomial.map_injective _ (algebraMap k F).injective)
  let θ : K →+* L := IsFractionRing.lift hu
  let : Algebra K L := θ.toAlgebra
  have hθ (p : P) : algebraMap K L (algebraMap P K p) = u p :=
    IsFractionRing.lift_algebraMap hu p
  have hC (x : F) : v (C x) = j x := by
    unfold v
    rw [RingHom.comp_apply,map_C]
    rfl
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k P K x,hθ]
    change _ = v (MvPolynomial.map (algebraMap k F) (C x))
    rw [map_C,hC,j.commutes]
  refine {
    K := K
    L := L
    j := j
    v := v
    z := z
    v_inj := hv
    constants := hC
    ground := fun p => ⟨_,hθ p⟩
    nz := ?_
    rank := ?_
    generated := ?_ }
  · exact (map_ne_zero_iff _ he).mpr ((map_ne_zero_iff _ (C_injective ξ (RatFunc F))).mpr RatFunc.X_ne_zero)
  · have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective _ _).mpr θ.injective
    have hr := trdeg_le_of_injective (IsScalarTower.toAlgHom k R L) he
    rw [← trdeg_add_eq k K (A := L),show trdeg k K = (Fintype.card ξ : Cardinal.{u}) from frac_rank k ξ] at hr
    have hz : (1 : Cardinal.{u}) ≤ trdeg F (RatFunc F) :=
      Cardinal.one_le_iff_pos.mpr (trdeg_pos F _)
    rw [← trdeg_add_eq k (RatFunc F) (A := R),← trdeg_add_eq k F (A := RatFunc F),hd] at hr
    have hh := (add_le_add (add_le_add le_rfl hz) le_rfl).trans hr
    simp only [R,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Cardinal.lift_natCast] at hh
    rw [add_comm (Fintype.card ξ : Cardinal.{u})] at hh
    push_cast
    exact (Cardinal.add_nat_le_add_nat_iff _).mp hh
  · intro B hF hZ
    have hc (t : F) : IsAlgebraic B (e (C (RatFunc.C t))) := by
      have h := hF t
      rw [← hC] at h
      rw [show v (C t) = e (C (RatFunc.C t)) from congrArg e (MvPolynomial.map_C RatFunc.C t)] at h
      exact h
    have hp (p : Polynomial F) : IsAlgebraic B
        (e (C (algebraMap (Polynomial F) (RatFunc F) p))) := by
      induction p using Polynomial.induction_on' with
      | add p q h g => rw [map_add,map_add,map_add]; exact h.add g
      | monomial m t =>
        rw [RatFunc.algebraMap_monomial,map_mul,map_mul,map_pow,map_pow]
        exact (hc t).mul (hZ.pow m)
    have ht (t : RatFunc F) : IsAlgebraic B (e (C t)) := by
      induction t using RatFunc.induction_on with
      | f p q _ =>
        change IsAlgebraic B ((e.comp C) (_ / _))
        rw [map_div₀,div_eq_mul_inv]
        exact (hp p).mul (hp q).inv
    have hx (i : ξ) : IsAlgebraic B (e (MvPolynomial.X i)) := by
      have h : algebraMap K L (algebraMap P K (MvPolynomial.X i)) = e (MvPolynomial.X i) := by
        rw [hθ]
        unfold u v
        rw [RingHom.comp_apply,map_X,RingHom.comp_apply]
        exact congrArg e (MvPolynomial.map_X RatFunc.C i)
      rw [← h]
      exact isAlgebraic_algebraMap (⟨_, B.algebraMap_mem _⟩ : B)
    have ha (a : R) : IsAlgebraic B (e a) := by
      induction a using MvPolynomial.induction_on with
      | C t => exact ht t
      | add a b h g => rw [map_add]; exact h.add g
      | mul_X a i h => rw [map_mul]; exact h.mul (hx i)
    constructor
    intro x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
    rw [div_eq_mul_inv]
    exact (ha _).mul (ha _).inv

end BCHM.Foundations.Projection
