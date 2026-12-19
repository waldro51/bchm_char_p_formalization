module

public import BCHM.Basic
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CodimensionOne
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint
public import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-!
# Real Cartier divisors on a regular variety

Pass from a local generator of a prime ideal sheaf to its rational function.
Its orders are one at the prime and zero at the other primes of the chart.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Dilution
variable {k : Type u} [Field k] {X : Variety k}

private theorem primeStalk (P Q : Prime X) :
    IdealSheafData.stalk (PrimeDivisor.ofCoheightOne P.val P.property).idealSheaf Q.val =
      IsLocalRing.maximalIdeal (X.S.presheaf.stalk Q.val) ^ (if P = Q then 1 else 0 : ℕ) := by
  by_cases h : P = Q
  · subst Q
    rw [ite_eq_left rfl, pow_one]
    exact Stacks.Divisors.stalk_vanishingIdeal_closure_singleton P.val
  · rw [ite_eq_right h, pow_zero, Ideal.one_eq_top]
    apply (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr
    intro hmem
    change Q.val ∈ ((Stacks.Chow.integralComponentAt P.val).support : Set X.S) at hmem
    rw [Stacks.Chow.coe_support_integralComponentAt] at hmem
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hmem)
    have hlt := lt_of_le_not_ge hle (fun hge => h (Subtype.ext
      ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq))
    have := Order.coheight_add_one_le hlt
    rw [P.property, Q.property] at this
    norm_num at this

private theorem stalkOrder (x : X.S) [IsDiscreteValuationRing (X.S.presheaf.stalk x)]
    (b : X.S.presheaf.stalk x) (n : ℕ)
    (hb : Ideal.span {b} = IsLocalRing.maximalIdeal (X.S.presheaf.stalk x) ^ n) :
    X.S.ord (algebraMap (X.S.presheaf.stalk x) X.S.functionField b) x = n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk x)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at hb
  obtain ⟨u, hu⟩ := hb.symm
  exact Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow b u hϖ n (by rw [← hu, mul_comm])

theorem primeCartierOnRegular (hx : IsNormal X.S)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)) (P : Prime X) :
    Cartier P.divisor := by
  have hufd : ∀ x : X.S, UniqueFactorizationMonoid (X.S.presheaf.stalk x) := by
    intro x
    have := hr x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  let Z := PrimeDivisor.ofCoheightOne P.val P.property
  have := Z.integral
  have he := isEffectiveCartierDivisor_of_codimension_one_of_uniqueFactorizationMonoid
    Z.idealSheaf Z.codimension_one (fun x _ => hufd x)
  intro x
  obtain ⟨U, hU, hxU, f, hf, hgen⟩ :=
    Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor
      Z.idealSheaf he x
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : IsDomain Γ(X.S, U) := IsIntegral.component_integral U
  refine ⟨U, X.S.germToFunctionField U f, hxU, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (Scheme.germToFunctionField_injective _ _)).mpr
      (isRegular_iff_ne_zero.mp hf)
  · intro Q hQ
    have := Stacks.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk Q.property
    have hst : IdealSheafData.stalk Z.idealSheaf Q.val =
        Ideal.span {(X.S.presheaf.germ U Q.val hQ).hom f} := by
      rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hQ, hgen, Ideal.map_span]
      simp
    unfold ord
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField _ hQ,
      stalkOrder _ _ _ (hst.symm.trans (primeStalk P Q))]
    simp [Prime.divisor, Finsupp.single_apply]

theorem realCartierOnRegular (hx : IsNormal X.S)
    (hr : ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x)) (D : Divisor X) :
    RCartier D := by
  let e := D.support.equivFin
  refine ⟨_, fun i => D (e.symm i).val, fun i => (e.symm i).val.divisor,
    fun _ => primeCartierOnRegular hx hr _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun i => D i.val • i.val.divisor), Finset.sum_coe_sort D.support (fun i => D i • i.divisor)]
  ext P
  rw [Finset.sum_apply', Finset.sum_eq_single P]
  · simp [Prime.divisor]
  · intro Q _ hne
    simp [Prime.divisor, hne]
  · intro hP
    simp [Finsupp.notMem_support_iff.mp hP]

end BCHM.Dilution
end
end
