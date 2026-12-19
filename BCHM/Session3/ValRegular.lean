module

public import BCHM.Types.Valuations
import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.CodimensionOne
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint
import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-!
# Real Cartier divisors on a regular variety

The argument for prime divisors follows BCHM.Session2.DilutionRegular.
Use products of local equations with integral exponents on a finite
intersection of opens to handle arbitrary integral divisors.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Graphs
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

theorem Regular.normal (hr : Regular X) : IsNormal X.S := by
  refine ⟨fun _ => inferInstance, ?_⟩
  intro x
  have := hr x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.S.presheaf.stalk x)
  infer_instance

theorem Regular.primeCartier (hr : Regular X) (P : Prime X) : Cartier P.divisor := by
  have := hr.normal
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

theorem Regular.integralCartier (hr : Regular X) (D : Divisor X) (hD : IntegralDiv D) :
    Cartier D := by
  classical
  intro x
  choose n hn using hD
  choose V f hv hf he using fun P => hr.primeCartier P x
  let U : X.S.Opens := ⟨⋂ P ∈ D.support, (V P : Set X.S),
    isOpen_biInter_finset (fun P _ => (V P).isOpen)⟩
  have hx : x ∈ U := Set.mem_iInter₂.mpr fun P _ => hv P
  have hne (P : Prime X) (_ : P ∈ D.support) : f P ^ n P ≠ 0 := zpow_ne_zero _ (hf P)
  refine ⟨U, ∏ P ∈ D.support, f P ^ n P, hx, Finset.prod_ne_zero_iff.mpr hne, ?_⟩
  intro Q hQ
  unfold ord
  rw [Scheme.ord_prod _ _ _ hne, Int.cast_sum]
  have hm (P : Prime X) (hP : P ∈ D.support) := he P Q (Set.mem_iInter₂.mp hQ P hP)
  have eq (P : Prime X) (hP : P ∈ D.support) :
      (Scheme.ord (f P ^ n P) Q.val : ℝ) = D P * P.divisor Q := by
    rw [Scheme.ord_zpow, Int.cast_mul, ← hn, hm P hP]
    rfl
  rw [Finset.sum_congr rfl eq, Finset.sum_eq_single Q]
  · simp [Prime.divisor]
  · intro P _ hne
    simp [Prime.divisor,hne]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

theorem Regular.realCartier (hr : Regular X) (D : Divisor X) :
    RCartier D := by
  let e := D.support.equivFin
  refine ⟨_, fun i => D (e.symm i).val, fun i => (e.symm i).val.divisor,
    fun _ => hr.primeCartier _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun i => D i.val • i.val.divisor), Finset.sum_coe_sort D.support (fun i => D i • i.divisor)]
  ext P
  rw [Finset.sum_apply', Finset.sum_eq_single P]
  · simp [Prime.divisor]
  · intro Q _ hne
    simp [Prime.divisor, hne]
  · intro hP
    simp [Finsupp.notMem_support_iff.mp hP]

end BCHM.Graphs
end
end
