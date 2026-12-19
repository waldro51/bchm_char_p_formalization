module
public import BCHM.Session3.Lattices
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Localization.Integer

/-! Boundedness and attainment of the minimum in the canonical divisor definition. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical nonZeroDivisors
universe u
namespace BCHM

variable {k : Type u} [Field k] {n : ℕ}

section
variable {A K : Type u} [CommRing A] [IsDomain A] [Field K]
  [Algebra k K] [Algebra k A] [Algebra A K] [IsScalarTower k A K]
  [IsFractionRing A K] [Algebra.FiniteType k A]

/-- One denominator per affine open suffices for all its local rings. -/
theorem chart_denominator (ω : ⋀[K]^n (KaehlerDifferential k K)) (hω : ω ≠ 0)
    (h : Module.finrank K (⋀[K]^n (KaehlerDifferential k K)) = 1) :
    ∃ b : K, b ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra S K]
      [Algebra A S] [IsScalarTower A S K] (M : Submonoid A) [IsLocalization M S]
      (t : Fin n → S) (f : K),
      exteriorPower.ιMulti K n (fun i =>
        KaehlerDifferential.D k K (algebraMap S K (t i))) = f • ω →
      ∃ c : S, algebraMap S K c = b * f := by
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := KaehlerDifferential k A)
  let v := fun i => KaehlerDifferential.map k k A K (g i)
  choose a ha using fun s : Fin n → Fin r =>
    exists_smul_eq_of_finrank_eq_one h hω (exteriorPower.ιMulti K n (v ∘ s))
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) a
  refine ⟨algebraMap A K b.val, (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr
    (nonZeroDivisors.ne_zero b.property), ?_⟩
  intro S _ _ _ _ M _ t f hf
  have he (s : Fin n → Fin r) : ∃ c : S,
      algebraMap A K b.val • exteriorPower.ιMulti K n (v ∘ s) =
        algebraMap S K c • ω := by
    obtain ⟨u, hu⟩ := hb s
    refine ⟨algebraMap A S u, ?_⟩
    rw [← IsScalarTower.algebraMap_apply A S K, hu, Algebra.smul_def, ← ha, smul_smul]
  obtain ⟨c, hc⟩ := integral_determinants v _ ω he _
    (fun i => localized_generators M hg (t i))
  rw [hf, smul_smul] at hc
  exact ⟨c, (smul_left_injective K hω) hc.symm⟩
end

variable {X : Variety k}
attribute [local instance] Variety.scalars

theorem frameOrders_nonempty [PerfectField k] (hn : topologicalKrullDim X.S = n)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0) (P : Prime X) :
    (frameOrders P ω).Nonempty := by
  let R := X.S.presheaf.stalk P.val
  obtain ⟨t, ht⟩ := exists_nonzero_wedge (algebraMap R X.S.functionField)
    (span_fraction_derivatives (k := k)) (X.topLine n hn)
  obtain ⟨f, hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine n hn) hω
    (exteriorPower.ιMulti X.F n fun i =>
      KaehlerDifferential.D k X.F (algebraMap R X.S.functionField (t i)))
  exact ⟨ord P f, _, f, fun i => ⟨t i, rfl⟩, fun e => ht (by rw [← hf, e, zero_smul]), hf.symm, rfl⟩

theorem frameOrders_chart [PerfectField k] (hn : topologicalKrullDim X.S = n)
    (ω : ⋀[X.F]^n (KaehlerDifferential k X.F)) (hω : ω ≠ 0)
    (U : X.S.Opens) [Nonempty U] (hu : IsAffineOpen U) :
    ∃ b : X.F, ∀ P : Prime X, P.val ∈ U → ∀ z ∈ frameOrders P ω, - ord P b ≤ z := by
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  have : IsFractionRing Γ(X.S,U) X.S.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.S U hu
  have hc (z : k) : (X.S.germToFunctionField U).hom (algebraMap k Γ(X.S,U) z) =
      algebraMap k X.F z := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have : IsScalarTower k Γ(X.S,U) X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun z => (hc z).symm
  obtain ⟨b, hb, heq⟩ := chart_denominator (A := Γ(X.S,U)) ω hω (X.topLine n hn)
  refine ⟨b, ?_⟩
  rintro P hp _ ⟨t, f, ht, hf, hw, rfl⟩
  let R := X.S.presheaf.stalk P.val
  let : Algebra Γ(X.S,U) R := X.S.presheaf.algebra_section_stalk ⟨P.val,hp⟩
  have : IsScalarTower Γ(X.S,U) R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => (X.S.algebraMap_germ_eq_germToFunctionField hp x).symm
  let M := (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.primeCompl
  have : IsLocalization M R := hu.isLocalization_stalk ⟨P.val,hp⟩
  choose s hs using ht
  obtain ⟨c, hc⟩ := heq R M s f (by rw [← funext hs] at hw; exact hw)
  have hc0 : c ≠ 0 := fun h0 => mul_ne_zero hb hf (by rw [← hc, h0, map_zero])
  have hge := Scheme.ord_algebraMap_nonneg hc0
  rw [hc, Scheme.ord_mul hb hf] at hge
  change 0 ≤ ord P b + ord P f at hge
  omega

end BCHM
end
