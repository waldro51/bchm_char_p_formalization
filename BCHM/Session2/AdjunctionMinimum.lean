module
public import BCHM.Session2.AdjunctionBounds
public import BCHM.Session2.AdjunctionChart
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Codimension-one description of the complementary module. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] {X : Variety k} {U : X.S.Opens} [Nonempty U]

def Minimum (M : Submodule Γ(X.S,U) X.F) (P : Prime X) (m : ℤ) : Prop :=
  (∃ z ∈ M, z ≠ 0 ∧ ord P z = m) ∧ ∀ z ∈ M, z ≠ 0 → m ≤ ord P z

theorem clearRegular (hx : IsNormal X.S) (hu : IsAffineOpen U) {x : X.S} (hx' : x ∈ U)
    {f : X.F} (hf : Local 0 x f) :
    ∃ a b : Γ(X.S,U), x ∈ X.S.basicOpen a ∧
      algebraMap _ X.F a * f = algebraMap _ X.F b := by
  obtain ⟨a,ha,ha'⟩ := clearAt hx hu hx' f hf
  obtain ⟨b,hb⟩ := onRegular hx ha'
  exact ⟨a,b,ha,hb.symm⟩

theorem regularAtPrime (P : Prime X) {t : X.F} (h : 0 ≤ ord P t) :
    Local 0 P.val t := by
  refine .inr (fun R hR => ?_)
  obtain rfl := Comparison.samePrime hR
  simpa using (show (0 : ℝ) ≤ ord R t by exact_mod_cast h)

theorem sectionOrder {a : Γ(X.S,U)} (P : Prime X) (h : P.val ∈ X.S.basicOpen a) :
    algebraMap _ X.F a ≠ 0 ∧ ord P (algebraMap _ X.F a) = 0 := by
  change X.S.germToFunctionField U a ≠ 0 ∧ ord P (X.S.germToFunctionField U a) = 0
  refine ⟨?_,Scheme.ord_eq_zero_of_mem_basicOpen ⟨_,X.S.basicOpen_le a h⟩ h⟩
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (X.S.basicOpen_le a h)]
  exact Scheme.algebraMap_functionField_ne_zero ((X.S.mem_basicOpen a _ _).mp h).ne_zero

theorem dividesNear (hx : IsNormal X.S) (hu : IsAffineOpen U) (M : Submodule Γ(X.S,U) X.F)
    (P : Prime X) (hp : P.val ∈ U) {v t : X.F} (hv : v ∈ M) (hv' : v ≠ 0)
    (ht : t ≠ 0) (h : ord P v ≤ ord P t) :
    ∃ a : Γ(X.S,U), P.val ∈ X.S.basicOpen a ∧ a • t ∈ M := by
  have he : 0 ≤ ord P (t/v) := by unfold ord; rw [Scheme.ord_div _ ht hv'];exact sub_nonneg.mpr h
  obtain ⟨a,b,ha,hb⟩ := clearRegular hx hu hp (regularAtPrime P he)
  rw [← mul_div_assoc,div_eq_iff hv'] at hb
  refine ⟨a,ha,?_⟩
  rw [Algebra.smul_def,hb,← Algebra.smul_def]
  exact M.smul_mem b hv

variable {S H : Type u} [CommRing S] [IsDomain S] [Field H] [Algebra S H] [IsFractionRing S H]
  [Algebra S Γ(X.S,U)] [Module.Finite S Γ(X.S,U)] [Algebra H X.F]
  [Algebra S X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]

theorem minimumExists [Module.Finite H X.F] (φ : X.F →ₗ[H] H) (hφ : ∃ v, φ v ≠ 0)
    (hu : IsAffineOpen U) (P : Prime X) (hp : P.val ∈ U) :
    ∃ m : ℤ, Minimum (complementary S Γ(X.S,U) φ) P m := by
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  let M := complementary S Γ(X.S,U) φ
  obtain ⟨z,hz,hz'⟩ := complementaryNonzero (S := S) (A := Γ(X.S,U)) φ
  obtain ⟨d,hd,hd'⟩ := complementaryBounded (S := S) (A := Γ(X.S,U)) φ hφ
  let f := algebraMap Γ(X.S,U) X.F d
  have hf : f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd
  let V (i : ℤ) := ∃ v ∈ M, v ≠ 0 ∧ ord P v = i
  have hb (i : ℤ) (h : V i) : -ord P f ≤ i := by
    obtain ⟨v,hv,hv',rfl⟩ := h
    obtain ⟨a,ha⟩ := hd' v hv
    have h0 : Local 0 P.val (f*v) := by rw [← show algebraMap _ X.F a = f*v from ha];exact onSection a _ hp
    have h₁ := h0.resolve_left (mul_ne_zero hf hv') P (specializes_refl _)
    unfold ord at h₁ ⊢
    rw [Scheme.ord_mul hf hv',Finsupp.zero_apply,add_zero] at h₁
    have h₂ : 0 ≤ Scheme.ord f P.val + Scheme.ord v P.val := by exact_mod_cast h₁
    omega
  obtain ⟨m,hm,hm'⟩ := Int.exists_least_of_bdd (P := V) ⟨_,hb⟩ ⟨_,z,hz,hz',rfl⟩
  exact ⟨m,hm,fun v hv hv' => hm' _ ⟨v,hv,hv',rfl⟩⟩

theorem complementaryOfLocal [IsRegularRing S] (hx : IsNormal X.S)
    (hu : IsAffineOpen U) (φ : X.F →ₗ[H] H) {t : X.F} (ht : t ≠ 0)
    (h : ∀ (P : Prime X), P.val ∈ U →
      ∃ v ∈ complementary S Γ(X.S,U) φ, v ≠ 0 ∧ ord P v ≤ ord P t) :
    t ∈ complementary S Γ(X.S,U) φ := by
  refine complementaryLocal φ t fun J hJ hj => ?_
  obtain ⟨x,he⟩ := hu.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(X.S,U))
  have hj' : (hu.primeIdealOf ⟨x.val,x.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal he
  rw [← hj',affineHeight hu] at hj
  have hv : ∃ v ∈ complementary S Γ(X.S,U) φ, v ≠ 0 ∧ Local 0 x.val (t/v) := by
    by_cases h0 : ∃ P : Prime X, P.val ⤳ x.val
    · obtain ⟨P,hP⟩ := h0
      have heq : P.val = x.val := by
        by_contra hn
        have hlt := Order.coheight_add_one_le (show x.val < P.val from
          lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hP,fun h' =>
            hn (hP.antisymm (Scheme.le_iff_specializes.mp h')).eq⟩)
        rw [P.property] at hlt
        norm_num at hlt
        exact hj.not_ge hlt
      obtain ⟨v,hv,hv',hv''⟩ := h P (heq.symm ▸ x.property)
      refine ⟨v,hv,hv',heq ▸ regularAtPrime P ?_⟩
      unfold ord
      rw [Scheme.ord_div _ ht hv']
      exact sub_nonneg.mpr hv''
    obtain ⟨v,hv,hv'⟩ := complementaryNonzero (S := S) (A := Γ(X.S,U)) φ
    exact ⟨v,hv,hv',.inr fun P hP => (h0 ⟨P,hP⟩).elim⟩
  obtain ⟨v,hv,hv',hv''⟩ := hv
  obtain ⟨a,b,ha,hb⟩ := clearRegular hx hu x.property hv''
  rw [← mul_div_assoc,div_eq_iff hv'] at hb
  refine ⟨a,hj' ▸ (hu.mem_basicOpen_iff_notMem_primeIdealOf x a).mp ha,?_⟩
  rw [Algebra.smul_def,hb,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hv

end BCHM.Adjunction.Duality
end
