module
public import BCHM.Session4.GluePolynomial
public import BCHM.Divisors
public import BCHM.Session3.Weil
import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary.PrincipalCycle
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import StacksFrontier.AlgebraicGeometry.ProperGeomConnected.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.BPF.Patch

def ratio {K : Type u} [Field K] (n : ℕ) (x : K) : K :=
  geo n x ^ 2 / geo (2*n) x

theorem ratio_inv {K : Type u} [Field K] (n : ℕ) (x : K) (hx : x ≠ 0) :
    ratio n x = ratio n x⁻¹ := by
  rw [ratio,ratio,← geo_inv x hx n,← geo_inv x hx (2*n),mul_pow,
    Nat.mul_comm 2 n,pow_mul,mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hx))]

variable {k : Type u} [Field k] {X : Variety k}

theorem unit_period (P : Prime X) (a : X.S.presheaf.stalk P.val) :
    ∃ d : ℕ, 0 < d ∧ ∀ n, d ∣ n →
      0 = ord P (ratio n (algebraMap (X.S.presheaf.stalk P.val) X.F a)) ∧
      ratio n (algebraMap (X.S.presheaf.stalk P.val) X.F a) ≠ 0 := by
  obtain ⟨d,hd,hu⟩ := geo_period (residue _ a)
  have hg (m : ℕ) (hm : d ∣ m) :
      geo m (algebraMap (X.S.presheaf.stalk P.val) X.F a) ≠ 0 ∧
      X.S.ord (geo m (algebraMap (X.S.presheaf.stalk P.val) X.F a)) P.val = 0 := by
    have h : IsUnit (geo m a) := (residue_ne_zero_iff_isUnit _).mp
      (by rw [map_geo]; exact hu m hm)
    rw [← map_geo]
    exact ⟨Scheme.algebraMap_functionField_ne_zero h.ne_zero,Scheme.ord_algebraMap_eq_zero_of_isUnit h⟩
  refine ⟨d,hd,fun n hn => ?_⟩
  obtain ⟨h₁,h₁'⟩ := hg n hn
  obtain ⟨h₂,h₂'⟩ := hg (2*n) (dvd_mul_of_dvd_right hn 2)
  unfold ratio ord
  exact ⟨by rw [Scheme.ord_div _ (pow_ne_zero _ h₁) h₂,Scheme.ord_pow,h₁',h₂']; simp,
    div_ne_zero (pow_ne_zero _ h₁) h₂⟩

theorem prime_period (hx : IsNormal X.S) (P : Prime X) (x : X.F) :
    ∃ d : ℕ, 0 < d ∧ ∀ n, d ∣ n → 0 = ord P (ratio n x) ∧ ratio n x ≠ 0 := by
  have := primeStalkDVR hx P
  by_cases h : 0 ≤ X.S.ord x P.val
  · obtain ⟨a,rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) x).mpr h
    exact unit_period P a
  have hn : x ≠ 0 := fun he => h (by simp [he])
  obtain ⟨a,ha⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) x⁻¹).mpr
    (by rw [Scheme.ord_inv]; exact neg_nonneg.mpr (le_of_not_ge h))
  obtain ⟨d,hd,hp⟩ := unit_period P a
  exact ⟨d,hd,fun n hdn => by rw [ratio_inv n x hn,← ha]; exact hp n hdn⟩

/-- Choose one progression that controls the orders on all primes at infinity. -/
theorem common_period (hx : IsNormal X.S) (A : X.S.Opens) [Nonempty A]
    (x y : X.F) : ∃ n : ℕ, 0 < n ∧ ∀ P : Prime X, P.val ∉ A →
      0 = ord P (ratio n x) ∧ 0 = ord P (ratio n y) := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have hfinite : Set.Finite {P : Prime X | P.val ∉ A} := by
    refine ((Stacks.Chow.finite_notMem_coheight_eq_one A).preimage
      (Subtype.val_injective (p := fun x : X.S => Order.coheight x = 1)).injOn).subset ?_
    exact fun P hP => ⟨hP,P.property⟩
  choose d hd hdp using fun P => prime_period hx P x
  choose e he hep using fun P => prime_period hx P y
  let s := hfinite.toFinset
  refine ⟨∏ P ∈ s, d P * e P,Finset.prod_pos (fun P _ => Nat.mul_pos (hd P) (he P)),?_⟩
  intro P hP
  have h := Finset.dvd_prod_of_mem (fun Q => d Q * e Q) (show P ∈ s from hfinite.mem_toFinset.mpr hP)
  exact ⟨(hdp P _ ((dvd_mul_right _ _).trans h)).1,(hep P _ ((dvd_mul_left _ _).trans h)).1⟩

theorem properUnit {K : Type u} [Field K] {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S]
    (q : S ⟶ Spec (CommRingCat.of K)) [IsProper q] {a : Γ(S,⊤)} (h : a ≠ 0) : IsUnit a := by
  letI : Algebra K Γ(S,⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop).hom.toAlgebra
  have ha : _root_.IsIntegral K a := by
    rw [_root_.IsIntegral,RingHom.algebraMap_toAlgebra]
    exact Stacks.AlgebraicGeometry.ProperGeomConnected.isIntegral_toSpecΓ_algebraMap q a
  exact ha.isUnit h

end BCHM.BPF.Patch
end
