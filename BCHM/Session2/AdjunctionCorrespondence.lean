module
public import BCHM.Session2.AdjunctionStability
public import BCHM.Session2.AdjunctionPolynomial
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identification of a complementary module, normalized to have
minimum order one along the branch. The difference from the given
canonical divisor is principal up to the factor p−1. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Duality
open Comparison Comparison.Frobenius
variable {k : Type u} [Field k] {X : Variety k} {U : X.S.Opens} [Nonempty U]
  {S H : Type u} [CommRing S] [IsDomain S] [Field H] [Algebra S H] [IsFractionRing S H]
  [Algebra S Γ(X.S,U)] [Module.Finite S Γ(X.S,U)] [Algebra H X.F]
  [Algebra S X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F]

theorem normalize (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (P : Prime X) (hp : P.val ∈ U) :
    ∃ φ : X.F →ₗ[H] H, (∃ t, φ t ≠ 0) ∧ Minimum (complementary S Γ(X.S,U) φ) P 1 := by
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero H (one_ne_zero (α := X.F))
  obtain ⟨m,hm⟩ := minimumExists (S := S) φ ⟨_,hφ⟩ hu P hp
  have := primeStalkDVR hx P
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  let w := Graphs.germ X P.val π ^ (m-1)
  have hw : w ≠ 0 := zpow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hπ.ne_zero)
  have hwo : ord P w = m-1 := Scheme.ord_zpow_algebraMap_irreducible hπ _
  let ψ := φ.comp (LinearMap.mul H X.F w)
  have hψ (v) : v ∈ complementary S Γ(X.S,U) ψ ↔ w*v ∈ complementary S Γ(X.S,U) φ := by
    change (∀ a : Γ(X.S,U), φ (w*(v*algebraMap _ X.F a)) ∈ Set.range (algebraMap S H)) ↔
      (∀ a : Γ(X.S,U), φ (w*v*algebraMap _ X.F a) ∈ Set.range (algebraMap S H))
    simp only [mul_assoc]
  refine ⟨ψ,⟨w⁻¹,?_⟩,?_,?_⟩
  · change φ (w*w⁻¹) ≠ 0
    rwa [mul_inv_cancel₀ hw]
  · obtain ⟨v,hv,hv',ho⟩ := hm.1
    refine ⟨v/w,(hψ _).mpr ?_,div_ne_zero hv' hw,?_⟩
    · rwa [mul_div_cancel₀ _ hw]
    unfold ord at *
    rw [Scheme.ord_div _ hv' hw,ho,hwo]
    omega
  intro v hv hv'
  have h₁ := hm.2 _ ((hψ _).mp hv) (mul_ne_zero hw hv')
  unfold ord at *
  rw [Scheme.ord_mul hw hv',hwo] at h₁
  omega

variable [IsAlgClosed k] {n p : ℕ} [CharP k p] [Fact p.Prime] [IsRegularRing S]

theorem corrected (p : ℕ) [CharP k p] [Fact p.Prime] (hx : IsNormal X.S)
    (hu : IsAffineOpen U) (K : Frame X n) (P : Prime X) (hp : P.val ∈ U) (hk : K.K P = -1)
    (T : H →+ H) (hT : ∀ x t, T (x^p*t) = x*T t) (ht : ∃ t, T t ≠ 0)
    (hS : ∀ t : H, t ∈ Set.range (algebraMap S H) ↔
      ∀ s : S, T (t * algebraMap S H s) ∈ Set.range (algebraMap S H)) :
    ∃ (φ : X.F →ₗ[H] H) (D : Divisor X) (b : X.F), (∃ t, φ t ≠ 0) ∧
      IntegralDiv D ∧ D P = -1 ∧ chart hx U D = complementary S Γ(X.S,U) φ ∧
      b ≠ 0 ∧ ord P b = 0 ∧
      ∀ R : Prime X, R.val ∈ U → D R = K.K R - (p-1 : ℝ)⁻¹ * ord R b := by
  letI := X.scalars
  have : CharP X.F p := CharP.of_ringHom_of_ne_zero (algebraMap k X.F) p (Fact.out : p.Prime).ne_zero
  obtain ⟨φ,hφ,hP⟩ := normalize (S := S) (H := H) hx hu P hp
  let M := complementary S Γ(X.S,U) φ
  have hU (x t) : operator K p 1 (x^p*t) = x*operator K p 1 t :=
    by simpa using operator_mul K p 1 x t
  obtain ⟨f,hf,_⟩ := sharpTrace (p := p) hx K P 1
  obtain ⟨b,hb,he⟩ := dualTwist p (frameFinite p K) φ hφ (operator K p 1) hU ⟨f,hf⟩ T hT ht
  have hs := stable (A := Γ(X.S,U)) p φ _ hU T hS b he
  have hm (R : Prime X) (hR : R.val ∈ U) : ∃ m : ℤ, Minimum M R m :=
    minimumExists φ hφ hu R hR
  have ho (R : Prime X) (hR : R.val ∈ U) (m : ℤ) (h : Minimum M R m) :
      (ord R b : ℝ) = (p-1 : ℝ)*(K.K R + m) := by
    obtain ⟨z,hz,_⟩ := K.coeff R
    rw [hz]
    exact_mod_cast le_antisymm
      (rightOrder p hx hu K b hb hs (fun _ hv => complementaryOfLocal hx hu φ hv) hm hR h z hz)
      (leftOrder p hx hu K b hb hs hR h z hz)
  obtain ⟨B,hB,_⟩ := principalExists b hb
  let A := K.K - (p-1 : ℝ)⁻¹ • B
  let D := A.mapRange (fun x => (⌊x⌋ : ℝ)) (by simp)
  have hp1 : (p-1 : ℝ) ≠ 0 := sub_ne_zero.mpr
    (show (p : ℝ) ≠ 1 by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  have hA (R : Prime X) (hR : R.val ∈ U) (m : ℤ) (h : Minimum M R m) :
      A R = -(m : ℝ) := by
    unfold A
    rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,hB.2,
      ho R hR m h,inv_mul_cancel_left₀ hp1]
    ring
  have hD (R : Prime X) (hR : R.val ∈ U) : D R = A R := by
    obtain ⟨m,h⟩ := hm R hR
    rw [show D R = (⌊A R⌋ : ℝ) from rfl,hA R hR m h,← Int.cast_neg,Int.floor_intCast]
  have hDP : D P = -1 := by rw [hD P hp,hA P hp _ hP,Int.cast_one]
  refine ⟨φ,D,b,hφ,fun R => ⟨⌊A R⌋,rfl⟩,hDP,?_,hb,?_,?_⟩
  · ext v
    by_cases hv : v = 0
    · simp [hv]
    constructor
    · intro h
      apply complementaryOfLocal hx hu φ hv
      intro R hR
      obtain ⟨m,h₀⟩ := hm R hR
      obtain ⟨t,ht,ht',htm⟩ := h₀.1
      have h₁ := (h _ hR).resolve_left hv R (specializes_refl _)
      rw [hD R hR,hA R hR _ h₀,← sub_eq_add_neg,sub_nonneg,Int.cast_le] at h₁
      exact ⟨t,ht,ht',htm.trans_le h₁⟩
    intro h
    apply onOfOrd
    intro R hR
    obtain ⟨m,h₀⟩ := hm R hR
    rw [hD R hR,hA R hR _ h₀,← sub_eq_add_neg,sub_nonneg,Int.cast_le]
    exact h₀.2 _ h hv
  · have heq := ho P hp 1 hP
    rw [hk] at heq
    exact_mod_cast (show (ord P b : ℝ) = 0 by simpa using heq)
  · intro R hR
    rw [hD R hR]
    simp [A,hB.2]

end BCHM.Adjunction.Duality
end
