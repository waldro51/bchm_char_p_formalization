module
public import BCHM.Session2.AdjunctionPower
public import BCHM.Session2.AdjunctionPairing
public import BCHM.Session2.AdjunctionSaturated
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Tactic.Ring

/-! The complementary module of an affine normal domain over a
Noether normalization. Its membership is detected in codimension one,
and by the images under the transpose of Frobenius. -/
@[expose] public noncomputable section
open IsLocalRing Module
open scoped Classical Pointwise
universe u
namespace BCHM.Adjunction.Duality
open Patch
variable {S H A L : Type u} [CommRing S] [IsDomain S] [Field H]
  [CommRing A] [IsDomain A] [Field L] [Algebra S H] [IsFractionRing S H]
  [Algebra S A] [Algebra A L] [Algebra H L]
  [Algebra S L] [IsScalarTower S A L] [IsScalarTower S H L]

def complementary (S A : Type u) [CommRing S] [CommRing A] [Algebra S H] [Algebra A L]
    (φ : L →ₗ[H] H) : Submodule A L where
  carrier := {v | ∀ a : A, φ (v * algebraMap A L a) ∈ Set.range (algebraMap S H)}
  zero_mem' := by intro a; exact ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy a
    obtain ⟨u,hu⟩ := hx a
    obtain ⟨v,hv⟩ := hy a
    exact ⟨u+v,by rw [map_add,hu,hv,add_mul,map_add]⟩
  smul_mem' := by
    intro a x hx y
    rw [Algebra.smul_def,mul_comm (algebraMap A L a),mul_assoc,← map_mul]
    exact hx (a*y)

theorem compatibility (x : S) :
    algebraMap H L (algebraMap S H x) = algebraMap A L (algebraMap S A x) := by
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

theorem stable (p : ℕ)
    (φ : L →ₗ[H] H) (U : L →+ L) (hU : ∀ x t, U (x^p*t) = x*U t)
    (T : H →+ H) (hT : ∀ t : H, t ∈ Set.range (algebraMap S H) ↔
      ∀ s : S, T (t * algebraMap S H s) ∈ Set.range (algebraMap S H))
    (b : L) (hb : ∀ t, φ (U (b*t)) = T (φ t)) (v : L) :
    v ∈ complementary S A φ ↔ ∀ x : A, U (b*v*algebraMap A L x) ∈ complementary S A φ := by
  constructor
  · intro hv x a
    have ht := (hT _).mp (hv (x*a^p)) 1
    rw [map_one,mul_one,← hb,map_mul (algebraMap A L),map_pow (algebraMap A L)] at ht
    rw [mul_comm _ (algebraMap A L a),← hU,
      show (algebraMap A L a)^p * (b*v*algebraMap A L x) =
        b * (v * (algebraMap A L x * (algebraMap A L a)^p)) by ring]
    exact ht
  intro h a
  apply (hT _).mpr
  intro s
  have hu := h (a*algebraMap S A s) 1
  rw [map_one,mul_one,map_mul (algebraMap A L),mul_assoc b,hb] at hu
  rw [mul_comm,← smul_eq_mul,← map_smul,Algebra.smul_def,compatibility (A := A),mul_comm,
    mul_assoc v]
  exact hu

private theorem denominator [IsRegularRing S] [IsNoetherianRing S] (J : Ideal S)
    (hJ : ∀ p : PrimeSpectrum S, J ≤ p.asIdeal → 2 ≤ p.asIdeal.height)
    (t : H) (ht : ∀ a ∈ J, (algebraMap S H a)*t ∈ Set.range (algebraMap S H)) :
    t ∈ Set.range (algebraMap S H) := by
  have h : DepthAt J S 2 := by
    intro P hp
    let p := P.asIdeal
    let T := Localization.AtPrime p
    let e : LocalizedModule p.primeCompl S ≃ₗ[T] T :=
      LinearEquiv.extendScalarsOfIsLocalization p.primeCompl T
        (IsLocalizedModule.linearEquiv p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl S) (Algebra.linearMap S T))
    change ((2 : ℕ) : ℕ∞) ≤ Module.depth T (maximalIdeal T) (LocalizedModule p.primeCompl S)
    rw [Module.depth_eq_depth_of_linearEquiv _ e]
    apply WithBot.coe_le_coe.mp
    have hd : ((Module.depth T (maximalIdeal T) T : ℕ∞) : WithBot ℕ∞) = ringKrullDim T :=
      (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay T).2
    rw [hd,IsLocalization.AtPrime.ringKrullDim_eq_height p T]
    exact WithBot.coe_le_coe.mpr (by simpa using hJ P hp)
  obtain ⟨a,ha,ha'⟩ := h.element 1
  rw [pow_one] at ha'
  obtain ⟨b,hb,hb'⟩ := (h.quotient a ha ha').element 1
  rw [pow_one] at hb'
  obtain ⟨x,hx⟩ := ht a ha
  obtain ⟨y,hy⟩ := ht b hb
  have eq : b*x = a*y := IsFractionRing.injective S H (by rw [map_mul,hx,map_mul,hy]; ring)
  let f := Submodule.mkQ (a • (⊤ : Submodule S S))
  have hf (z : S) : f z = 0 ↔ ∃ w, a*w=z := by
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_smul_pointwise_iff_exists]
    simp
  have hzero : f x = 0 := hb' (by
    change b • f x = b • (0 : QuotSMulTop a S)
    rw [smul_zero,← map_smul,smul_eq_mul,eq]
    exact (hf _).mpr ⟨y,rfl⟩)
  obtain ⟨z,rfl⟩ := (hf _).mp hzero
  have ha0 : a ≠ 0 := fun he => one_ne_zero (ha'
    (show a • (1 : S) = a • (0 : S) by rw [he,zero_smul,zero_smul]))
  rw [map_mul] at hx
  exact ⟨z,mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr ha0) hx⟩

theorem complementaryLocal [Module.Finite S A] [IsRegularRing S] [IsNoetherianRing S]
    (φ : L →ₗ[H] H) (v : L)
    (hl : ∀ P : Ideal A, P.IsPrime → P.height < 2 →
      ∃ a ∉ P, a • v ∈ complementary S A φ) :
    v ∈ complementary S A φ := by
  let I : Ideal A :=
    { carrier := {a | a • v ∈ complementary S A φ}
      zero_mem' := by simp
      add_mem' := fun hx hy => by rw [Set.mem_setOf_eq,add_smul]; exact Submodule.add_mem _ hx hy
      smul_mem' := fun a x hx => by rw [Set.mem_setOf_eq,smul_eq_mul,mul_smul]; exact Submodule.smul_mem _ _ hx }
  let J := I.under S
  have hJ (P : PrimeSpectrum S) (hP : J ≤ P.asIdeal) : 2 ≤ P.asIdeal.height := by
    obtain ⟨Q,hQ,hQ',hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ I hP
    have hQ'' : 2 ≤ Q.height := by
      by_contra! hlt
      obtain ⟨a,ha,hx⟩ := hl Q hQ' hlt
      exact ha (hQ (show a ∈ I from hx))
    let H := PrimeSpectrum.comap (algebraMap S A)
    have hm : StrictMono H := by
      intro A' B' h
      exact Ideal.IsIntegral.under_lt_under (R := S) (I := A'.asIdeal) (J := B'.asIdeal) h
    have e : H ⟨Q,hQ'⟩ = P := PrimeSpectrum.ext hq
    rw [← e,PrimeSpectrum.height_eq_orderHeight]
    rw [← show (⟨Q,hQ'⟩ : PrimeSpectrum A).asIdeal = Q from rfl, PrimeSpectrum.height_eq_orderHeight] at hQ''
    exact hQ''.trans (Order.height_le_height_apply_of_strictMono H hm ⟨Q,hQ'⟩)
  intro x
  apply denominator J hJ
  intro s hs
  have hm : algebraMap S A s • v ∈ complementary S A φ := hs
  rw [← smul_eq_mul,← map_smul,Algebra.smul_def,compatibility (A := A),← mul_assoc,
    ← Algebra.smul_def]
  exact hm x

end BCHM.Adjunction.Duality
end
