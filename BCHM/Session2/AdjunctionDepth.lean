module
public import BCHM.Session2.AdjunctionKoszul
public import StacksFrontier.RingTheory.RegularLocalRing.Basic
public import StacksFrontier.RingTheory.Serre.Defs
public import StacksFrontier.RingTheory.Depth.Localization
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Tactic.NormNum

/-! Choose denominators away from associated primes. The resulting
triple is regular even after raising all three entries to the requested
power. -/
@[expose] public noncomputable section
open IsLocalRing Module
open scoped Classical Pointwise
universe u
namespace BCHM.Adjunction.Patch

variable {S : Type u} [CommRing S] [IsNoetherianRing S]
variable {J : Ideal S} {M : Type u} [AddCommGroup M] [Module S M] [Module.Finite S M]

def DepthAt (J : Ideal S) (M : Type u) [AddCommGroup M] [Module S M] (n : ℕ) : Prop :=
  ∀ p : PrimeSpectrum S, J ≤ p.asIdeal →
    (n : ℕ∞) ≤ Module.depth (Localization.AtPrime p.asIdeal)
      (maximalIdeal (Localization.AtPrime p.asIdeal)) (LocalizedModule p.asIdeal.primeCompl M)

theorem DepthAt.element {n : ℕ} (h : DepthAt J M (n+1)) (q : ℕ) :
    ∃ x ∈ J, IsSMulRegular M (x^q) := by
  have he : ∃ x ∈ J, IsSMulRegular M x := by
    refine (Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le J M
      (associatedPrimes.finite S M)).mpr fun p hp hle => ?_
    let P : PrimeSpectrum S := ⟨p,hp.isPrime⟩
    exact ((Nat.cast_pos.mpr n.succ_pos).trans_le (h P hle)).ne'
      ((Module.depth_localized_eq_zero_iff P).mpr hp)
  obtain ⟨x,hx,hreg⟩ := he
  refine ⟨x,hx,?_⟩
  induction q with
  | zero => rw [pow_zero]; exact fun a b h => by simpa using h
  | succ q ih =>
    intro a b hab
    change x^(q+1) • a = x^(q+1) • b at hab
    rw [pow_succ',mul_smul,mul_smul] at hab
    exact ih (hreg hab)

theorem DepthAt.quotient {n : ℕ} (h : DepthAt J M (n+1)) (x : S) (hx : x ∈ J)
    (hreg : IsSMulRegular M x) : DepthAt J (QuotSMulTop x M) n := by
  intro P hp
  let p := P.asIdeal
  let T := Localization.AtPrime p
  let N := LocalizedModule p.primeCompl M
  let g := LocalizedModule.mkLinearMap p.primeCompl M
  let r := algebraMap S T x
  have hm : r ∈ maximalIdeal T := (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p x).mpr (hp hx)
  have hloc : IsSMulRegular N r := IsSMulRegular.of_isLocalizedModule T p.primeCompl g hreg
  have hsub : Submodule.localized' T p.primeCompl g (x • (⊤ : Submodule S M))
      = r • (⊤ : Submodule T N) := by
    rw [← Submodule.ideal_span_singleton_smul,Submodule.localized'_smul,Submodule.localized'_top,
      ← Submodule.ideal_span_singleton_smul r ⊤]
    congr 1
    rw [Ideal.span,Submodule.localized'_span]
    simp [r]
  let φ : QuotSMulTop x M →ₗ[S] QuotSMulTop r N :=
    ((Submodule.quotEquivOfEq _ _ hsub).restrictScalars S).toLinearMap ∘ₗ
      Submodule.toLocalizedQuotient' T p.primeCompl g (x • (⊤ : Submodule S M))
  have : IsLocalizedModule p.primeCompl φ :=
    IsLocalizedModule.of_linearEquiv p.primeCompl _
      ((Submodule.quotEquivOfEq _ _ hsub).restrictScalars S)
  let e : LocalizedModule p.primeCompl (QuotSMulTop x M) ≃ₗ[T] QuotSMulTop r N :=
    LinearEquiv.extendScalarsOfIsLocalization p.primeCompl T
      (IsLocalizedModule.linearEquiv p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl (QuotSMulTop x M)) φ)
  have hd := h P hp
  change ((n+1 : ℕ) : ℕ∞) ≤ Module.depth T (maximalIdeal T) N at hd
  rw [← (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
    (maximalIdeal T) N).1 r hm hloc,Nat.cast_add,Nat.cast_one] at hd
  change (n : ℕ∞) ≤ Module.depth T (maximalIdeal T)
    (LocalizedModule p.primeCompl (QuotSMulTop x M))
  rw [Module.depth_eq_depth_of_linearEquiv _ e]
  exact (WithTop.add_le_add_iff_right (z := (1 : ℕ∞)) ENat.one_ne_top).mp hd

private theorem quotientZero (x : S) (m : M) :
    Submodule.Quotient.mk m = (0 : QuotSMulTop x M) ↔ ∃ n, x • n = m := by
  rw [Submodule.Quotient.mk_eq_zero,Submodule.mem_smul_pointwise_iff_exists]
  simp

private theorem regularOfQuotients [IsDomain S] (a b c : S) (ha : IsSMulRegular S a)
    (hb : IsSMulRegular (QuotSMulTop a S) b)
    (hc : IsSMulRegular (QuotSMulTop b (QuotSMulTop a S)) c) : Regular a b c := by
  let f := Submodule.mkQ (a • (⊤ : Submodule S S))
  let g := Submodule.mkQ (b • (⊤ : Submodule S (QuotSMulTop a S)))
  have hf (x : S) : f x = 0 ↔ ∃ y, a*y=x := quotientZero a x
  have hf' (x : S) : f (a*x) = 0 := (hf _).mpr ⟨x,rfl⟩
  have hg (x : QuotSMulTop a S) : g x = 0 ↔ ∃ y, b • y = x := quotientZero b x
  refine ⟨fun h => one_ne_zero (ha (show a • (1 : S) = a • (0 : S) by rw [h,zero_smul,zero_smul])),?_,?_⟩
  · rintro x ⟨y,hy⟩
    have hzero : f x = 0 := hb (by
      change b • f x = b • (0 : QuotSMulTop a S)
      rw [smul_zero,← map_smul,smul_eq_mul,hy,hf'])
    obtain ⟨z,hz⟩ := (hf _).mp hzero
    exact ⟨z,hz.symm⟩
  intro x u v he
  have hzero : g (f x) = 0 := hc (by
    change c • g (f x) = c • (0 : QuotSMulTop b (QuotSMulTop a S))
    rw [smul_zero,← map_smul,← map_smul,smul_eq_mul,he,map_sub,hf',zero_sub,map_neg]
    rw [show g (f (b*v)) = 0 from (hg _).mpr ⟨f v,by rw [← map_smul,smul_eq_mul]⟩,neg_zero])
  obtain ⟨y,hy⟩ := (hg _).mp hzero
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective _ y
  have hy' : f (x-b*z) = 0 := by rw [map_sub,← smul_eq_mul b,map_smul]; exact sub_eq_zero.mpr hy.symm
  obtain ⟨u,hu⟩ := (hf _).mp hy'
  exact ⟨u,-z,by rw [hu,mul_neg,sub_neg_eq_add,sub_add_cancel]⟩

theorem regularPowers [IsDomain S] [IsRegularRing S] (J : Ideal S)
    (hJ : ∀ p : PrimeSpectrum S, J ≤ p.asIdeal → 3 ≤ p.asIdeal.height) (q : ℕ)
    (a : S) (ha : a ∈ J) (ha0 : a ≠ 0) :
    ∃ b ∈ J, ∃ c ∈ J, Regular (a^q) (b^q) (c^q) := by
  have h : DepthAt J S 3 := by
    intro P hp
    let p := P.asIdeal
    let T := Localization.AtPrime p
    let e : LocalizedModule p.primeCompl S ≃ₗ[T] T :=
      LinearEquiv.extendScalarsOfIsLocalization p.primeCompl T
        (IsLocalizedModule.linearEquiv p.primeCompl
          (LocalizedModule.mkLinearMap p.primeCompl S) (Algebra.linearMap S T))
    change ((3 : ℕ) : ℕ∞) ≤ Module.depth T (maximalIdeal T) (LocalizedModule p.primeCompl S)
    rw [Module.depth_eq_depth_of_linearEquiv _ e]
    apply WithBot.coe_le_coe.mp
    have hd : ((Module.depth T (maximalIdeal T) T : ℕ∞) : WithBot ℕ∞) = ringKrullDim T :=
      (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay T).2
    rw [hd,IsLocalization.AtPrime.ringKrullDim_eq_height p T]
    exact WithBot.coe_le_coe.mpr (by simpa using hJ P hp)
  by_cases hq : q = 0
  · subst q
    exact ⟨0,J.zero_mem,0,J.zero_mem,by
      simp only [pow_zero]
      exact ⟨one_ne_zero,fun _ _ => one_dvd _,fun x _ _ _ => ⟨x,0,by simp⟩⟩⟩
  have hra : IsSMulRegular S (a^q) := IsSMulRegular.of_ne_zero (pow_ne_zero q ha0)
  have h' := h.quotient _ (J.pow_mem_of_mem ha q (Nat.pos_of_ne_zero hq)) hra
  obtain ⟨b,hb,hrb⟩ := h'.element q
  have h'' := h'.quotient _ (J.pow_mem_of_mem hb q (Nat.pos_of_ne_zero hq)) hrb
  obtain ⟨c,hc,hrc⟩ := h''.element q
  exact ⟨b,hb,c,hc,regularOfQuotients _ _ _ hra hrb hrc⟩

end BCHM.Adjunction.Patch
end
