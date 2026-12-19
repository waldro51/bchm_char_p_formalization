module
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Trace.Quotient
public import BCHM.Session2.AdjunctionPairChart
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A calculation of the contribution of one point to the trace
of a finite algebra over a characteristic-zero field. We only need
that its multiplicity is a positive integer. -/
@[expose] public noncomputable section
open Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
variable {F K B : Type u} [Field F] [Field K] [CommRing B] [Algebra F K]
  [Algebra F B] [Module.Finite F K] [Module.Finite F B]

theorem nilTrace (F : Type u) [Field F] [Algebra F B] [Module.Finite F B]
    {a : B} (ha : IsNilpotent a) : Algebra.trace F B a = 0 := by
  rw [Algebra.trace_apply]
  exact isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent
    (ha.map (Algebra.lmul F B)))

theorem traceQuotient (F : Type u) [Field F] [Algebra F B] [Module.Finite F B]
    (I : Ideal B) {a : B} (ha : ∀ b ∈ I, a*b=0) :
    Algebra.trace F B a = Algebra.trace F (B ⧸ I) (Ideal.Quotient.mk I a) := by
  let q := (Ideal.Quotient.mkₐ F I).toLinearMap
  let r : (B ⧸ I) →ₗ[F] B := (I.restrictScalars F).liftQ
    (LinearMap.mul F B a) (fun b hb => ha b hb)
  have h : q.comp r = Algebra.lmul F (B ⧸ I) (Ideal.Quotient.mk I a) := by
    ext x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact map_mul (Ideal.Quotient.mk I) a x
  have he : r.comp q = Algebra.lmul F B a := rfl
  rw [Algebra.trace_apply,Algebra.trace_apply,← h,← he]
  exact LinearMap.trace_comp_comm' q r

theorem traceFibre [CharZero F] (p : B →ₐ[F] K) (hp : Function.Surjective p)
    (hn : IsNilpotent (RingHom.ker p)) :
    ∃ d : ℕ, 0 < d ∧ ∀ a : B, Algebra.trace F B a = d • Algebra.trace F K (p a) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hp
  let s := Algebra.FormallySmooth.lift (RingHom.ker p) hn e.symm.toAlgHom
  have hs (a : B) : s (p a) - a ∈ RingHom.ker p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact (Algebra.FormallySmooth.mk_lift _ hn _ (p a)).trans
      (Ideal.quotientKerAlgEquivOfSurjective_symm_apply hp a)
  let : Algebra K B := s.toAlgebra
  have : IsScalarTower F K B := IsScalarTower.of_algebraMap_eq fun x => (s.commutes x).symm
  have : Module.Finite K B := .of_restrictScalars_finite F K B
  have : Nontrivial B := p.toRingHom.domain_nontrivial
  refine ⟨finrank K B,finrank_pos,fun a => ?_⟩
  have h : IsNilpotent (s (p a) - a) := by
    obtain ⟨n,h⟩ := hn
    have hm := Ideal.pow_mem_pow (hs a) n
    rw [h] at hm
    exact ⟨n,hm⟩
  have h' := nilTrace F h
  rw [map_sub,sub_eq_zero] at h'
  rw [← h',← Algebra.trace_trace (S := K)]
  change Algebra.trace F K (Algebra.trace K B (algebraMap K B (p a))) = _
  rw [Algebra.trace_algebraMap,map_nsmul]

theorem traceMultiplicity [CharZero F] (p : B →ₐ[F] K) (hp : Function.Surjective p) :
    ∃ d : ℕ, 0 < d ∧ ∀ a : B, (∀ b, p b = 0 → IsNilpotent (a*b)) →
      Algebra.trace F B a = d • Algebra.trace F K (p a) := by
  let P := RingHom.ker p
  have : IsArtinianRing B := isArtinian_of_tower F inferInstance
  let f : ℕ →o (Submodule B B)ᵒᵈ := ⟨fun n => OrderDual.toDual (P^n),
    fun _ _ h => Ideal.pow_le_pow_right h⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes f
  let I := P^(n+1)
  have hi : I ≤ P := Ideal.pow_le_self (Nat.succ_ne_zero _)
  have hI : I ≤ P • I := by
    have he : I = P^(n+1+1) := (hn (n+1) (by omega)).symm.trans (hn (n+1+1) (by omega))
    rw [pow_succ'] at he
    exact he.le
  obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    P I (IsNoetherian.noetherian _) hI
  let q := Ideal.Quotient.mk I
  let g := Ideal.Quotient.liftₐ I p (fun a ha => hi ha)
  have hg (a) : g (q a) = p a := rfl
  have hgs : Function.Surjective g := fun y => by
    obtain ⟨a,rfl⟩ := hp y
    exact ⟨q a,rfl⟩
  have hgn : IsNilpotent (RingHom.ker g) := by
    have he : RingHom.ker g ≤ P.map q := by
      intro y hy
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.mem_map_of_mem q (show a ∈ P from hy)
    refine ⟨n+1,le_bot_iff.mp ((Ideal.pow_right_mono he (n+1)).trans ?_)⟩
    rw [← Ideal.map_pow]
    exact Ideal.map_le_iff_le_comap.mpr (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  obtain ⟨d,hd,he⟩ := traceFibre g hgs hgn
  refine ⟨d,hd,fun a ha => ?_⟩
  have hr0 : p (r-1) = 0 := hr
  have hr1 : p r = 1 := by simpa only [map_sub,map_one,sub_eq_zero] using hr0
  have h := nilTrace F (ha _ hr0)
  rw [mul_sub,mul_one,map_sub,sub_eq_zero] at h
  rw [← h,traceQuotient F I (fun b hb => by
      rw [mul_assoc,show r*b=0 from hr' b hb,mul_zero]),he]
  change d • Algebra.trace F K (p (a*r)) = _
  rw [map_mul,hr1,mul_one]

end BCHM.Adjunction.Tame
end

/-! Reduction of a finite trace at a height-one prime.
In characteristic zero the radical of the trace pairing of a fibre
is its nilradical, including when the fibre is nonreduced. -/
@[expose] public noncomputable section
open Module Algebra.TensorProduct IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Adjunction.Tame

theorem traceRadical {F B : Type u} [Field F] [CharZero F] [CommRing B] [Algebra F B]
    [Module.Finite F B] (x : B) (h : ∀ y : B, Algebra.trace F B (x*y) = 0) :
    IsNilpotent x := by
  have : IsArtinianRing B := isArtinian_of_tower F inferInstance
  obtain ⟨n,y,hy⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : B)
  change x^(n+1)*y = x^n * 1 at hy
  rw [mul_one,pow_succ,mul_assoc] at hy
  have H (i : ℕ) : x^(n+1) * (x*y)^i = x^(n+1) := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ (x*y),← mul_assoc,ih,pow_succ',mul_assoc,hy]
  let e := (x*y)^(n+1)
  have he : IsIdempotentElem e := by
    change e * e = e
    have hm : e = x^(n+1)*y^(n+1) := mul_pow _ _ _
    calc e * e = x^(n+1)*y^(n+1)*e := congrArg (· * e) hm
         _ = x^(n+1)*e*y^(n+1) := mul_right_comm _ _ _
         _ = e := (congrArg (· * y^(n+1)) (H (n+1))).trans hm.symm
  have h₀ : Algebra.trace F B e = 0 := by
    unfold e
    rw [pow_succ',mul_assoc,h]
  have h₁ := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (he.map (Algebra.lmul F B)) h₀
  have he0 : e = 0 := by
    simpa using DFunLike.congr_fun h₁ (1 : B)
  refine ⟨n+1,?_⟩
  exact (H (n+1)).symm.trans (by rw [show (x*y)^(n+1)=0 from he0,mul_zero])

variable {S A : Type u} [CommRing S] [CommRing A] [Algebra S A]
  (I : Ideal S) [I.IsPrime]

theorem fibreNil (a : A) :
    IsNilpotent (1 ⊗ₜ[S] a : I.Fiber A) ↔
      ∀ J : Ideal A, J.IsPrime → J.under S = I → a ∈ J := by
  let e := PrimeSpectrum.primesOverOrderIsoFiber S A I
  rw [← mem_nilradical,PrimeSpectrum.nilradical_eq_iInf,Submodule.mem_iInf]
  constructor
  · intro h J hJ he
    let j : I.primesOver A := ⟨J,hJ,⟨he.symm⟩⟩
    have hh : a ∈ (e.symm (e j)).val := h (e j)
    rwa [e.symm_apply_apply] at hh
  intro h j
  exact h (e.symm j).val (e.symm j).property.1 (e.symm j).property.2.over.symm

theorem fieldDenominator (t : I.ResidueField) :
    ∃ s ∉ I, ∃ r : S, t * algebraMap S I.ResidueField s = algebraMap S I.ResidueField r := by
  obtain ⟨⟨r,s⟩,h⟩ := IsLocalization.surj (nonZeroDivisors (S ⧸ I)) t
  obtain ⟨s,hs⟩ := s
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact ⟨s,mt Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hs),r,h⟩

theorem overField {B C : Type u} [CommRing B] [CommRing C]
    [Algebra S B] [Algebra S C] [Algebra I.ResidueField B] [Algebra I.ResidueField C]
    [IsScalarTower S I.ResidueField B] [IsScalarTower S I.ResidueField C]
    (e : B ≃+* C) (h : ∀ r : S, e (algebraMap S B r) = algebraMap S C r) :
    ∀ t : I.ResidueField, e (algebraMap _ B t) = algebraMap _ C t := by
  intro t
  obtain ⟨s,hs,r,hr⟩ := fieldDenominator I t
  have h' (x : S) : e (algebraMap _ B (algebraMap S I.ResidueField x)) =
      algebraMap _ C (algebraMap S I.ResidueField x) := by
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,h]
  have hu := (isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hs)).map
    (algebraMap I.ResidueField C)
  apply hu.mul_right_cancel
  rw [← map_mul,hr,← h' s,← map_mul,← map_mul,hr,h']

variable [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S]
  [IsDomain A] [IsIntegrallyClosed A] [Module.Finite S A] [Module.IsTorsionFree S A]

theorem fibreTrace (hi : I.height = 1) (a : A) :
    Algebra.trace I.ResidueField (I.Fiber A) (1 ⊗ₜ[S] a) =
      algebraMap S I.ResidueField (Algebra.intTrace S A a) := by
  let T := Localization.AtPrime I
  let B := Localization (Algebra.algebraMapSubmonoid A I.primeCompl)
  have : IsDiscreteValuationRing T := by
    have h : IsNoetherianRing T ∧ IsLocalRing T ∧ IsDomain T ∧ IsIntegrallyClosed T ∧
        ringKrullDim T = 1 :=
      ⟨inferInstance,inferInstance,inferInstance,
        isIntegrallyClosed_of_isLocalization _ _ I.primeCompl_le_nonZeroDivisors,by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height I,hi];rfl⟩
    obtain ⟨_,hd⟩ := ((isDiscreteValuationRing_tfae T).out 5 1).mp h
    exact hd
  have hB : Algebra.algebraMapSubmonoid A I.primeCompl ≤ nonZeroDivisors A :=
    Submonoid.map_le_of_le_comap _ (I.primeCompl_le_nonZeroDivisors.trans
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective S A)))
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization _ _ hB
  let E := B ⧸ (maximalIdeal T).map (algebraMap T B)
  letI : Algebra A (I.Fiber A) := rightAlgebra
  let e : I.Fiber A ≃ₐ[A] E := Ideal.Fiber.algEquivQuotient I
  have he : ∀ x : S, e.toRingEquiv (algebraMap S (I.Fiber A) x) = algebraMap S E x := by
    intro x
    rw [IsScalarTower.algebraMap_apply S A (I.Fiber A),IsScalarTower.algebraMap_apply S A E]
    exact e.commutes _
  letI : Algebra I.ResidueField E := (inferInstance : Algebra (T ⧸ maximalIdeal T) E)
  have : IsScalarTower S I.ResidueField E := by
    change IsScalarTower S (T ⧸ maximalIdeal T) E
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq S T (T ⧸ _),IsScalarTower.algebraMap_eq S T E,
      ← RingHom.comp_assoc,← IsScalarTower.algebraMap_eq T]
  let d : I.Fiber A ≃ₐ[I.ResidueField] E :=
    AlgEquiv.ofCommutes e.toRingEquiv (overField I e.toRingEquiv he)
  rw [← Algebra.trace_eq_of_algEquiv d]
  change Algebra.trace (T ⧸ maximalIdeal T) E (e (algebraMap A (I.Fiber A) a)) = _
  rw [e.commutes,IsScalarTower.algebraMap_apply A B E,Ideal.Quotient.algebraMap_eq,
    Algebra.trace_quotient_mk,← Algebra.intTrace_eq_trace,
    ← Algebra.intTrace_eq_of_isLocalization S A I.primeCompl a]
  rfl

end BCHM.Adjunction.Tame
end

/-! The trace detects the radical of an extended height-one prime,
and the contribution of one branch is its field trace with a fixed
positive multiplicity. -/
@[expose] public noncomputable section
open Module Algebra.TensorProduct
open scoped Classical TensorProduct
universe u
namespace BCHM.Adjunction.Tame
variable {S A : Type u} [CommRing S] [CommRing A] [Algebra S A]
  (I : Ideal S) [I.IsPrime]

theorem fibreFraction (v : I.Fiber A) :
    ∃ s ∉ I, ∃ a : A, algebraMap S I.ResidueField s • v = 1 ⊗ₜ[S] a := by
  obtain ⟨s,hs,a,ha⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I v
  exact ⟨s,hs,a,by rwa [algebraMap_smul]⟩

variable [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S]
  [IsDomain A] [IsIntegrallyClosed A] [Module.Finite S A] [Module.IsTorsionFree S A]

theorem primeTrace [CharZero I.ResidueField] (hi : I.height = 1) (a : A) :
    (∀ b : A, Algebra.intTrace S A (a*b) ∈ I) ↔
      ∀ J : Ideal A, J.IsPrime → J.under S = I → a ∈ J := by
  rw [← fibreNil I]
  constructor
  · intro h
    apply traceRadical (F := I.ResidueField)
    intro y
    obtain ⟨s,hs,b,hb⟩ := fibreFraction I y
    have hs₀ : algebraMap S I.ResidueField s ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp hs
    apply mul_left_cancel₀ hs₀
    rw [mul_zero,← smul_eq_mul,← map_smul,← mul_smul_comm,hb,tmul_mul_tmul,one_mul,
      fibreTrace I hi,Ideal.algebraMap_residueField_eq_zero]
    exact h b
  intro h b
  rw [← Ideal.algebraMap_residueField_eq_zero (I := I),← fibreTrace I hi]
  apply nilTrace
  rw [fibreNil]
  intro J hJ he
  exact Ideal.mul_mem_right b J ((fibreNil I a).mp h J hJ he)

variable {K : Type u} [Field K] [Algebra I.ResidueField K] [Module.Finite I.ResidueField K]

theorem ontoField {F B : Type u} [Field F] [CommRing B] [Algebra F B] [Algebra F K]
    [Module.Finite F K] (p : B →ₐ[F] K)
    (h : ∀ x : K, ∃ a b : B, p b ≠ 0 ∧ p b*x = p a) :
    Function.Surjective p := by
  intro x
  obtain ⟨a,b,hb,he⟩ := h x
  have : IsArtinianRing p.range := isArtinian_of_tower F inferInstance
  let t : p.range := ⟨p b,b,rfl⟩
  have ht : t ≠ 0 := fun h => hb (congrArg Subtype.val h)
  obtain ⟨⟨w,c,rfl⟩,hw⟩ := (IsArtinianRing.isField_of_isDomain p.range).mul_inv_cancel ht
  have hbc : p b*p c = 1 := congrArg Subtype.val hw
  exact ⟨a*c,by rw [map_mul,← he,mul_right_comm,hbc,one_mul]⟩

theorem branchTrace [CharZero I.ResidueField] (hi : I.height = 1) (ρ : A →+* K)
    (hρ : ∀ s, ρ (algebraMap S A s) = algebraMap I.ResidueField K (algebraMap S I.ResidueField s))
    (hh : ∀ x : K, ∃ a b : A, ρ b ≠ 0 ∧ ρ b*x = ρ a) :
    ∃ d : ℕ, 0 < d ∧ ∀ a : A, (∀ J : Ideal A, J.IsPrime → J.under S = I →
      J ≠ RingHom.ker ρ → a ∈ J) →
      algebraMap S I.ResidueField (Algebra.intTrace S A a) =
      d • Algebra.trace I.ResidueField K (ρ a) := by
  let : Algebra S K := ((algebraMap I.ResidueField K).comp (algebraMap S I.ResidueField)).toAlgebra
  have : IsScalarTower S I.ResidueField K := IsScalarTower.of_algebraMap_eq' rfl
  let r : A →ₐ[S] K := { ρ with commutes' := hρ }
  let p : I.Fiber A →ₐ[I.ResidueField] K := AlgHom.liftEquiv S I.ResidueField A K r
  have hp (a : A) : p (1 ⊗ₜ[S] a) = ρ a := (AlgHom.liftEquiv_tmul _ _ _).trans (one_smul _ _)
  have hs : Function.Surjective p := by
    apply ontoField
    intro x
    obtain ⟨a,b,hb,h⟩ := hh x
    exact ⟨1 ⊗ₜ[S] a,1 ⊗ₜ[S] b,by rwa [hp],by rwa [hp,hp]⟩
  obtain ⟨d,hd,he⟩ := traceMultiplicity p hs
  refine ⟨d,hd,fun a ha => ?_⟩
  rw [← fibreTrace I hi,← hp a]
  apply he
  intro y hy
  obtain ⟨s,hs,b,hb⟩ := fibreFraction I y
  have hs₀ : algebraMap S I.ResidueField s ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp hs
  have hb' : ρ b = 0 := by rw [← hp,← hb,map_smul,hy,smul_zero]
  have hnil : IsNilpotent ((1 ⊗ₜ[S] (a*b)) : I.Fiber A) := by
    rw [fibreNil]
    intro J hJ hj
    by_cases h : J = RingHom.ker ρ
    · rw [h]
      exact Ideal.mul_mem_left _ a hb'
    exact Ideal.mul_mem_right b J (ha J hJ hj h)
  have h₀ : IsNilpotent (algebraMap S I.ResidueField s • ((1 ⊗ₜ[S] a)*y)) := by
    rwa [← mul_smul_comm,hb,tmul_mul_tmul,one_mul]
  rw [Algebra.smul_def] at h₀
  have hu := (isUnit_iff_ne_zero.mpr hs₀).map (algebraMap I.ResidueField (I.Fiber A))
  obtain ⟨n,hn⟩ := h₀
  exact ⟨n,(hu.pow n).mul_left_cancel (by rw [← mul_pow,hn,mul_zero])⟩

end BCHM.Adjunction.Tame
end

/-! A residue trace is detected by its values on the branch ring. -/
@[expose] public noncomputable section
open Module
open scoped Classical TensorProduct
universe u
namespace BCHM.Adjunction.Tame
variable {S A K : Type u} [CommRing S] [CommRing A] [Algebra S A] [Field K]
  (I : Ideal S) [I.IsPrime] [Algebra I.ResidueField K] [Module.Finite I.ResidueField K]

theorem branchFraction (ρ : A →+* K)
    (hρ : ∀ s, ρ (algebraMap S A s) = algebraMap I.ResidueField K (algebraMap S I.ResidueField s))
    (hh : ∀ x : K, ∃ a b : A, ρ b ≠ 0 ∧ ρ b*x = ρ a)
    (x : K) :
    ∃ s ∉ I, ∃ a : A, algebraMap S I.ResidueField s • x = ρ a := by
  let : Algebra S K := ((algebraMap I.ResidueField K).comp (algebraMap S I.ResidueField)).toAlgebra
  have : IsScalarTower S I.ResidueField K := IsScalarTower.of_algebraMap_eq' rfl
  let r : A →ₐ[S] K := { ρ with commutes' := hρ }
  let p : I.Fiber A →ₐ[I.ResidueField] K := AlgHom.liftEquiv S I.ResidueField A K r
  have hp (a : A) : p (1 ⊗ₜ[S] a) = ρ a := (AlgHom.liftEquiv_tmul _ _ _).trans (one_smul _ _)
  have hs : Function.Surjective p := by
    apply ontoField
    intro x
    obtain ⟨a,b,hb,h⟩ := hh x
    exact ⟨1 ⊗ₜ[S] a,1 ⊗ₜ[S] b,by rwa [hp],by rwa [hp,hp]⟩
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨s,hs,a,ha⟩ := fibreFraction I y
  exact ⟨s,hs,a,by rw [← map_smul,ha,hp]⟩

theorem detect [CharZero I.ResidueField] (ρ : A →+* K)
    (hρ : ∀ s, ρ (algebraMap S A s) = algebraMap I.ResidueField K (algebraMap S I.ResidueField s))
    (hh : ∀ x : K, ∃ a b : A, ρ b ≠ 0 ∧ ρ b*x = ρ a)
    {d : ℕ} (hd : 0 < d) {η : K} (hη : η ≠ 0) {x y : K}
    (h : ∀ a : A, d • Algebra.trace I.ResidueField K (η*(x*ρ a)) =
      d • Algebra.trace I.ResidueField K (η*(y*ρ a))) : x = y := by
  by_contra hn
  obtain ⟨s,hs,a,ha⟩ := branchFraction I ρ hρ hh (η*(x-y))⁻¹
  have ht := sub_eq_zero.mpr (h a)
  rw [← smul_sub,← map_sub,← mul_sub,← sub_mul,← mul_assoc,← ha,mul_smul_comm,
    mul_inv_cancel₀ (mul_ne_zero hη (sub_ne_zero.mpr hn)),← Algebra.algebraMap_eq_smul_one,
    Algebra.trace_algebraMap,nsmul_eq_mul,nsmul_eq_mul] at ht
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (mul_ne_zero
    (Nat.cast_ne_zero.mpr finrank_pos.ne') (mt Ideal.algebraMap_residueField_eq_zero.mp hs)) ht

end BCHM.Adjunction.Tame
end

/-! Complementary elements for the ordinary trace.
For a prime over a height-one equation q, the condition is that qv
vanishes at that prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
section
variable {S A H L : Type u} [CommRing S] [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S]
  [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra S A]
  [Module.Finite S A] [Module.IsTorsionFree S A]
  [Field H] [Field L] [Algebra S H] [IsFractionRing S H]
  [Algebra A L] [IsFractionRing A L] [Algebra H L] [Module.Finite H L]
  [Algebra S L] [IsScalarTower S A L] [IsScalarTower S H L]

theorem traceDivision (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H L] [Module.Finite H L] [IsScalarTower S H L]
    (I : Ideal S) [I.IsPrime] [CharZero I.ResidueField] (hi : I.height = 1)
    (q : S) (hq : I = Ideal.span {q}) (b : A) {v : L}
    (hb : algebraMap S L q * v = algebraMap A L b) :
    v ∈ complementary S A (Algebra.trace H L) ↔
    ∀ J : Ideal A, J.IsPrime → J.under S = I → b ∈ J := by
  have hq0 : q ≠ 0 := fun h => I.ne_bot_of_height_eq_one hi (by rw [hq,h,Ideal.span_singleton_zero])
  have hn : algebraMap S H q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr hq0
  rw [← primeTrace I hi]
  apply forall_congr'
  intro a
  have he : algebraMap S H q * Algebra.trace H L (v*algebraMap A L a) =
      algebraMap S H (Algebra.intTrace S A (b*a)) := by
    rw [Algebra.algebraMap_intTrace (L := L),map_mul (algebraMap A L),← hb, mul_assoc,
      IsScalarTower.algebraMap_apply S H L,← Algebra.smul_def (algebraMap S H q),map_smul,smul_eq_mul]
  rw [hq,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r,IsFractionRing.injective S H (by rw [map_mul (algebraMap S H),hr,he])⟩
  rintro ⟨r,hr⟩
  rw [hr,map_mul (algebraMap S H)] at he
  exact ⟨r,(mul_left_cancel₀ hn he).symm⟩

theorem commonSection (S : Type u) [CommRing S] [Algebra S A] [Module.Finite S A]
    (I : Ideal S) [I.IsPrime] (v : L)
    (h : ∀ J : Ideal A, J.IsPrime → J.under S = I →
      ∃ a ∉ J, ∃ b : A, algebraMap A L a * v = algebraMap A L b) :
    ∃ s ∉ I, ∃ b : A, algebraMap A L (algebraMap S A s) * v = algebraMap A L b := by
  let J : Ideal A := {
    carrier := {a | ∃ b : A, algebraMap A L a * v = algebraMap A L b}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro a b ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y,by rw [map_add,add_mul,hx,hy,map_add]⟩
    smul_mem' := by
      rintro a b ⟨x,hx⟩
      exact ⟨a*x,by rw [smul_eq_mul,map_mul,mul_assoc,hx,map_mul]⟩ }
  have hn : ¬ J.under S ≤ I := by
    intro hle
    obtain ⟨T,ht,ht',he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ J hle
    obtain ⟨a,ha,ha'⟩ := h T ht' he
    exact ha (ht (show a ∈ J from ha'))
  obtain ⟨s,hs,hs'⟩ := Set.not_subset.mp hn
  exact ⟨s,hs',hs⟩
end

variable {k : Type u} [Field k] {X : Variety k} {U : X.S.Opens} [Nonempty U]

theorem sectionPositive (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (P : Prime X) (hp : P.val ∈ U) (a : Γ(X.S,U)) (ha : algebraMap _ X.F a ≠ 0) :
    a ∈ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal ↔ 1 ≤ ord P (algebraMap _ X.F a) := by
  have := primeStalkDVR hx P
  change _ ↔ 1 ≤ Scheme.ord (X.S.germToFunctionField U a) P.val
  change X.S.germToFunctionField U a ≠ 0 at ha
  rw [← X.S.algebraMap_germ_eq_germToFunctionField hp] at ha ⊢
  have h₀ : X.S.presheaf.germ _ _ hp a ≠ 0 := fun h => ha (by rw [h,map_zero])
  rw [← Scheme.mem_maximalIdeal_iff_one_le_ord h₀,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,
    ← X.S.mem_basicOpen a _ hp,hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨P.val,hp⟩ a,not_not]

theorem primePoint (hu : IsAffineOpen U) (J : Ideal Γ(X.S,U)) [J.IsPrime] (hj : J.height = 1) :
    ∃ P : Prime X, ∃ hp : P.val ∈ U, J = (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal := by
  obtain ⟨x,he⟩ := hu.isoSpec.hom.surjective (⟨J,inferInstance⟩ : PrimeSpectrum Γ(X.S,U))
  have h : (hu.primeIdealOf ⟨x.val,x.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal he
  rw [← h,affineHeight hu] at hj
  exact ⟨⟨_,hj⟩,x.property,h.symm⟩

end BCHM.Adjunction.Tame
end

/-! A height-one test for the ordinary complementary module
of a finite polynomial projection from a normal chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X : Variety k} {U : X.S.Opens} [Nonempty U]
  {S H : Type u} [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S]
  [UniqueFactorizationMonoid S] [Field H]
  [Algebra S H] [IsFractionRing S H] [Algebra S Γ(X.S,U)]
  [Module.Finite S Γ(X.S,U)] [Module.IsTorsionFree S Γ(X.S,U)]
  [Algebra S X.F] [Algebra H X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F]

theorem traceOrders (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H X.F] [IsScalarTower S H X.F] [Module.Finite H X.F]
    (hch : ∀ (I : Ideal S) [I.IsPrime], CharZero I.ResidueField)
    (hx : IsNormal X.S) (hu : IsAffineOpen U) {v : X.F} (hv : v ≠ 0) :
    v ∈ complementary S Γ(X.S,U) (Algebra.trace H X.F) ↔
      ∀ P : Prime X, ∀ hp : P.val ∈ U, ∀ q : S,
        (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = Ideal.span {q} →
        1 ≤ ord P (algebraMap S X.F q * v) := by
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have : IsIntegrallyClosed Γ(X.S,U) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hx ⟨U,hu⟩ ‹Nonempty U›
  let M := complementary S Γ(X.S,U) (Algebra.trace H X.F)
  have qnz (I : Ideal S) [I.IsPrime] (hi : I.height = 1)
      (q : S) (hq : I = Ideal.span {q}) : algebraMap S X.F q ≠ 0 := by
    have hn : q ≠ 0 := fun h => I.ne_bot_of_height_eq_one hi (by rw [hq,h,Ideal.span_singleton_zero])
    rw [IsScalarTower.algebraMap_apply S H X.F]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr hn)
  constructor
  · intro h P hp q hq
    let J := (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal
    let I := J.under S
    have hi : I.height = 1 := (heightUnder S J).trans ((affineHeight hu P.val hp).trans P.property)
    have := hch I
    by_contra! hbad
    let f := algebraMap S X.F q * v
    have hf : f ≠ 0 := mul_ne_zero (qnz I hi q hq) hv
    have hf' : 0 ≤ ord P f⁻¹ := by
      change ord P f < 1 at hbad
      unfold ord at *
      rw [Scheme.ord_inv]
      omega
    obtain ⟨a,b,ha,hb⟩ := clearRegular hx hu hp (regularAtPrime P hf')
    have he : algebraMap S X.F q * (b • v) = algebraMap _ X.F a := by
      rw [Algebra.smul_def,← hb,mul_left_comm,← mul_assoc]
      have hq₀ := qnz I hi q hq
      unfold f
      field_simp
    have h' := (traceDivision H I hi q hq a he).mp (M.smul_mem b h)
    exact ((hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨P.val,hp⟩ a).mp ha) (h' J inferInstance rfl)
  intro h
  refine complementaryOfLocal hx hu _ hv ?_
  intro P hp
  let J := (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal
  let I := J.under S
  have hi : I.height = 1 := (heightUnder S J).trans ((affineHeight hu P.val hp).trans P.property)
  have := hch I
  obtain ⟨q,hq⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hi).principal
  let f := algebraMap S X.F q * v
  have hf : f ≠ 0 := mul_ne_zero (qnz I hi q hq) hv
  have point (T : Ideal Γ(X.S,U)) (hT : T.IsPrime) (he : T.under S = I) :
      ∃ R : Prime X, ∃ hR : R.val ∈ U, T = (hu.primeIdealOf ⟨R.val,hR⟩).asIdeal ∧ 1 ≤ ord R f := by
    obtain ⟨R,hR,hRT⟩ := primePoint hu T ((heightUnder S T).symm.trans
      ((congrArg Ideal.height he).trans hi))
    exact ⟨R,hR,hRT,h R hR q (by rw [← hRT,he,hq])⟩
  obtain ⟨s,hs,b,hb⟩ := commonSection S I f (by
    intro T hT he
    obtain ⟨R,hR,hRT,ho⟩ := point T hT he
    obtain ⟨a,b,ha,hb⟩ := clearRegular hx hu hR (regularAtPrime R (zero_le_one.trans ho))
    exact ⟨a,by rw [hRT];exact (hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨R.val,hR⟩ a).mp ha,b,hb⟩)
  let a := algebraMap S Γ(X.S,U) s
  let u := algebraMap _ X.F a
  have unit (R : Prime X) (hR : R.val ∈ U)
      (he : (hu.primeIdealOf ⟨R.val,hR⟩).asIdeal.under S = I) :
      u ≠ 0 ∧ ord R u = 0 := by
    apply sectionOrder
    apply (hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨R.val,hR⟩ a).mpr
    exact fun ha => hs (he ▸ (show s ∈ (hu.primeIdealOf ⟨R.val,hR⟩).asIdeal.under S from ha))
  obtain ⟨hu₀,huo⟩ := unit P hp rfl
  change u*f = _ at hb
  refine ⟨u*v,?_,mul_ne_zero hu₀ hv,?_⟩
  · have he : algebraMap S X.F q * (u*v) = algebraMap _ X.F b :=
      (mul_left_comm _ _ _).trans hb
    apply (traceDivision H I hi q hq b he).mpr
    intro T hT heT
    obtain ⟨R,hR,hRT,ho⟩ := point T hT heT
    have h₀ := (unit R hR (by rw [← hRT,heT])).2
    rw [hRT,sectionPositive hx hu R hR b (hb.symm.trans_ne (mul_ne_zero hu₀ hf)),← hb]
    unfold ord at *
    rwa [Scheme.ord_mul hu₀ hf,h₀,zero_add]
  unfold ord at *
  rw [Scheme.ord_mul hu₀ hv,huo,zero_add]

end BCHM.Adjunction.Tame
end

/-! The weighted trace tests a canonical section on a chart.
Divisibility by the base equation on the branch ideal allows one
additional simple pole. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X : Variety k} {U : X.S.Opens} [Nonempty U]
  {S H : Type u} [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S]
  [UniqueFactorizationMonoid S] [Field H]
  [Algebra S H] [IsFractionRing S H] [Algebra S Γ(X.S,U)]
  [Module.Finite S Γ(X.S,U)] [Module.IsTorsionFree S Γ(X.S,U)]
  [Algebra S X.F] [Algebra H X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F]

def volumeOrder (S : Type u) [CommRing S] [Algebra S Γ(X.S,U)] [Algebra S X.F]
    (hu : IsAffineOpen U) (C : Divisor X) (γ : X.F) : Prop :=
  ∀ P : Prime X, ∀ hp : P.val ∈ U, ∀ q : S,
    (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = Ideal.span {q} →
    (ord P (algebraMap S X.F q) : ℝ) + ord P γ = C P + 1

theorem projectionNonzero (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H X.F] [IsScalarTower S H X.F] (hu : IsAffineOpen U) (P : Prime X)
    (hp : P.val ∈ U) (q : S) (hq : (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = Ideal.span {q}) :
    algebraMap S X.F q ≠ 0 := by
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have hi := (heightUnder S (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal).trans
    ((affineHeight hu P.val hp).trans P.property)
  have hn : q ≠ 0 := fun h => (Ideal.ne_bot_of_height_eq_one hi)
    (by rw [hq,h,Ideal.span_singleton_zero])
  rw [IsScalarTower.algebraMap_apply S H X.F]
  exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective S H)).mpr hn)

theorem weightedTrace (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H X.F] [IsScalarTower S H X.F] [Module.Finite H X.F]
    (hch : ∀ (I : Ideal S) [I.IsPrime], CharZero I.ResidueField)
    (hx : IsNormal X.S) (hu : IsAffineOpen U) {C : Divisor X}
    {γ : X.F} (hγ : γ ≠ 0) (ho : volumeOrder S hu C γ) (z : X.F) :
    γ*z ∈ complementary S Γ(X.S,U) (Algebra.trace H X.F) ↔ z ∈ chart hx U C := by
  by_cases hz : z = 0
  · simp [hz]
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have aux (P : Prime X) (hp : P.val ∈ U) (q : S)
      (hq : (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = Ideal.span {q}) :
      1 ≤ ord P (algebraMap S X.F q*(γ*z)) ↔ 0 ≤ (ord P z:ℝ)+C P := by
    have h := ho P hp q hq
    have hq0 := projectionNonzero H hu P hp q hq
    unfold ord at *
    rw [Scheme.ord_mul hq0 (mul_ne_zero hγ hz),Scheme.ord_mul hγ hz,
      ← Int.cast_le (R := ℝ),Int.cast_one,Int.cast_add,Int.cast_add]
    constructor <;> intro ha <;> linarith only [h,ha]
  rw [traceOrders H hch hx hu (mul_ne_zero hγ hz)]
  constructor
  · intro h
    apply onOfOrd
    intro P hp
    have hi := (heightUnder S (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal).trans
      ((affineHeight hu P.val hp).trans P.property)
    obtain ⟨q,hq⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hi).principal
    exact (aux P hp q hq).mp (h P hp q hq)
  intro h P hp q hq
  exact (aux P hp q hq).mpr ((h _ hp).resolve_left hz P (specializes_refl _))

theorem poleFromTrace (H : Type u) [Field H] [Algebra S H] [IsFractionRing S H]
    [Algebra H X.F] [IsScalarTower S H X.F] [Module.Finite H X.F]
    (hch : ∀ (I : Ideal S) [I.IsPrime], CharZero I.ResidueField)
    (hx : IsNormal X.S) (hu : IsAffineOpen U) {C : Divisor X}
    {γ : X.F} (hγ : γ ≠ 0) (ho : volumeOrder S hu C γ)
    {Y : Variety k} {P : Prime X} (ν : Normalization P Y)
    [Nonempty (ν.ι ⁻¹ᵁ U)] (hp : P.val ∈ U)
    (q : S) (hq : (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = Ideal.span {q})
    (z : X.F) (h : ∀ a : Γ(X.S,U), branchMap ν U a = 0 →
      ∃ r : S, Algebra.trace H X.F (algebraMap S X.F q*γ*(z*algebraMap _ X.F a)) =
        algebraMap S H r ∧ r ∈ Ideal.span {q}) :
    z ∈ chart hx U (C+P.divisor) := by
  by_cases hz : z = 0
  · rw [hz];exact Submodule.zero_mem _
  have hn := projectionNonzero H hu P hp q hq
  have hn' : algebraMap S H q ≠ 0 := fun he => hn (by
    rw [IsScalarTower.algebraMap_apply S H X.F,he,map_zero])
  have hm : IntegralDiv (-P.divisor) := fun R => by
    obtain ⟨i,hi⟩ := primeIntegral P R
    exact ⟨-i,by simp [hi]⟩
  rw [← sub_neg_eq_add]
  apply chartTest hx hu hm C z hz
  intro t ht
  have he : t ∈ chart hx U 0 :=
    fun y hy => localMono (neg_nonpos.mpr (primeEffective P)) (ht _ hy)
  obtain ⟨a,rfl⟩ := onRegular hx he
  have ha : branchMap ν U a = 0 := restrictUnique (restrictChart ν U a)
    ((chartKernel hx ν hp (D := 0) rfl he).mpr (by simpa using ht))
  apply (weightedTrace H hch hx hu hγ ho _).mp
  intro b
  obtain ⟨r,hr,hr'⟩ := h (a*b) (by rw [map_mul,ha,zero_mul])
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp hr'
  refine ⟨s,?_⟩
  apply mul_left_cancel₀ hn'
  rw [← map_mul,← hs,← hr,← smul_eq_mul (algebraMap S H q),← map_smul,Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply,map_mul (algebraMap Γ(X.S,U) X.F)]
  congr 1
  change _ * _ * (z*(_ * _)) = _ * (γ*(z*algebraMap _ X.F a)*_)
  ring

end BCHM.Adjunction.Tame
end

/-! Comparison of the two ordinary traces via the simple pole. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Comparison.Frobenius Duality
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X} {ν : Normalization P Y} {U : X.S.Opens} [Nonempty U] [Nonempty (ν.ι ⁻¹ᵁ U)]
  {S H : Type u} [CommRing S] [IsDomain S] [IsRegularRing S] [IsIntegrallyClosed S]
  [UniqueFactorizationMonoid S] [Field H]
  [Algebra S H] [IsFractionRing S H] [Algebra S Γ(X.S,U)]
  [Module.Finite S Γ(X.S,U)] [Module.IsTorsionFree S Γ(X.S,U)]
  [Algebra S X.F] [Algebra H X.F] [IsScalarTower S Γ(X.S,U) X.F] [IsScalarTower S H X.F]
  [Module.Finite H X.F]

theorem branchKernel (hu : IsAffineOpen U) (hp : P.val ∈ U) :
    RingHom.ker (branchMap ν U) = (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal := by
  rw [← affineKer ν hu hp]
  ext a
  rw [RingHom.mem_ker,RingHom.mem_ker]
  exact map_eq_zero_iff _ (Y.S.germToFunctionField_injective _)

theorem chartContribution (hu : IsAffineOpen U) (hx : IsNormal X.S)
    [IsIntegrallyClosed Γ(X.S,U)] (hp : P.val ∈ U) (I : Ideal S) [I.IsPrime] (hi : I.height = 1)
    (hI : (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal.under S = I)
    (z : X.F) (w : Y.F) (hzw : RestrictsFunction ν.ι z w)
    (hz : ∀ R : Prime X, ∀ hR : R.val ∈ U,
      (hu.primeIdealOf ⟨R.val,hR⟩).asIdeal.under S = I →
      0 ≤ ord R z ∧ (R ≠ P → 1 ≤ ord R z))
    (π : S →+* I.ResidueField) [Algebra I.ResidueField Y.F]
    (hρ : ∀ s, branchMap ν U (algebraMap _ _ s) = algebraMap _ Y.F (π s))
    (d : ℕ) (hd : ∀ a : Γ(X.S,U), (∀ J : Ideal Γ(X.S,U), J.IsPrime → J.under S = I →
      J ≠ RingHom.ker (branchMap ν U) → a ∈ J) →
      π (Algebra.intTrace S Γ(X.S,U) a) = d • Algebra.trace I.ResidueField Y.F (branchMap ν U a))
    (hπ : ∀ r, π r = 0 ↔ r ∈ I)
    (r : S) (hr : Algebra.trace H X.F z = algebraMap S H r) :
    π r = d • Algebra.trace I.ResidueField Y.F w := by
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  have point (T : Ideal Γ(X.S,U)) (hT : T.IsPrime) (he : T.under S = I) :
      ∃ R : Prime X, ∃ hR : R.val ∈ U, T = (hu.primeIdealOf ⟨R.val,hR⟩).asIdeal ∧
        0 ≤ ord R z ∧ (R ≠ P → 1 ≤ ord R z) := by
    obtain ⟨R,hR,hRT⟩ := primePoint hu T ((heightUnder S T).symm.trans
      ((congrArg Ideal.height he).trans hi))
    exact ⟨R,hR,hRT,hz R hR (by rw [← hRT,he])⟩
  obtain ⟨s,hs,b,hb⟩ := commonSection S I z (by
    intro T hT he
    obtain ⟨R,hR,hRT,ho,_⟩ := point T hT he
    obtain ⟨a,b,ha,hb⟩ := clearRegular hx hu hR (regularAtPrime R ho)
    exact ⟨a,by rw [hRT];exact (hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨R.val,hR⟩ a).mp ha,b,hb⟩)
  have hbs : branchMap ν U b = algebraMap _ Y.F (π s)*w := by
    rw [← hρ]
    have h := restrictMul (restrictChart ν U (algebraMap _ _ s)) hzw
    change RestrictsFunction ν.ι (algebraMap _ X.F (algebraMap S Γ(X.S,U) s)*z) _ at h
    rw [hb] at h
    exact restrictUnique (restrictChart ν U b) h
  have hbr : Algebra.intTrace S Γ(X.S,U) b = s*r := by
    apply IsFractionRing.injective S H
    rw [Algebra.algebraMap_intTrace (L := X.F),← hb,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S H X.F,← Algebra.smul_def,map_smul,smul_eq_mul,hr,map_mul (algebraMap S H)]
  have h₁ := hd b (by
    intro T hT he hn
    rw [branchKernel hu hp] at hn
    obtain ⟨R,hR,hRT,_,ho⟩ := point T hT he
    have hRP : R ≠ P := fun he => hn (by subst R; exact hRT)
    have hu' : R.val ∈ X.S.basicOpen (algebraMap S Γ(X.S,U) s) := by
      apply (hu.mem_basicOpen_iff_notMem_primeIdealOf ⟨R.val,hR⟩ _).mpr
      rw [← hRT]
      exact fun h => hs (he ▸ (show s ∈ T.under S from h))
    obtain ⟨hu₀,huo⟩ := sectionOrder R hu'
    have ho' := ho hRP
    have hz₀ : z ≠ 0 := fun h => by simp [ord,h] at ho'
    rw [hRT,sectionPositive hx hu R hR b (hb.symm.trans_ne (mul_ne_zero hu₀ hz₀)),← hb]
    unfold ord at *
    rwa [Scheme.ord_mul hu₀ hz₀,huo,zero_add])
  rw [hbr,map_mul,hbs,← Algebra.smul_def,map_smul,smul_eq_mul,← mul_smul_comm] at h₁
  exact mul_left_cancel₀ (mt (hπ _).mp hs) h₁

end BCHM.Adjunction.Tame
end
