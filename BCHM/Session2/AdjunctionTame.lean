module
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import BCHM.Session2.AdjunctionTameTrace
public import BCHM.Session2.AdjunctionPositive
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Adapt an affine Noether normalization to a chosen prime.
After a triangular change of variables a nonzero element in the
contraction can be made monic. Replacing the first variable by this
polynomial gives another finite projection. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
variable {R : Type u} [CommRing R] [IsDomain R]

set_option maxHeartbeats 500000 in
theorem finiteChange {p : R[X]} (hp : p.Monic) (hd : p.natDegree ≠ 0) :
    (aeval p : R[X] →ₐ[R] R[X]).Finite := by
  let f : R[X] →ₐ[R] R[X] := aeval p
  letI := f.toRingHom.toAlgebra
  have hc (a : R) : algebraMap R[X] R[X] (C a) = C a := aeval_C p a
  have hi (a : R) : IsIntegral R[X] (C a) := by
    rw [← hc a]
    exact isIntegral_algebraMap
  have hx : IsIntegral R[X] (X : R[X]) := by
    apply IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := p.map C)
      (hp.map _) (by rwa [natDegree_map_eq_of_injective C_injective])
    · rw [eval_map,eval₂_C_X,← show algebraMap R[X] R[X] X = p from aeval_X p]
      exact isIntegral_algebraMap
    intro i
    rw [coeff_map]
    exact hi _
  have hs : Algebra.adjoin R[X] ({(X : R[X])} : Set R[X]) = ⊤ := by
    apply top_unique
    intro z hz
    clear hz
    induction z using Polynomial.induction_on' with
    | add x y hx hy => exact add_mem hx hy
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,← hc a]
      exact mul_mem (Subalgebra.algebraMap_mem _ _)
        (pow_mem (Algebra.subset_adjoin (Set.mem_singleton (X : R[X]))) n)
  letI : Module R[X] R[X] := Algebra.toModule
  change Module.Finite R[X] R[X]
  refine ⟨?_⟩
  have he := hx.fg_adjoin_singleton
  rw [hs] at he
  exact he

theorem injectiveChange {p : R[X]} (hd : p.natDegree ≠ 0) :
    Function.Injective (aeval p : R[X] →ₐ[R] R[X]) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  change z.comp p = 0 at hz
  have h : z.natDegree = 0 :=
    (mul_eq_zero.mp (by rw [← natDegree_comp,hz,natDegree_zero])).resolve_right hd
  rw [eq_C_of_natDegree_eq_zero h] at hz ⊢
  rwa [C_comp] at hz

theorem adaptProjection {k : Type u} [Field k] {n : ℕ} {A : Type u}
    [CommRing A] [Algebra k A] (g : MvPolynomial (Fin (n+1)) k →ₐ[k] A)
    (hg : Function.Injective g) (hfin : g.Finite) (J : Ideal A) (hJ : J ≠ ⊤)
    (f : MvPolynomial (Fin (n+1)) k) (hf : f ≠ 0) (hm : g f ∈ J) :
    ∃ h : MvPolynomial (Fin (n+1)) k →ₐ[k] A, Function.Injective h ∧
      h.Finite ∧ h (MvPolynomial.X 0) ∈ J := by
  let R := MvPolynomial (Fin n) k
  let e := MvPolynomial.finSuccEquiv k n
  let d := (NoetherNormalization.varChange f).trans e
  have hu : IsUnit (d f).leadingCoeff :=
    NoetherNormalization.varChange_leadingCoeff_isUnit f hf
  let p := hu.unit⁻¹ • d f
  have hp : p.Monic := monic_of_isUnit_leadingCoeff_inv_smul hu
  let q := g.comp d.symm.toAlgHom
  have hq : q p ∈ J := by
    unfold p
    rw [Units.smul_def,Polynomial.smul_eq_C_mul,map_mul]
    apply Ideal.mul_mem_left
    simpa [q] using hm
  have hd : p.natDegree ≠ 0 := by
    intro he
    have h : p = 1 := (eq_C_of_natDegree_eq_zero he).trans (by
      have h' : p.coeff 0 = 1 := by simpa [leadingCoeff,he] using hp.leadingCoeff
      rw [h', map_one])
    rw [h,map_one] at hq
    exact hJ ((Ideal.eq_top_iff_one J).mpr hq)
  let a : R[X] →ₐ[k] R[X] := (aeval p : R[X] →ₐ[R] R[X]).restrictScalars k
  refine ⟨q.comp (a.comp e.toAlgHom), (hg.comp d.symm.injective).comp
    ((injectiveChange hd).comp e.injective),?_,?_⟩
  · exact (hfin.comp (AlgHom.Finite.of_surjective d.symm.toAlgHom d.symm.surjective)).comp
      ((show a.Finite from finiteChange hp hd).comp (AlgHom.Finite.of_surjective e.toAlgHom e.surjective))
  change q (a (e (MvPolynomial.X 0))) ∈ J
  rw [MvPolynomial.finSuccEquiv_X_zero]
  change q ((aeval p : R[X] →ₐ[R] R[X]) X) ∈ J
  rwa [aeval_X]

end BCHM.Adjunction.Tame
end

/-! The function field at a coordinate hyperplane is the fraction field
of the remaining variables. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
variable {k : Type u} [Field k] {d : ℕ}

def insertBase (k : Type u) [Field k] (d : ℕ) :
    MvPolynomial (Fin d) k →+* MvPolynomial (Fin (d+1)) k :=
  (finSuccEquiv k d).symm.toRingEquiv.toRingHom.comp Polynomial.C

theorem insertBase_X (i : Fin d) : insertBase k d (X i) = X i.succ := by
  change (finSuccEquiv k d).symm (Polynomial.C (X i)) = _
  rw [← finSuccEquiv_X_succ,AlgEquiv.symm_apply_apply]

theorem insertBase_C (r : k) : insertBase k d (C r) = C r :=
  DFunLike.congr_fun (finSuccEquiv_comp_C_eq_C d) r

theorem hyperplane (I : Ideal (MvPolynomial (Fin (d+1)) k)) [I.IsPrime]
    (hi : I.height = 1) (hx : X 0 ∈ I) : I = Ideal.span {X 0} := by
  let J : Ideal (MvPolynomial (Fin (d+1)) k) := Ideal.span {X 0}
  have hp : _root_.Prime (X (0:Fin (d+1)) : MvPolynomial _ k) := prime_X
  have : J.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have h : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  refine (h.eq_or_lt.resolve_right fun h' => ?_).symm
  have h₀ : ⊥ < J := bot_lt_iff_ne_bot.mpr (fun he => hp.ne_zero
    (show X 0 ∈ (⊥ : Ideal (MvPolynomial (Fin (d+1)) k)) from he ▸
      (show X 0 ∈ J from Ideal.subset_span rfl)))
  have hh := (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime h₀) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime h')
  rw [hi,Ideal.height_bot] at hh
  norm_num at hh

theorem hyperplaneEquiv (I : Ideal (MvPolynomial (Fin (d+1)) k))
    (hi : I = Ideal.span {X 0}) :
    Function.Bijective ((Ideal.Quotient.mk I).comp (insertBase k d)) := by
  let e := finSuccEquiv k d
  have he (s : MvPolynomial (Fin d) k) :
      e (insertBase k d s) = Polynomial.C s := e.apply_symm_apply _
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,hi,Ideal.mem_span_singleton] at hs
    obtain ⟨a,ha⟩ := hs
    have h := congrArg e ha
    rw [he,map_mul,finSuccEquiv_X_zero] at h
    simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval 0) h
  intro t
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨(e s).eval 0,?_⟩
  symm
  rw [RingHom.comp_apply,Ideal.Quotient.mk_eq_mk_iff_sub_mem,hi,Ideal.mem_span_singleton]
  have h : Polynomial.X ∣ e s - Polynomial.C ((e s).eval 0) := by
    simpa using (Polynomial.X_sub_C_dvd_sub_C_eval (p := e s) (a := 0))
  obtain ⟨z,hz⟩ := h
  refine ⟨e.symm z,e.injective ?_⟩
  rw [map_sub,map_mul,finSuccEquiv_X_zero,he,e.apply_symm_apply,hz]

theorem hyperplaneField (I : Ideal (MvPolynomial (Fin (d+1)) k)) [I.IsPrime]
    (hi : I = Ideal.span {X 0}) :
    letI : Algebra (MvPolynomial (Fin d) k) I.ResidueField :=
      ((algebraMap _ I.ResidueField).comp (insertBase k d)).toAlgebra
    IsFractionRing (MvPolynomial (Fin d) k) I.ResidueField := by
  letI : Algebra (MvPolynomial (Fin d) k) I.ResidueField :=
    ((algebraMap _ I.ResidueField).comp (insertBase k d)).toAlgebra
  let e := RingEquiv.ofBijective _ (hyperplaneEquiv I hi)
  exact IsFractionRing.of_ringEquiv_left e (fun _ => rfl)

theorem finiteOfRange {S T B : Type u} [CommRing S] [CommRing T] [CommRing B]
    [Algebra S B] [Algebra T B] [Module.Finite S B]
    (h : ∀ s : S, ∃ t : T, algebraMap S B s = algebraMap T B t) :
    Module.Finite T B := by
  obtain ⟨a,ha⟩ := Module.Finite.fg_top (R := S) (M := B)
  refine ⟨a,top_unique ?_⟩
  intro x ht
  clear ht
  have hx : x ∈ Submodule.span S (a : Set B) := by rw [ha];trivial
  induction hx using Submodule.span_induction with
  | mem b hb => exact Submodule.subset_span hb
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r b _ hb =>
    obtain ⟨t,ht⟩ := h r
    rw [Algebra.smul_def,ht,← Algebra.smul_def]
    exact Submodule.smul_mem _ t hb

end BCHM.Adjunction.Tame
end

/-! A finite polynomial projection whose first coordinate cuts out the
image of a prescribed branch. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison Duality
variable {k : Type u} [Field k] {X Y : Variety k} {P : Prime X}
  {U : X.S.Opens} [Nonempty U] {n : ℕ}
attribute [local instance] Variety.scalars

theorem projectionChart [Algebra k Γ(X.S,U)] [IsScalarTower k Γ(X.S,U) X.F]
    [Algebra.FiniteType k Γ(X.S,U)] (hu : IsAffineOpen U) (K : Frame X (n+1))
    (P : Prime X) (hp : P.val ∈ U) :
    ∃ f : MvPolynomial (Fin (n+1)) k →ₐ[k] Γ(X.S,U), Function.Injective f ∧ f.Finite ∧
      f (MvPolynomial.X 0) ∈ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal := by
  obtain ⟨r,f,hf,hf'⟩ := exists_finite_inj_algHom_of_fg k Γ(X.S,U)
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  let S := MvPolynomial (Fin r) k
  let : Algebra S Γ(X.S,U) := f.toRingHom.toAlgebra
  have : Module.Finite S Γ(X.S,U) := hf'
  have : FaithfulSMul S Γ(X.S,U) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : IsScalarTower k S Γ(X.S,U) :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have he₁ : Algebra.trdeg k S = Algebra.trdeg k Γ(X.S,U) := by
    have hz : Algebra.trdeg S Γ(X.S,U) = 0 := trdeg_eq_zero
    simpa only [hz,add_zero] using trdeg_add_eq k S (A := Γ(X.S,U))
  have he₂ : Algebra.trdeg k Γ(X.S,U) = Algebra.trdeg k X.F := by
    have : Algebra.IsAlgebraic Γ(X.S,U) X.F :=
      (IsFractionRing.isAlgebraic_iff' Γ(X.S,U) Γ(X.S,U) X.F).mp inferInstance
    have hz : Algebra.trdeg Γ(X.S,U) X.F = 0 := trdeg_eq_zero
    simpa only [hz,add_zero] using trdeg_add_eq k Γ(X.S,U) (A := X.F)
  have hr : r = n+1 := by
    have he := X.genericDimension.2.symm.trans K.dim
    rw [← he₂,← he₁] at he
    unfold S at he
    simpa only [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_mk_fin,
      Cardinal.toNat_natCast] using (show (Algebra.trdeg k (MvPolynomial (Fin r) k)).toNat = n+1 by
        exact_mod_cast he)
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  let J := (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal
  have hi : (J.under S).height = 1 :=
    (heightUnder S J).trans ((affineHeight hu _ hp).trans P.property)
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.ne_bot_of_height_eq_one hi)
  subst r
  exact adaptProjection f hf hf' J (Ideal.IsPrime.ne_top inferInstance) v hv' hv

theorem branchZero (hx : IsNormal X.S) (ν : Normalization P Y) [Nonempty (ν.ι ⁻¹ᵁ U)]
    (hu : IsAffineOpen U) (hp : P.val ∈ U) (a : Γ(X.S,U)) :
    branchMap ν U a = 0 ↔ a ∈ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal := by
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  by_cases h : a = 0
  · simp [h]
  have hn : algebraMap Γ(X.S,U) X.F a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Γ(X.S,U) X.F)).mpr h
  rw [sectionPositive hx hu P hp a hn,← restrictZeroIff hx ν hn]
  have hr : RestrictsFunction ν.ι (algebraMap _ X.F a) (branchMap ν U a) := restrictChart ν U a
  exact ⟨fun he => he ▸ hr,restrictUnique hr⟩

theorem branchConstants (ν : Normalization P Y) [Nonempty (ν.ι ⁻¹ᵁ U)] [Algebra k Γ(X.S,U)]
    [IsScalarTower k Γ(X.S,U) X.F] (r : k) :
    branchMap ν U (algebraMap k Γ(X.S,U) r) = algebraMap k Y.F r := by
  have hr : RestrictsFunction ν.ι (algebraMap k X.F r)
      (branchMap ν U (algebraMap k Γ(X.S,U) r)) := by
    rw [IsScalarTower.algebraMap_apply k Γ(X.S,U) X.F]
    exact restrictChart ν U _
  apply restrictUnique hr
  let y := genericPoint Y.S
  let x := ν.ι y
  have hs : Function.Surjective (ν.ι.stalkMap y) := by
    intro w
    obtain ⟨_,a,_,ha⟩ := ν.birational w
    exact ⟨a,ha⟩
  let : Algebra k (X.S.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra
  obtain ⟨g,hg⟩ := residueEquiv ν.ι ν.overK hs
  let := X.stalkScalars x
  exact ⟨algebraMap k (X.S.presheaf.stalk x) r,
    X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _,
    (hg _).symm.trans (g.commutes r)⟩

theorem branchFractions (ν : Normalization P Y) [Nonempty (ν.ι ⁻¹ᵁ U)] (hu : IsAffineOpen U)
    (t : Y.F) : ∃ a b : Γ(X.S,U), branchMap ν U b ≠ 0 ∧ branchMap ν U b*t = branchMap ν U a := by
  obtain ⟨s,b,a,hs,hb,ha⟩ := chartDenominator ν U hu t
  have he : branchMap ν U b = s := restrictUnique (restrictChart ν U b) hb
  refine ⟨a,b,he.trans_ne hs,?_⟩
  rw [he]
  exact restrictUnique ha (restrictChart ν U a)

end BCHM.Adjunction.Tame
end

/-! Finite projection on the normalized branch. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison hiding wedge
open Duality Comparison.Frobenius
variable {k : Type u} [Field k] [CharZero k] {X Y : Variety k} {P : Prime X}
  {U : X.S.Opens} [Nonempty U] {d : ℕ}
attribute [local instance] Variety.scalars

theorem fieldProjection {S A L : Type u} [CommRing S] [CommRing A] [Field L]
    [Algebra S A] [Module.Finite S A] (I : Ideal S) [I.IsPrime]
    (ρ : A →+* L) (hρ : ∀ s : S, ρ (algebraMap S A s) = 0 ↔ s ∈ I)
    (hh : ∀ z : L, ∃ a b : A, ρ b ≠ 0 ∧ ρ b*z = ρ a) :
    ∃ j : I.ResidueField →+* L,
      (∀ s : S, ρ (algebraMap S A s) = j (algebraMap S I.ResidueField s)) ∧
      letI := j.toAlgebra
      Module.Finite I.ResidueField L := by
  let f := ρ.comp (algebraMap S A)
  have h₁ : I ≤ RingHom.ker f := fun s hs => (hρ s).mpr hs
  have h₂ : I.primeCompl ≤ (IsUnit.submonoid L).comap f :=
    fun s hs => isUnit_iff_ne_zero.mpr (fun h => hs ((hρ s).mp h))
  let j := Ideal.ResidueField.lift I f h₁ h₂
  have hj (s : S) : ρ (algebraMap S A s) = j (algebraMap S I.ResidueField s) :=
    (Ideal.ResidueField.lift_algebraMap I f h₁ h₂ s).symm
  let := j.toAlgebra
  exact ⟨j,hj,finiteExtension ρ hj hh⟩

set_option maxHeartbeats 800000 in
theorem branchVolume (ν : Normalization P Y) [Nonempty (ν.ι ⁻¹ᵁ U)]
    [Algebra k Γ(X.S,U)] [IsScalarTower k Γ(X.S,U) X.F]
    (hu : IsAffineOpen U) (R : Frame Y d)
    (f : MvPolynomial (Fin (d+1)) k →ₐ[k] Γ(X.S,U)) (hf : f.Finite)
    (I : Ideal (MvPolynomial (Fin (d+1)) k)) [I.IsPrime] (hi : I = Ideal.span {MvPolynomial.X 0})
    [Algebra I.ResidueField Y.F] [Module.Finite I.ResidueField Y.F]
    (hρ : ∀ s, branchMap ν U (f s) = algebraMap I.ResidueField Y.F (algebraMap _ I.ResidueField s)) :
    ∃ η : Y.F, η ≠ 0 ∧
      R.ω = η • wedge Y (fun i : Fin d => branchMap ν U (f (MvPolynomial.X i.succ))) ∧
      (∀ w : Y.F, On R.K (ν.ι ⁻¹ᵁ U) w →
        Algebra.trace I.ResidueField Y.F (η*w) ∈ Set.range (algebraMap (MvPolynomial (Fin (d+1)) k) I.ResidueField)) ∧
      ∀ w : Y.F, (∀ b : Γ(Y.S,ν.ι ⁻¹ᵁ U), Algebra.trace I.ResidueField Y.F
        (η*(w*algebraMap _ Y.F b)) ∈ Set.range (algebraMap (MvPolynomial (Fin (d+1)) k) I.ResidueField)) →
        On R.K (ν.ι ⁻¹ᵁ U) w := by
  let S := MvPolynomial (Fin (d+1)) k
  let T := MvPolynomial (Fin d) k
  let F := I.ResidueField
  let V := ν.ι ⁻¹ᵁ U
  have := ν.finite
  have hv := hu.preimage ν.ι
  let : Algebra S Γ(X.S,U) := f.toRingHom.toAlgebra
  have : Module.Finite S Γ(X.S,U) := hf
  let : Algebra Γ(X.S,U) Γ(Y.S,V) := (ν.ι.app U).hom.toAlgebra
  have : Module.Finite Γ(X.S,U) Γ(Y.S,V) := ν.ι.finite_app U hu
  let : Algebra S Γ(Y.S,V) := ((ν.ι.app U).hom.comp f.toRingHom).toAlgebra
  have : IsScalarTower S Γ(X.S,U) Γ(Y.S,V) := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite S Γ(Y.S,V) := Module.Finite.trans Γ(X.S,U) Γ(Y.S,V)
  let : Algebra T Γ(Y.S,V) := ((algebraMap S Γ(Y.S,V)).comp (insertBase k d)).toAlgebra
  let : Algebra T F := ((algebraMap S F).comp (insertBase k d)).toAlgebra
  have : IsFractionRing T F := hyperplaneField I hi
  let : Algebra T Y.F := ((algebraMap F Y.F).comp (algebraMap T F)).toAlgebra
  have : IsScalarTower T F Y.F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing Γ(Y.S,V) Y.F := functionField_isFractionRing_of_isAffineOpen _ _ hv
  have : IsScalarTower T Γ(Y.S,V) Y.F :=
    IsScalarTower.of_algebraMap_eq fun r => (hρ (insertBase k d r)).symm
  have : FaithfulSMul T Γ(Y.S,V) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro a b hab
    apply IsFractionRing.injective T F
    apply (algebraMap F Y.F).injective
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply T Γ(Y.S,V) Y.F,hab,← IsScalarTower.algebraMap_apply]
  have : Module.Finite T Γ(Y.S,V) := by
    apply finiteOfRange (S := S)
    intro s
    obtain ⟨r,hr⟩ := (hyperplaneEquiv I hi).surjective (Ideal.Quotient.mk I s)
    refine ⟨r,IsFractionRing.injective Γ(Y.S,V) Y.F ?_⟩
    change branchMap ν U (f s) = branchMap ν U (f (insertBase k d r))
    rw [hρ,hρ]
    exact congrArg ((algebraMap F Y.F) ∘ (algebraMap (S ⧸ I) F)) hr.symm
  have : IsScalarTower k T F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k S F]
    change algebraMap S F (MvPolynomial.C c) = algebraMap S F (insertBase k d (MvPolynomial.C c))
    rw [insertBase_C]
  have : IsScalarTower k F Y.F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k S F,← hρ,f.commutes,branchConstants]
  have : IsScalarTower k T Y.F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k F Y.F,IsScalarTower.algebraMap_apply k T F,
      ← IsScalarTower.algebraMap_apply]
  let a := algebraMap T Y.F ∘ (MvPolynomial.X : Fin d → T)
  have ha : spans k a := (variableSpan k d).throughField (F := F)
  obtain ⟨η,hη,hω⟩ := volumeScalar R a ha
  have ho := volumeLaw F ν.normal hv R (variableSpan k d) η hη hω
  have he : (fun i : Fin d => branchMap ν U (f (MvPolynomial.X i.succ))) = a := by
    funext i
    rw [← insertBase_X,hρ]
    rfl
  have hch (J : Ideal T) [J.IsPrime] : CharZero J.ResidueField := charZeroField k _
  refine ⟨η,hη,he.symm ▸ hω,?_,?_⟩
  · intro w hw
    obtain ⟨r,hr⟩ := (weightedTrace F hch ν.normal hv hη ho w).mpr hw 1
    rw [map_one,mul_one] at hr
    exact ⟨insertBase k d r,hr⟩
  intro w hw
  apply (weightedTrace F hch ν.normal hv hη ho w).mp
  intro b
  obtain ⟨s,hs⟩ := hw b
  obtain ⟨r,hr⟩ := (hyperplaneEquiv I hi).surjective (Ideal.Quotient.mk I s)
  rw [mul_assoc]
  exact ⟨r, (congrArg (algebraMap (S ⧸ I) F) hr).trans hs⟩

end BCHM.Adjunction.Tame
end

/-! A codimension-two lifting criterion for characteristic zero. Testing
against all local dual sections detects the image of restriction to the
normalized branch. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison hiding wedge
open Duality
variable {k : Type u} [Field k] [CharZero k] {X Y : Variety k} {P : Prime X} {d : ℕ}
attribute [local instance] Variety.scalars

set_option maxHeartbeats 1200000 in
theorem localDuality (hx : IsNormal X.S) (ν : Normalization P Y)
    (K : Frame X (d+1)) (R : Frame Y d) (hr : Residue ν K R)
    (x : X.S) (hc : Order.coheight x = 2) (hp : P.val ⤳ x) :
    (∀ (D : Divisor X) (_ : IntegralDiv D) (_ : D P = 0)
    (z : Y.F) (_ : ∀ t : X.F, Local D x t → ∀ w : Y.F, RestrictsFunction ν.ι t w →
      ∀ Q : Prime Y, ν.ι Q.val = x → Local R.K Q.val (z*w)),
    z ∈ LocalImage ν (K.K+P.divisor-D) x) ∧
    ∀ Q : Prime Y, ν.ι Q.val = x →
      (∀ S : Finset Y.F, (∀ b ∈ S, 0 ≤ ord Q b) →
        ∃ z : Y.F, z ≠ 0 ∧ (ord Q z:ℝ)+R.K Q < 0 ∧ ∀ b ∈ S,
          z*b ∈ LocalImage ν (K.K+P.divisor) x) → False := by
  obtain ⟨U,hu,hx',_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hp' := hp.mem_open U.isOpen hx'
  have : Nonempty U := ⟨⟨x,hx'⟩⟩
  have : Nonempty (ν.ι ⁻¹ᵁ U) := ⟨⟨genericPoint Y.S,show ν.ι _ ∈ U by rwa [ν.generic]⟩⟩
  have := X.locallyFiniteType
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let a := X.toSpec.appLE ⊤ U (by simp)
  let : Algebra k Γ(X.S,U) := (a.hom.comp e.hom).toAlgebra
  have he : e.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso e).2
  have : Algebra.FiniteType k Γ(X.S,U) :=
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _).comp he
  have hconst (z : k) : (X.S.germToFunctionField U).hom (algebraMap k Γ(X.S,U) z) =
      algebraMap k X.F z := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have : IsScalarTower k Γ(X.S,U) X.F := IsScalarTower.of_algebraMap_eq fun z => (hconst z).symm
  obtain ⟨f,hf,hf',hf₀⟩ := projectionChart hu K P hp'
  let S := MvPolynomial (Fin (d+1)) k
  let q : S := MvPolynomial.X 0
  let H := FractionRing S
  let : Algebra S Γ(X.S,U) := f.toRingHom.toAlgebra
  have : Module.Finite S Γ(X.S,U) := hf'
  have : FaithfulSMul S Γ(X.S,U) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  let : Algebra S X.F := ((algebraMap Γ(X.S,U) X.F).comp f.toRingHom).toAlgebra
  have : IsScalarTower S Γ(X.S,U) X.F := IsScalarTower.of_algebraMap_eq' rfl
  have : FaithfulSMul S X.F := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective Γ(X.S,U) X.F).comp hf)
  let : Algebra H X.F := FractionRing.liftAlgebra S X.F
  have : IsScalarTower S H X.F := FractionRing.isScalarTower_liftAlgebra S X.F
  have : Module.Finite H X.F := fieldFinite (S := S) (A := Γ(X.S,U))
  have : IsScalarTower k S X.F := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k Γ(X.S,U) X.F,
      IsScalarTower.algebraMap_apply S Γ(X.S,U) X.F,← f.commutes]
    rfl
  have : IsScalarTower k H X.F := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply k S H,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have : IsNoetherianRing Γ(X.S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hu⟩
  let J := (hu.primeIdealOf ⟨P.val,hp'⟩).asIdeal
  let I := J.under S
  have hI : I.height = 1 := (heightUnder S J).trans ((affineHeight hu _ hp').trans P.property)
  have hq : I = Ideal.span {q} := hyperplane I hI hf₀
  have hρ (s : S) : branchMap ν U (algebraMap S Γ(X.S,U) s) = 0 ↔ s ∈ I :=
    branchZero hx ν hu hp' _
  have hh := branchFractions ν hu
  obtain ⟨j,hj,hfin⟩ := fieldProjection I (branchMap ν U) hρ hh
  let := j.toAlgebra
  have : Module.Finite I.ResidueField Y.F := hfin
  obtain ⟨η,hη,hR,ht,ht'⟩ := branchVolume ν hu R f hf' I hq hj
  let b := algebraMap S X.F ∘ (MvPolynomial.X : Fin (d+1) → S)
  have hb : spans k b := (variableSpan k (d+1)).throughField (F := H)
  obtain ⟨γ,hγ,hK⟩ := volumeScalar K b hb
  have ho := volumeLaw H hx hu K (variableSpan k (d+1)) γ hγ hK
  let t (i : Fin d) := algebraMap S X.F (MvPolynomial.X i.succ)
  let u (i : Fin d) := branchMap ν U (f (MvPolynomial.X i.succ))
  have htu (i) : RestrictsFunction ν.ι (t i) (u i) := restrictChart ν U _
  have heq : b = Fin.cons (algebraMap S X.F q) t := by
    funext i
    cases i using Fin.cases <;> simp [b,q,t]
  rw [heq] at hK
  obtain ⟨δ,hδ,hδ',hres⟩ := compatibleVolume hx hu hp' ν K R hr q hq
    (projectionPositive H hx hu P hp' q hq) t u htu γ hγ ho hK η hR
  have : CharZero H := charZeroField k H
  have hch (J : Ideal S) [J.IsPrime] : CharZero J.ResidueField := charZeroField k _
  constructor
  · intro D hD hd z hz
    exact dualLifting H hch hx hu x hx' hc hp K.K D R.K hr.1 hD hd I rfl q hq hj hh
      hδ hδ' hη hres ht z (fun t h => hz t (h _ hx'))
  intro Q hQ hz
  obtain ⟨w,hw,ho,h⟩ := scaledLifts hx hu x hx' (K.K+P.divisor) R.K Q hQ hz
  apply ho.not_ge
  have hc' : Comparison.Frobenius.On R.K (ν.ι ⁻¹ᵁ U) w := by
    apply ht'
    intro a
    obtain ⟨r,hr',he⟩ := h a
    obtain ⟨m,hm,s,hs⟩ := regularTrace H hch hx hu hp' K.K I rfl q hq hj hh
      hδ hδ' hres (projectionPositive H hx hu P hp' q hq) r hr' _ he
    have := hch I
    have hm₀ : (m : I.ResidueField) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hunit : IsUnit (m:S) := by
      simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne' : (m:k) ≠ 0)).map
        (algebraMap k S)
    obtain ⟨v,hv⟩ := hunit.exists_left_inv
    refine ⟨v*s,?_⟩
    rw [map_mul,hs,nsmul_eq_mul,← mul_assoc,← map_natCast (algebraMap S I.ResidueField) m,
      ← map_mul,hv,map_one,one_mul]
  exact (hc' Q.val (show ν.ι Q.val ∈ U by rwa [hQ])).resolve_left hw Q (specializes_refl _)

theorem liftCriterion (hx : IsNormal X.S) (ν : Normalization P Y)
    (K : Frame X (d+1)) (R : Frame Y d) (hr : Residue ν K R)
    (x : X.S) (hc : Order.coheight x = 2) (hp : P.val ⤳ x)
    (D : Divisor X) (hD : IntegralDiv D) (hd : D P = 0)
    (z : Y.F) (hz : ∀ t : X.F, Local D x t → ∀ w : Y.F, RestrictsFunction ν.ι t w →
      ∀ Q : Prime Y, ν.ι Q.val = x → Local R.K Q.val (z*w)) :
    z ∈ LocalImage ν (K.K+P.divisor-D) x := by
  exact (localDuality hx ν K R hr x hc hp).1 D hD hd z hz

end BCHM.Adjunction.Tame
end

/-! In characteristic zero, lift normalized sections by codimension-two
trace duality and the nonnegativity of restricted effective divisors. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Adjunction.Tame
open Comparison
variable {k : Type u} [Field k] [CharZero k] {X Y : Variety k} {P : Prime X} {n : ℕ}

theorem surfaceLift
    (ν : Normalization P Y) (hn : IsNormal X.S) (K : Frame X (n+1))
    (R : Frame Y n) (hr : Residue ν K R) (x : X.S) (hc : Order.coheight x = 2)
    (hp : P.val ⤳ x) (B D : Divisor X) (F : Divisor Y)
    (h : LocalRestriction ν x (D-(K.K+P.divisor+B)) F)
    (hf : FractionBound D B) (z : Y.F)
    (hpos : ∀ Q : Prime Y, ν.ι Q.val = x → 0 < 1 + R.K Q + (ord Q z : ℝ) + F Q)
    (hd : D P = 0) : z ∈ LocalImage ν D x := by
  let A : Divisor X := D.mapRange (fun r => (⌊r⌋:ℝ)) (by simp)
  have ha (T : Prime X) : A T = (⌊D T⌋:ℝ) := rfl
  let J := K.K+P.divisor-A
  have hj : IntegralDiv J := by
    intro T
    obtain ⟨i,hi,_⟩ := K.coeff T
    obtain ⟨j,hj⟩ := primeIntegral P T
    exact ⟨i+j-⌊D T⌋,by simp [J,ha,hi,hj]⟩
  have hjP : J P = 0 := by simp [J,ha,hd,hr.1,Prime.divisor]
  let E := B-(D-A)
  have he : 0 ≤ E := by
    intro T
    rw [Finsupp.zero_apply,show E = B-(D-A) from rfl,Finsupp.sub_apply,Finsupp.sub_apply,ha]
    exact sub_nonneg.mpr (hf T)
  have hz : ∀ t : X.F, Local J x t → ∀ w : Y.F, RestrictsFunction ν.ι t w →
      ∀ Q : Prime Y, ν.ι Q.val = x → Local R.K Q.val (z*w) := by
    intro t ht w hw Q hQ
    by_cases hn' : z*w = 0
    · exact .inl hn'
    refine .inr (fun T hT => ?_)
    have hEq := Comparison.samePrime hT
    subst T
    have h₁ : LocalRestriction ν (ν.ι Q.val) (0-(D-(K.K+P.divisor+B))) (0-F) := by
      rw [hQ]
      exact LocalRestriction.zero.sub h
    have h₂ : w ∈ LocalImage ν ((0-(D-(K.K+P.divisor+B)))-E) (ν.ι Q.val) := by
      rw [hQ,show 0-(D-(K.K+P.divisor+B))-E = J by unfold E J;abel]
      exact ⟨t,ht,hw⟩
    have h₃ := h₁.bound hn Q he (right_ne_zero_of_mul hn') h₂
    rw [Finsupp.sub_apply,Finsupp.zero_apply] at h₃
    obtain ⟨i,hi,_⟩ := R.coeff Q
    have hi' : -1 < ord Q z+ord Q w+i := by
      have h₄ : (-1:ℝ) < (ord Q z:ℝ)+ord Q w+i := by linarith only [hi,h₃,hpos Q hQ]
      exact_mod_cast h₄
    rw [hi,ord,Scheme.ord_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
    exact_mod_cast (show 0 ≤ ord Q z+ord Q w+i by omega)
  obtain ⟨t,ht,ht'⟩ := liftCriterion hn ν K R hr x hc hp J hj hjP z hz
  rw [show K.K+P.divisor-J = A by unfold J;abel] at ht
  exact ⟨t,localMono (fun T => (ha T).trans_le (Int.floor_le _)) ht,ht'⟩

theorem canonicalResidue (hx : IsNormal X.S) (ν : Normalization P Y)
    (K : Frame X (n+1)) (R : Frame Y n) (hr : Residue ν K R)
    (x : X.S) (hc : Order.coheight x = 2) (hp : x ∈ P.locus) :
    FibreSections ν R.K x ⊆ LocalImage ν (K.K+P.divisor) x := by
  intro z hz
  by_cases hz₀ : z = 0
  · exact ⟨0,.inl rfl,0,map_zero _,(map_zero (ν.ι.stalkMap _).hom).trans hz₀.symm⟩
  apply surfaceLift ν hx K R hr x hc (specializes_iff_mem_closure.mpr hp) 0 _ 0
  · simpa using (LocalRestriction.zero (ν := ν) (x := x))
  · intro T
    obtain ⟨i,hi,_⟩ := K.coeff T
    obtain ⟨j,hj⟩ := primeIntegral P T
    rw [Finsupp.add_apply,hi,hj,← Int.cast_add,Int.floor_intCast,sub_self,Finsupp.zero_apply]
  · intro Q hQ
    have h := (hz Q.val hQ).resolve_left hz₀ Q (specializes_refl _)
    rw [Finsupp.zero_apply]
    linarith only [h]
  simp [hr.1,Prime.divisor]

end BCHM.Adjunction.Tame
end
