module

public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.FinTrdeg
public import BCHM.Session5.DesCurvePrime
public import BCHM.Session5.DesCurvePole
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-! The residue degree of a coordinate projection of a vertical cut
is bounded by a constant times the degree of the intersection point. -/
@[expose] public noncomputable section
open scoped Classical
open Polynomial
universe u
namespace BCHM.NV.Cutting
variable {k R K L : Type u} [Field k] [CommRing R] [Field K] [Field L]
  [Algebra k R] [Algebra k K] [Algebra k L]

def Fractions (φ : R →ₐ[k] K) : Prop := ∀ x, ∃ a b, φ b ≠ 0 ∧ x = φ a / φ b

lemma finiteConstants (φ : R →ₐ[k] K) (ψ : R →ₐ[k] L) [Module.Finite k L]
    (h : ∀ x, φ x = 0 → ψ x = 0) (A : Subalgebra k R)
    (ha : ∀ a ∈ A, IsIntegral k (φ a)) :
    Module.Finite k (A.map φ) ∧ Module.finrank k (A.map φ) ≤ Module.finrank k L := by
  let f := φ.comp A.val
  let g := ψ.comp A.val
  have hf : ∀ x : f.range, IsIntegral k x := by
    intro x
    obtain ⟨a,ha'⟩ := x.property
    apply (isIntegral_algHom_iff f.range.val Subtype.val_injective).mp
    change IsIntegral k x.val
    rw [← ha']
    exact ha _ a.property
  have : Algebra.IsIntegral k f.range := ⟨hf⟩
  letI := (isField_of_isIntegral_of_isField' (Field.toIsField k) (S:=f.range)).toField
  let e := AlgHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective g
    (fun a e => h a.val (congrArg Subtype.val (show f.rangeRestrict a = 0 from e)))
  have hle : Module.finrank k f.range ≤ Module.finrank k L :=
    LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
  have heq : f.range = A.map φ := by
    ext x
    simp only [AlgHom.mem_range,Subalgebra.mem_map]
    exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩
  rw [← heq]
  exact ⟨Module.Finite.of_injective e.toLinearMap e.injective,hle⟩

lemma spanCoordinate {ι : Type*} (φ : R →ₐ[k] K) (A : Subalgebra k R) [Module.Finite k (A.map φ)]
    (y : R) (F : IntermediateField k K) (hy : φ y ∈ F)
    (b : ι → R) (i : ι) (c : R) (hc : c ∈ Algebra.adjoin A ({y} : Set R)) :
    let B := Module.finBasis k (A.map φ)
    φ c * φ (b i) ∈ Submodule.span F (Set.range fun j : ι × Fin (Module.finrank k (A.map φ)) =>
      (B j.2).val * φ (b j.1)) := by
  let B := Module.finBasis k (A.map φ)
  let V := Submodule.span F (Set.range fun j : ι × Fin (Module.finrank k (A.map φ)) =>
    (B j.2).val * φ (b j.1))
  have hA (a : A) : φ a * φ (b i) ∈ V := by
    let u : A.map φ := ⟨φ a.val,a.val,a.property,rfl⟩
    have hu : u ∈ Submodule.span k (Set.range B) := by rw [B.span_eq]; trivial
    change u.val * φ (b i) ∈ V
    generalize u = u' at hu ⊢
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      exact Submodule.subset_span (show _ from ⟨(i,j),rfl⟩)
    | zero => simp
    | add x z _ _ hx hz => rw [Subalgebra.coe_add,add_mul]; exact V.add_mem hx hz
    | smul a x _ hx =>
      change (a • x.val) * _ ∈ V
      rw [smul_mul_assoc]
      exact V.smul_of_tower_mem a hx
  obtain ⟨p,rfl⟩ := (show c ∈ (aeval y : A[X] →ₐ[A] R).range by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval])
  clear hc
  change φ (aeval y p) * φ (b i) ∈ V
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,add_mul]; exact V.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial,map_mul,map_pow,mul_right_comm,mul_comm]
    exact V.smul_mem ((⟨φ y,hy⟩ : F)^n) (hA a)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma degreeOver {n : ℕ} (φ : R →ₐ[k] K) (hf : Fractions φ)
    (A : Subalgebra k R) [Module.Finite k (A.map φ)] (y : R)
    (F : IntermediateField k K) (hy : φ y ∈ F)
    (S : Subalgebra (Algebra.adjoin A ({y} : Set R)) R)
    (b : Fin n → S) (hb : Submodule.span (Algebra.adjoin A ({y} : Set R)) (Set.range b) = ⊤)
    (s : Finset R) (hs : Algebra.adjoin k (s : Set R) = ⊤)
    (d : R) (hd : d ∈ S) (hd' : φ d ≠ 0) (hg : ∀ r ∈ s, d*r ∈ S) :
    Module.Finite F K ∧ Module.finrank F K ≤ n * Module.finrank k (A.map φ) := by
  let B := Module.finBasis k (A.map φ)
  let w : Fin n × Fin (Module.finrank k (A.map φ)) → K := fun j => (B j.2).val * φ (b j.1)
  let V := Submodule.span F (Set.range w)
  have : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range _)
  let E := Algebra.adjoin F (φ '' (S : Set R))
  have hv : E.toSubmodule ≤ V := by
    apply (Algebra.adjoin_toSubmodule_le F).mpr
    let M := S.toSubsemiring.toSubmonoid.map φ.toMonoidHom
    have hle : Submonoid.closure (φ '' (S : Set R)) ≤ M := Submonoid.closure_le.mpr Set.Subset.rfl
    intro x hx
    obtain ⟨r,hr,rfl⟩ := hle hx
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
      (show (⟨r,hr⟩ : S) ∈ Submodule.span (Algebra.adjoin A ({y} : Set R)) (Set.range b)
        from hb.symm ▸ Submodule.mem_top)
    have hr' := congrArg S.val hc
    rw [map_sum] at hr'
    change φ (S.val ⟨r,hr⟩) ∈ V
    rw [← hr',map_sum]
    exact V.sum_mem fun i _ => by
      change φ ((c i).val * (b i).val) ∈ V
      rw [map_mul]
      exact spanCoordinate φ A y F hy (fun i => (b i).val) i _ (c i).property
  have : Module.Finite F E :=
    Module.Finite.of_injective (Submodule.inclusion hv) (Submodule.inclusion_injective _)
  have hE (x : R) (hx : x ∈ S) : φ x ∈ E := Algebra.subset_adjoin ⟨x,hx,rfl⟩
  have hr (x : R) : φ x ∈ E := by
    have hx : x ∈ Algebra.adjoin k (s : Set R) := by rw [hs];trivial
    induction hx using Algebra.adjoin_induction with
    | algebraMap a =>
      rw [φ.commutes,IsScalarTower.algebraMap_apply k F K]
      exact E.algebraMap_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    | mem a ha =>
      have h := mul_mem (Algebra.IsIntegral.inv_mem (hE d hd)) (hE _ (hg _ ha))
      rwa [map_mul,inv_mul_cancel_left₀ hd'] at h
  have hm : (⊤ : Submodule F K) ≤ V := by
    intro x _
    obtain ⟨a,b,_,rfl⟩ := hf x
    rw [div_eq_mul_inv]
    exact hv (show _ ∈ E from mul_mem (hr a) (Algebra.IsIntegral.inv_mem (hr b)))
  have hfin : Module.Finite F K := by
    have : Module.Finite F (⊤ : Submodule F K) := Module.Finite.of_injective
      (Submodule.inclusion hm) (Submodule.inclusion_injective _)
    exact Module.Finite.of_surjective (Submodule.subtype (⊤ : Submodule F K)) (fun x => ⟨⟨x,trivial⟩,rfl⟩)
  refine ⟨hfin,?_⟩
  have h := (Submodule.finrank_mono hm).trans (finrank_range_le_card (R:=F) w)
  simpa using h

end BCHM.NV.Cutting
end

/-! An open where specialization of a single function has controlled
degree along every curve cut out by the auxiliary coordinates. -/
@[expose] public noncomputable section
open scoped Classical
open Polynomial
universe u
namespace BCHM.NV.Cutting
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsDomain R] {n : ℕ}
    {K : Type u} [Field K] [Algebra k K]

lemma anyCoordinate (t : Fin n → R) (ht : AlgebraicIndependent k t)
    (hd : Algebra.trdeg k R ≤ ↑(n+1 : ℕ)) (y : R)
    (hy : Transcendental (Algebra.adjoin k (Set.range t)) y) :
    Algebra.IsAlgebraic (Algebra.adjoin (Algebra.adjoin k (Set.range t)) ({y} : Set R)) R := by
  let A := Algebra.adjoin k (Set.range t)
  have h₁ := (ht.option_iff_transcendental y).mpr hy
  have h₂ := h₁.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using hd)
  let C := Algebra.adjoin k (Set.range fun i : Option (Fin n) => i.elim y t)
  let B := Algebra.adjoin A ({y} : Set R)
  have hle : C ≤ B.restrictScalars k := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact Algebra.subset_adjoin (Set.mem_singleton y)
    | some i => exact B.algebraMap_mem (⟨t i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : A)
  let f := (Subalgebra.inclusion hle).toRingHom
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (congrArg (fun a : B.restrictScalars k => a.val) h)
  constructor
  intro u
  have hu : IsAlgebraic C u := h₂.isAlgebraic.isAlgebraic _
  exact hu.ringHom_of_comp_eq f (RingHom.id R) hf rfl

lemma integralAfter (A : Subalgebra k R) (y : R) (hy : IsAlgebraic A y) :
    ∃ w : R, w ≠ 0 ∧ ∀ {L : Type u} [CommRing L] [IsDomain L] [Algebra k L]
      (φ : R →ₐ[k] L), φ w ≠ 0 → (∀ a ∈ A, IsIntegral k (φ a)) → IsIntegral k (φ y) := by
  obtain ⟨p,hp,he⟩ := hy
  have h := leadingCoeff_ne_zero.mpr hp
  refine ⟨p.leadingCoeff.val,fun e => h (Subtype.ext e),?_⟩
  intro L _ _ _ φ hn ha
  by_contra hh
  have ht : Transcendental k (φ y) := mt IsAlgebraic.isIntegral hh
  exact relationNe A φ ha ht p p.natDegree hn (by rw [he,map_zero])

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
lemma genericDegree [Algebra.FiniteType k R] (t : Fin n → R) (ht : AlgebraicIndependent k t)
    (hd : Algebra.trdeg k R ≤ ↑(n+1 : ℕ)) (y : R) :
    ∃ (d : ℕ) (w : R), w ≠ 0 ∧ ∀ {K : Type u} [Field K] [Algebra k K] (φ : R →ₐ[k] K)
      {L : Type u} [Field L] [Algebra k L] [Module.Finite k L] (ψ : R →ₐ[k] L),
        Fractions φ → (∀ x, φ x = 0 → ψ x = 0) → φ w ≠ 0 →
        (∀ i, IsIntegral k (φ (t i))) → Small k (φ y) (d * Module.finrank k L) := by
  let A := Algebra.adjoin k (Set.range t)
  by_cases h : IsAlgebraic A y
  · obtain ⟨w,hw,he⟩ := integralAfter A y h
    refine ⟨0,w,hw,?_⟩
    intro K _ _ φ L _ _ _ ψ _ _ h ht
    exact Or.inl (he φ h (fun _ => integralCoeff t φ ht)).isAlgebraic
  let B := Algebra.adjoin A ({y} : Set R)
  have : Algebra.IsAlgebraic B R := anyCoordinate t ht hd y h
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType k R).1
  obtain ⟨w,hw,hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples B s
  let S := Algebra.adjoin B ((w • ·) '' (s : Set R))
  have : Module.Finite B S := Algebra.finite_adjoin_of_finite_of_isIntegral (s.finite_toSet.image _)
    (by rintro _ ⟨a,ha,rfl⟩; exact hi _ ha)
  obtain ⟨d,b,hb⟩ := Module.Finite.exists_fin (R:=B) (M:=S)
  refine ⟨d,w.val,fun e => hw (Subtype.ext e),?_⟩
  intro K _ _ φ L _ _ _ ψ hφ hker hn ht
  obtain ⟨hfin,hb'⟩ := finiteConstants φ ψ hker A (fun _ => integralCoeff t φ ht)
  let F := IntermediateField.adjoin k ({φ y} : Set K)
  obtain ⟨hF,hK⟩ := degreeOver φ hφ A y F (IntermediateField.subset_adjoin k _ (Set.mem_singleton _))
    S b hb s hs w.val (S.algebraMap_mem w) hn
      (fun a ha => Algebra.subset_adjoin (Set.mem_image_of_mem (w • ·) ha))
  exact Or.inr ⟨hF,hK.trans (Nat.mul_le_mul_left _ hb')⟩

end BCHM.NV.Cutting
end

/-! Extend the coordinates on the base to coordinates on a
codimension-one component of the prescribed intersection. -/
@[expose] public noncomputable section
open scoped Classical nonZeroDivisors
open Polynomial
universe u
namespace BCHM.NV.Cutting
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsDomain R] [Algebra.FiniteType k R]

lemma finiteDimension (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsDomain R] [Algebra.FiniteType k R] :
    ringKrullDim R = (Cardinal.toENat (Algebra.trdeg k R) : WithBot ℕ∞) := by
  have hr := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u,u,u,u} k R (FractionRing R)).1
  rwa [← trdeg_add_eq k R,trdeg_eq_zero_iff.mpr
    (show Algebra.IsAlgebraic R (FractionRing R) from IsLocalization.isAlgebraic (FractionRing R) R⁰),add_zero] at hr

lemma principalDimension (P : Ideal R) [hp : P.IsPrime] (z : R) (hz : z ≠ 0)
    (hP : P ∈ (Ideal.span {z}).minimalPrimes) {n : ℕ} (hd : Algebra.trdeg k (R ⧸ P) = n) :
    ringKrullDim R = (n+1 : ℕ) ∧ Algebra.trdeg k R ≤ ↑(n+1 : ℕ) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hlt : (⊥ : Ideal R) < P := bot_lt_iff_ne_bot.mpr fun h =>
    hz (show z ∈ (⊥ : Ideal R) from h ▸ P.span_singleton_le_iff_mem.mp hP.1.2)
  have h₁ : P.height = 1 :=
    le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP)
      (le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime hlt))
  let x : PrimeSpectrum R := ⟨P,hp⟩
  have h₂ : TopologicalSpace.localKrullDim (PrimeSpectrum R) x = ringKrullDim R := by
    rw [(PrimeSpectrum.localKrullDim_eq_iSup_irreducibleComponents_and_eq_iInf_height k x).2]
    have he := (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k R).1
    obtain ⟨M,hM,hpm⟩ := Ideal.exists_le_maximal P hp.ne_top
    refine le_antisymm (iInf_le_of_le M (iInf_le_of_le ⟨hM,hpm⟩ (he M).ge)) ?_
    exact le_iInf₂ fun J hJ => (@he J hJ.1).le
  rw [PrimeSpectrum.localKrullDim_eq_height_add_trdeg_residueField k] at h₂
  change ((P.height + Cardinal.toENat (Algebra.trdeg k P.ResidueField) : ℕ∞) : WithBot ℕ∞) = _ at h₂
  rw [h₁,← trdeg_add_eq k (R ⧸ P),trdeg_eq_zero_iff.mpr
    (show Algebra.IsAlgebraic (R ⧸ P) P.ResidueField from IsLocalization.isAlgebraic P.ResidueField (R ⧸ P)⁰),add_zero,hd] at h₂
  have h₃ : ringKrullDim R = (n+1 : ℕ) := by rw [← h₂,add_comm]; simp
  refine ⟨h₃,le_of_eq (Cardinal.toENat_eq_natCast.mp ?_)⟩
  rw [finiteDimension k R] at h₃
  exact WithBot.coe_injective h₃

set_option maxHeartbeats 1000000 in
lemma chooseCoordinates (P : Ideal R) [hp : P.IsPrime] (S : Subalgebra k R)
    (hs : ∀ x ∈ S, x ∈ P → x = 0) :
    ∃ (n : ℕ) (t : Fin n → R), IsTranscendenceBasis k (Ideal.Quotient.mkₐ k P ∘ t) ∧
      ∀ x ∈ S, IsAlgebraic (Algebra.adjoin k (Set.range t)) x := by
  let f := Ideal.Quotient.mkₐ k P
  let g := f.comp S.val
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    exact fun x h => Subtype.ext (hs _ x.property (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨s,hs'⟩ := exists_isTranscendenceBasis k S
  let J := Set.range (g ∘ (Subtype.val : s → S))
  have hj : AlgebraicIndepOn k id J := (hs'.1.map' hi).to_subtype_range
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.univ : Set (R ⧸ P))) (R ⧸ P) := by
    rw [Algebra.adjoin_univ]
    exact ⟨fun y => isAlgebraic_algebraMap (A:=R ⧸ P) (⟨y,trivial⟩ : (⊤ : Subalgebra k (R ⧸ P)))⟩
  obtain ⟨I,hJI,_,hI⟩ := exists_isTranscendenceBasis_between J Set.univ (Set.subset_univ _) hj
  have : Fintype I := (Cardinal.lt_aleph0_iff_set_finite.mp
    (hI.cardinalMk_eq_trdeg.trans_lt trdeg_lt_aleph0_of_finiteType)).fintype
  let i (a : s) : I := ⟨g a.val,hJI (Set.mem_range_self a)⟩
  have hii : Function.Injective i := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  choose y hy using fun j : I => Ideal.Quotient.mk_surjective j.val
  let x (j : I) := if h : ∃ a, i a = j then h.choose.val.val else y j
  have hx : f ∘ x = (Subtype.val : I → R ⧸ P) := by
    funext j
    change f (x j) = j.val
    unfold x
    split
    · rename_i h
      exact congrArg Subtype.val h.choose_spec
    · exact hy j
  let e := (Fintype.equivFin I).symm
  refine ⟨_,x ∘ e,?_,?_⟩
  · rw [← Function.comp_assoc,show Ideal.Quotient.mkₐ k P ∘ x = _ from hx]
    exact hI.comp_equiv e
  let A := Algebra.adjoin k (Set.range (Subtype.val : s → S))
  let B := Algebra.adjoin k (Set.range (x ∘ e))
  have ha (a : s) : x (i a) = a.val.val := by
    have h : ∃ j, i j = i a := ⟨a,rfl⟩
    rw [show x (i a) = _ from dite_eq_left h,hii h.choose_spec]
  have hle : A.map S.val ≤ B := by
    rw [show A = _ from rfl,← Algebra.adjoin_image,← Set.range_comp]
    apply Algebra.adjoin_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨e.symm (i a),by rw [Function.comp_apply,e.apply_symm_apply,ha];rfl⟩
  let w : A →+* B := (S.val.toRingHom.comp A.val.toRingHom).codRestrict _
    (fun a => hle ⟨a.val,a.property,rfl⟩)
  have hw : Function.Injective w := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun c : B => c.val) h))
  intro z hz
  exact (hs'.isAlgebraic.isAlgebraic (⟨z,hz⟩ : S)).ringHom_of_comp_eq w S.val hw rfl

end BCHM.NV.Cutting
end

/-! Simultaneous restrictions imposed on the prime of a curve.
The output allows the residue field at the closed point to be
replaced by that of a point on the finite normalization. -/
@[expose] public noncomputable section
open scoped Classical
open Polynomial
universe u
namespace BCHM.NV.Cutting
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsDomain R] [Algebra.FiniteType k R]

def Projection {ι : Type*} (S : Subalgebra k R) (y : ι → R)
    (q M : Ideal R) (d : ℕ) : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] (φ : R →ₐ[k] K)
      {L : Type u} [Field L] [Algebra k L] [Module.Finite k L] (ψ : R →ₐ[k] L),
    Fractions φ → (∀ x, φ x = 0 ↔ x ∈ q) → (∀ x, ψ x = 0 ↔ x ∈ M) →
      (∀ x ∈ S, IsIntegral k (φ x)) ∧
      (∀ i, Small k (φ (y i)) (d * Module.finrank k L))

lemma smallMono {K : Type u} [Field K] [Algebra k K] {z : K} {d d' : ℕ}
    (h : Small k z d) (hle : d ≤ d') : Small k z d' := by
  exact h.imp_right fun h => ⟨h.1,h.2.trans hle⟩

lemma quotientIntegral {K : Type u} [CommRing K] [Algebra k K]
    {q : Ideal R} (φ : R →ₐ[k] K) (h : ∀ x, φ x = 0 ↔ x ∈ q) {x : R}
    (hx : IsIntegral k (Ideal.Quotient.mk q x)) : IsIntegral k (φ x) := by
  let g := Ideal.Quotient.liftₐ q φ (fun x hx => (h _).mpr hx)
  exact hx.map g

set_option maxHeartbeats 1200000 in
lemma chooseCurve {ι : Type*} [Fintype ι] (S : Subalgebra k R) (s : Finset R)
    (hS : Algebra.adjoin k (s : Set R) = S)
    (P : Ideal R) [hp : P.IsPrime] (hs : ∀ x ∈ S, x ∈ P → x = 0)
    (z : R) (hz : z ≠ 0) (hP : P ∈ (Ideal.span {z}).minimalPrimes)
    (y : ι → R) :
    ∃ d : ℕ, ∀ w : R, w ≠ 0 → ∃ (q M : Ideal R), q.IsPrime ∧ M.IsMaximal ∧ q < M ∧
      P ≤ M ∧ w ∉ q ∧ Projection S (fun i : Option ι => i.elim z y) q M d ∧
      Transcendental k (Ideal.Quotient.mk q z) := by
  obtain ⟨n,t,ht,ha⟩ := chooseCoordinates P S hs
  have he : Algebra.trdeg k (R ⧸ P) = n := by
    simpa using ht.lift_cardinalMk_eq_trdeg.symm
  obtain ⟨hd,hd'⟩ := principalDimension P z hz hP he
  let A := Algebra.adjoin k (Set.range t)
  let v := fun i : Option ι => i.elim z y
  choose d u hu hf using fun i => genericDegree t (ht.1.of_comp (Ideal.Quotient.mkₐ k P)) hd' (v i)
  choose b hb hg using fun a : s =>
    integralAfter A a.val (ha _ (by rw [← hS]; exact Algebra.subset_adjoin a.property))
  refine ⟨Finset.univ.sup d,fun w hw => ?_⟩
  obtain ⟨q,M,hq,hM,hle,hpm,havoid,ht',hz'⟩ :=
    cutThrough P z hz hP t hd hd' ht (w:=w * (∏ j, u j) * (∏ a, b a))
      (mul_ne_zero (mul_ne_zero hw (Finset.prod_ne_zero_iff.mpr fun i _ => hu i))
        (Finset.prod_ne_zero_iff.mpr fun i _ => hb i))
  have hw' : w ∉ q := fun h => havoid (q.mul_mem_right _ (q.mul_mem_right _ h))
  have hu' (i) : u i ∉ q := fun h => havoid (q.mul_mem_right _
    (q.mul_mem_left _ (q.prod_mem (Finset.mem_univ i) h)))
  have hb' (a) : b a ∉ q := fun h => havoid (q.mul_mem_left _
    (q.prod_mem (Finset.mem_univ a) h))
  refine ⟨q,M,hq,hM,hle,hpm,hw',?_,hz'⟩
  intro K _ _ φ L _ _ _ ψ hfrac hφ hψ
  have hker (x) (hx : φ x = 0) := (hψ _).mpr (hle.le ((hφ _).mp hx))
  have htK (i) : IsIntegral k (φ (t i)) := quotientIntegral φ hφ (ht' i)
  refine ⟨?_,fun i => smallMono (hf i φ ψ hfrac hker ((hφ _).not.mpr (hu' i)) htK)
    (Nat.mul_le_mul_right _ (Finset.le_sup (f:=d) (Finset.mem_univ i)))⟩
  rw [← hS]
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    let j : s := ⟨a,ha⟩
    exact hg j φ ((hφ _).not.mpr (hb' j)) (fun _ => integralCoeff t φ htK)
  | algebraMap a => rw [φ.commutes]; exact isIntegral_algebraMap
  | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb

end BCHM.NV.Cutting
end
