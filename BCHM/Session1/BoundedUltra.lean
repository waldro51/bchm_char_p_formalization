module

public import BCHM.Types.Bounded
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.RingHom.Flat
import BCHM.Session1.BoundedAdic
public import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import StacksFrontier.FieldTheory.Separable.TFAE

/-! Ring ultraproducts of varying fields and their polynomial rings.
The ordinary polynomial ring of the ultraproduct is exactly the subring
of classes of families of eventually bounded total degree. -/
@[expose] public noncomputable section
open Filter MvPolynomial
open scoped Classical
universe u
namespace BCHM.Bounded.Ultra
variable (U : Ultrafilter ℕ) (R : ℕ → Type u) [∀ i, CommRing (R i)]

def negligible : Ideal (∀ i, R i) where
  carrier := {x | ∀ᶠ i in U, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' {a b} ha hb := by
    filter_upwards [show ∀ᶠ i in U, a i = 0 from ha,show ∀ᶠ i in U, b i = 0 from hb] with i hi hj
    exact (congrArg₂ (· + ·) hi hj).trans (zero_add _)
  smul_mem' a b hb := by
    filter_upwards [show ∀ᶠ i in U, b i = 0 from hb] with i hi
    exact (congrArg (a i * ·) hi).trans (mul_zero _)

abbrev Star := (∀ i, R i) ⧸ negligible U R

def mk : (∀ i, R i) →+* Star U R := Ideal.Quotient.mk _
theorem onto : Function.Surjective (mk U R) := Ideal.Quotient.mk_surjective

variable {R}
theorem mk_eq_iff {x y : ∀ i, R i} :
    mk U R x = mk U R y ↔ ∀ᶠ i in U, x i = y i := by
  rw [mk,Ideal.Quotient.eq]
  change (∀ᶠ i in U, x i - y i = 0) ↔ _
  simp only [sub_eq_zero]

theorem mk_zero_iff {x : ∀ i, R i} :
    mk U R x = 0 ↔ ∀ᶠ i in U, x i = 0 := by
  rw [← map_zero (mk U R),mk_eq_iff]; rfl

theorem mk_ne_iff {x y : ∀ i, R i} :
    mk U R x ≠ mk U R y ↔ ∀ᶠ i in U, x i ≠ y i := by
  simp only [Ne,mk_eq_iff,Ultrafilter.eventually_not]

theorem mk_ne_zero_iff {x : ∀ i, R i} :
    mk U R x ≠ 0 ↔ ∀ᶠ i in U, x i ≠ 0 := by
  simp only [Ne,mk_zero_iff,Ultrafilter.eventually_not]

variable (R)
instance [∀ i, IsDomain (R i)] : (negligible U R).IsPrime := by
  refine ⟨?_,fun {a b} h => ?_⟩
  · apply (Ideal.ne_top_iff_one _).mpr
    exact fun h => ((show ∀ᶠ i in U, (1 : R i) = 0 from h).exists.elim
      fun _ hi => one_ne_zero hi)
  change (∀ᶠ i in U, a i = 0) ∨ ∀ᶠ i in U, b i = 0
  exact Ultrafilter.eventually_or.mp ((show ∀ᶠ i in U, a i * b i = 0 from h).mono
    fun _ hi => mul_eq_zero.mp hi)

instance field (k : ℕ → Type u) [∀ i, Field (k i)] : Field (Star U k) := by
  apply IsField.toField
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  rintro z hz
  obtain ⟨x,rfl⟩ := onto U k z
  refine ⟨mk U k (fun i => (x i)⁻¹),?_⟩
  rw [← map_mul,← map_one (mk U k),mk_eq_iff]
  exact (mk_ne_zero_iff U |>.mp hz).mono fun _ h => mul_inv_cancel₀ h

variable {R} {S : ℕ → Type u} [∀ i, CommRing (S i)]

def induce (f : ∀ i, R i →+* S i) : Star U R →+* Star U S :=
  Ideal.Quotient.lift _ ((mk U S).comp (RingHom.pi (fun i => (f i).comp (Pi.evalRingHom R i))))
    (fun x hx => (mk_zero_iff U).mpr ((show ∀ᶠ i in U, x i = 0 from hx).mono
      fun i hi => (congrArg (f i) hi).trans (map_zero _)))

@[simp] theorem induce_mk (f : ∀ i, R i →+* S i) (x : ∀ i, R i) :
    induce U f (mk U R x) = mk U S (fun i => f i (x i)) := rfl

theorem span_iff {ι : Type*} [Fintype ι] (v : ι → ∀ i, R i) (x : ∀ i, R i) :
    mk U R x ∈ Ideal.span (Set.range (fun j => mk U R (v j))) ↔
      ∀ᶠ i in U, x i ∈ Ideal.span (Set.range (fun j => v j i)) := by
  simp only [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    choose w hw using fun j => onto U R (c j)
    simp only [← hw,← map_mul,← map_sum,mk_eq_iff,Finset.sum_apply,Pi.mul_apply] at hc
    exact hc.mono fun i hi => ⟨fun j => w j i,hi⟩
  · intro h
    have hh (i : ℕ) : ∃ w : ι → R i, (∃ c : ι → R i, ∑ j, c j * v j i = x i) →
        ∑ j, w j * v j i = x i := by
      by_cases hi : ∃ c : ι → R i, ∑ j, c j * v j i = x i
      · exact ⟨_,fun _ => hi.choose_spec⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose w hw using hh
    refine ⟨fun j => mk U R (fun i => w i j),?_⟩
    simp only [← map_mul,← map_sum,mk_eq_iff,Finset.sum_apply,Pi.mul_apply]
    exact h.mono fun i hi => hw i hi

variable (R) (σ : Type) [Fintype σ]
abbrev Poly (R : ℕ → Type u) [∀ i, CommRing (R i)] (σ : Type) (i : ℕ) :=
  MvPolynomial σ (R i)

def embed : MvPolynomial σ (Star U R) →+* Star U (Poly R σ) :=
  eval₂Hom (induce U (S := Poly R σ) (fun _ => C)) (fun j => mk U _ (fun _ => X j))

def realize : MvPolynomial σ (∀ i, R i) →+* (∀ i, Poly R σ i) :=
  RingHom.pi fun i => MvPolynomial.map (Pi.evalRingHom R i)

theorem embed_map (p : MvPolynomial σ (∀ i, R i)) :
    embed U R σ (MvPolynomial.map (mk U R) p) = mk U _ (realize R σ p) := by
  suffices h : (embed U R σ).comp (MvPolynomial.map (mk U R)) =
      (mk U (Poly R σ)).comp (realize R σ) from DFunLike.congr_fun h p
  ext a
  · rw [RingHom.comp_apply,RingHom.comp_apply,map_C,embed,eval₂Hom_C,induce_mk,RingHom.comp_apply]
    apply congrArg (mk U _)
    funext i
    exact (map_C (σ := σ) (Pi.evalRingHom R i) a).symm
  · rw [RingHom.comp_apply,map_X,embed,eval₂Hom_X',RingHom.comp_apply]
    apply congrArg (mk U _)
    funext i
    exact (map_X (Pi.evalRingHom R i) a).symm

theorem embed_injective : Function.Injective (embed U R σ) := by
  intro p q he
  obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective _ (onto U R) p
  obtain ⟨q,rfl⟩ := MvPolynomial.map_surjective _ (onto U R) q
  rw [embed_map,embed_map,mk_eq_iff] at he
  ext a
  rw [coeff_map,coeff_map,mk_eq_iff]
  filter_upwards [he] with i hi
  change MvPolynomial.map (Pi.evalRingHom R i) p = MvPolynomial.map (Pi.evalRingHom R i) q at hi
  exact (coeff_map _ p a).symm.trans ((congrArg (fun y => y.coeff a) hi).trans (coeff_map _ q a))

theorem bounded (p : MvPolynomial σ (Star U R)) :
    ∃ (D : ℕ) (x : ∀ i, Poly R σ i),
      (∀ i, (x i).totalDegree ≤ D) ∧ embed U R σ p = mk U _ x := by
  obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective _ (onto U R) p
  exact ⟨p.totalDegree,realize R σ p,fun i =>
    Finset.sup_mono (support_map_subset (Pi.evalRingHom R i) p),embed_map U R σ p⟩

theorem bounded_lift (x : ∀ i, Poly R σ i) (D : ℕ)
    (h : ∀ᶠ i in U, (x i).totalDegree ≤ D) :
    ∃ p : MvPolynomial σ (Star U R), embed U R σ p = mk U _ x := by
  let box : Finset (σ →₀ ℕ) :=
    (Finset.univ : Finset (σ → Fin (D+1))).image fun f =>
      Finsupp.equivFunOnFinite.symm (fun j => (f j).val)
  let p : MvPolynomial σ (∀ i, R i) :=
    ∑ a ∈ box, MvPolynomial.monomial a (fun i => (x i).coeff a)
  refine ⟨MvPolynomial.map (mk U R) p,?_⟩
  rw [embed_map,mk_eq_iff]
  filter_upwards [h] with i hi
  have hs : (x i).support ⊆ box := by
    intro a ha
    have hd (j : σ) : a j ≤ D := (le_degreeOf_of_mem_support j ha).trans
      ((degreeOf_le_totalDegree _ _).trans hi)
    exact Finset.mem_image.mpr ⟨fun j => ⟨a j,Nat.lt_succ_of_le (hd j)⟩,Finset.mem_univ _,
      Finsupp.ext (fun _ => rfl)⟩
  change MvPolynomial.map (Pi.evalRingHom R i) p = x i
  simp only [p,map_sum,map_monomial,Pi.evalRingHom_apply]
  conv_rhs => rw [← support_sum_monomial_coeff (x i)]
  exact (Finset.sum_subset hs (fun a _ h => by
    rw [notMem_support_iff.mp h,map_zero])).symm

end BCHM.Bounded.Ultra
end

/-! Bounds for equations of minimal primes and witnesses of nonprimality
reduce to the extension and contraction of ideals under the inclusion of
the polynomial ring in the ring ultraproduct. -/
@[expose] public noncomputable section
open Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Ultra
variable {U : Ultrafilter ℕ} {R : ℕ → Type u} [∀ i, CommRing (R i)]

lemma all_iff {α : ℕ → Type u} [∀ i, Nonempty (α i)] (p : ∀ i, α i → Prop) :
    (∀ᶠ i in U, ∀ x, p i x) ↔ ∀ x : ∀ i, α i, ∀ᶠ i in U, p i (x i) := by
  refine ⟨fun h x => h.mono (fun i hi => hi (x i)),fun h => ?_⟩
  have hh (i) : ∃ x : α i, p i x → ∀ y, p i y := by
    by_cases hs : ∀ y, p i y
    · exact ⟨Classical.arbitrary _,fun _ => hs⟩
    push Not at hs
    obtain ⟨x,hx⟩ := hs
    exact ⟨x,fun h => (hx h).elim⟩
  choose x hx using hh
  exact (h x).mono hx

def internal (U : Ultrafilter ℕ) (P : ∀ i, Ideal (R i)) : Ideal (Star U R) where
  carrier := {z | ∃ x, mk U R x = z ∧ ∀ᶠ i in U, x i ∈ P i}
  zero_mem' := ⟨0,map_zero _,Eventually.of_forall (fun _ => zero_mem _)⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨x+y,map_add _ _ _,(hx.and hy).mono (fun _ h => add_mem h.1 h.2)⟩
  smul_mem' := by
    rintro z _ ⟨x,rfl,hx⟩
    obtain ⟨y,rfl⟩ := onto U R z
    exact ⟨y*x,map_mul _ _ _,hx.mono (fun i h => Ideal.mul_mem_left _ _ h)⟩

theorem internal_mem (P : ∀ i, Ideal (R i)) (x : ∀ i, R i) :
    mk U R x ∈ internal U P ↔ ∀ᶠ i in U, x i ∈ P i := by
  refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,he,h⟩
  filter_upwards [h,(mk_eq_iff U).mp he] with i hi he
  rwa [← he]

theorem internal_le (P Q : ∀ i, Ideal (R i)) :
    internal U P ≤ internal U Q ↔ ∀ᶠ i in U, P i ≤ Q i := by
  change _ ↔ ∀ᶠ i in U, ∀ x, x ∈ P i → x ∈ Q i
  rw [all_iff]
  simp only [Ultrafilter.eventually_imp,← internal_mem]
  refine ⟨fun h _ hx => h hx,fun h z hz => ?_⟩
  obtain ⟨x,rfl⟩ := onto U R z
  exact h x hz

theorem internal_proper (P : ∀ i, Ideal (R i)) :
    internal U P ≠ ⊤ ↔ ∀ᶠ i in U, P i ≠ ⊤ := by
  simp only [Ideal.ne_top_iff_one,Ultrafilter.eventually_not]
  rw [← map_one (mk U R),internal_mem]; rfl

theorem internal_prime (P : ∀ i, Ideal (R i)) :
    (internal U P).IsPrime ↔ ∀ᶠ i in U, (P i).IsPrime := by
  simp only [Ideal.isPrime_iff,eventually_and,internal_proper]
  apply and_congr_right
  intro _
  change _ ↔ ∀ᶠ i in U, ∀ x y, x * y ∈ P i → x ∈ P i ∨ y ∈ P i
  rw [all_iff]
  simp only [all_iff (fun i y => _ * y ∈ P i → _ ∈ P i ∨ y ∈ P i),
    Ultrafilter.eventually_imp,Ultrafilter.eventually_or]
  constructor
  · intro h x y
    have he := @h (mk U R x) (mk U R y)
    rw [← map_mul,internal_mem,internal_mem,internal_mem] at he
    exact he
  · intro h x y
    obtain ⟨x,rfl⟩ := onto U R x
    obtain ⟨y,rfl⟩ := onto U R y
    rw [← map_mul,internal_mem,internal_mem,internal_mem]
    exact h x y

theorem internal_span {ι : Type*} [Fintype ι] (v : ι → ∀ i, R i) :
    internal U (fun i => Ideal.span (Set.range (fun j => v j i))) =
      Ideal.span (Set.range (fun j => mk U R (v j))) := by
  ext z
  obtain ⟨x,rfl⟩ := onto U R z
  rw [internal_mem,span_iff]

lemma pad {n d B : ℕ} {k : Type u} [Field k] (f : Fin d → Bounded.Poly n k)
    (h : ∀ i, (f i).totalDegree ≤ B) (hd : d ≤ B) : Equations (Ideal.span (Set.range f)) B := by
  let t (i : Fin B) : Bounded.Poly n k := if h : i.val < d then f ⟨i,h⟩ else 0
  refine ⟨t,fun i => ?_,?_⟩
  · unfold t
    split
    · exact h _
    · simp
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i.castLE hd,by simp [t]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      unfold t
      split
      · exact Submodule.subset_span (Set.mem_range_self _)
      · exact zero_mem _

variable {k : ℕ → Type u} [∀ i, Field (k i)] {n d : ℕ}

theorem span_map {f : Fin d → MvPolynomial (Fin n) (Star U k)}
    {x : Fin d → ∀ i, Poly k (Fin n) i}
    (hf : ∀ j, embed U k (Fin n) (f j) = mk U _ (x j)) :
    (Ideal.span (Set.range f)).map (embed U k (Fin n)) =
      internal U (fun i => Ideal.span (Set.range (fun j => x j i))) := by
  rw [internal_span,Ideal.map_span,← Set.range_comp]
  simp only [Function.comp_def,hf]

def Transfer (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)] (n : ℕ) : Prop :=
  (∀ I : Ideal (MvPolynomial (Fin n) (Star U k)),
    (I.map (embed U k (Fin n))).comap (embed U k (Fin n)) = I) ∧
  (∀ I : Ideal (MvPolynomial (Fin n) (Star U k)), I.IsPrime →
    (I.map (embed U k (Fin n))).IsPrime)

theorem minimal_equations (hu : (U : Filter ℕ) ≤ atTop) (ht : Transfer U k n)
    (I : Ideal (MvPolynomial (Fin n) (Star U k))) (J P : ∀ i, Ideal (Poly k (Fin n) i))
    (he : I.map (embed U k (Fin n)) = internal U J)
    (h : ∀ᶠ i in U, P i ∈ (J i).minimalPrimes) :
    ∀ᶠ i in U, Equations (P i) i := by
  let Q := (internal U P).comap (embed U k (Fin n))
  have hi : I ≤ Q := Ideal.map_le_iff_le_comap.mp (by
    rw [he, internal_le]
    exact h.mono fun _ h => h.1.2)
  have hp : (internal U P).IsPrime := (internal_prime P).mpr (h.mono fun _ h => h.1.1)
  have hq : Q.IsPrime := hp.comap _
  obtain ⟨d,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp Q.fg_of_isNoetherianRing
  choose D x hd hx using fun j => bounded U k (Fin n) (f j)
  let B (i) := Ideal.span (Set.range (fun j => x j i))
  have hb : Q.map (embed U k (Fin n)) = internal U B := by
    have hq' : Ideal.span (Set.range f) = Q := hf
    rw [← hq']; exact span_map hx
  have hbp : ∀ᶠ i in U, (B i).IsPrime := (internal_prime B).mp (hb ▸ ht.2 Q hq)
  have hl : ∀ᶠ i in U, B i ≤ P i := (internal_le B P).mp (by
    rw [← hb]; exact Ideal.map_le_iff_le_comap.mpr le_rfl)
  have hr : ∀ᶠ i in U, J i ≤ B i := (internal_le J B).mp (by
    rw [← he,← hb]; exact Ideal.map_mono hi)
  have H : ∀ᶠ i in U, ∀ j, D j ≤ i :=
    eventually_all.mpr fun _ => (eventually_ge_atTop _).filter_mono hu
  filter_upwards [h,hbp,hl,hr,H,(eventually_ge_atTop d).filter_mono hu] with i hi hp hl hr hD hi'
  rw [le_antisymm (hi.2 ⟨hp,hr⟩ hl) hl]
  exact pad _ (fun j => (hd j i).trans (hD j)) hi'

theorem zero_divisor (hu : (U : Filter ℕ) ≤ atTop) (ht : Transfer U k n)
    (I : Ideal (MvPolynomial (Fin n) (Star U k))) (J : ∀ i, Ideal (Poly k (Fin n) i))
    (he : I.map (embed U k (Fin n)) = internal U J) :
    ∀ᶠ i in U, (J i ≠ ⊤ ∧ ¬ (J i).IsPrime) →
      ∃ a b : Poly k (Fin n) i, a.totalDegree ≤ i ∧ b.totalDegree ≤ i ∧
        a ∉ J i ∧ b ∉ J i ∧ a*b ∈ J i := by
  rw [Ultrafilter.eventually_imp,eventually_and,← internal_proper,Ultrafilter.eventually_not,← internal_prime,← he]
  rintro ⟨hne,hp⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := (Ideal.not_isPrime_iff.mp (mt (ht.2 I) hp)).resolve_left
    (fun hi => hne (by rw [hi,Ideal.map_top]))
  obtain ⟨a,f,hf,hf'⟩ := bounded U k (Fin n) x
  obtain ⟨b,g,hg,hg'⟩ := bounded U k (Fin n) y
  have transfer (z : MvPolynomial (Fin n) (Star U k)) {w : ∀ i, Poly k (Fin n) i}
      (hw : embed U k (Fin n) z = mk U _ w) :
      z ∈ I ↔ ∀ᶠ i in U, w i ∈ J i := by
    conv_lhs => rw [← ht.1 I]
    rw [Ideal.mem_comap,he,hw,internal_mem]
  have ha := Ultrafilter.eventually_not.mpr (mt (transfer _ hf').mpr hx)
  have hb := Ultrafilter.eventually_not.mpr (mt (transfer _ hg').mpr hy)
  have hc := (transfer (x*y) (w := f*g) (by rw [map_mul,hf',hg',map_mul])).mp hxy
  filter_upwards [ha,hb,hc,(eventually_ge_atTop a).filter_mono hu,
    (eventually_ge_atTop b).filter_mono hu] with i hi hj hk hl hm
  exact ⟨_,_,(hf i).trans hl,(hg i).trans hm,hi,hj,hk⟩

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem membership (hu : (U : Filter ℕ) ≤ atTop) (ht : Transfer U k n)
    {f : Fin d → MvPolynomial (Fin n) (Star U k)}
    {x : Fin d → ∀ i, Poly k (Fin n) i}
    (hf : ∀ j, embed U k (Fin n) (f j) = mk U _ (x j)) (g : ∀ i, Poly k (Fin n) i)
    (h : ∀ᶠ i in U, g i ∈ Ideal.span (Set.range (fun j => x j i)) ∧ (g i).totalDegree ≤ d) :
    ∀ᶠ i in U, ∃ v : Fin d → Poly k (Fin n) i,
      (∀ j, (v j).totalDegree ≤ i) ∧ g i = ∑ j, x j i * v j := by
  obtain ⟨a,ha⟩ := bounded_lift U k (Fin n) g d (h.mono fun _ h => h.2)
  have ha' : a ∈ Ideal.span (Set.range f) := by
    rw [← ht.1 (Ideal.span _),Ideal.mem_comap,span_map hf,ha,internal_mem]
    exact h.mono fun _ h => h.1
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha'
  choose D w hw hw' using fun j => bounded U k (Fin n) (v j)
  have eq : ∀ᶠ i in U, ∑ j, w j i * x j i = g i := by
    have ht : mk U _ (∑ j, w j * x j) = mk U _ g := by
      rw [← ha,← hv,map_sum,map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_mul,hw',hf]
    rw [mk_eq_iff] at ht
    simpa only [Finset.sum_apply,Pi.mul_apply] using ht
  have H : ∀ᶠ i in U, ∀ j, D j ≤ i :=
    eventually_all.mpr fun _ => (eventually_ge_atTop _).filter_mono hu
  filter_upwards [H,eq] with i hi he
  exact ⟨fun j => w j i,fun j => (hw j i).trans (hi j),by simpa only [mul_comm] using he.symm⟩

end BCHM.Bounded.Ultra
end

/-! The three polynomial boundedness statements over fields from the
extension-contraction properties of the standard inclusion. -/
@[expose] public noncomputable section
open Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Ultra

theorem uniform (n d : ℕ)
    (transfer : ∀ (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)], Transfer U k n) :
    ∃ B : ℕ, ∀ (k : Type u) [Field k] (f : Fin d → Bounded.Poly n k),
      (∀ i, (f i).totalDegree ≤ d) →
      let I := Ideal.span (Set.range f)
      (∀ P ∈ I.minimalPrimes, Equations P B) ∧
      ((I ≠ ⊤ ∧ ¬ I.IsPrime) → ∃ a b : Bounded.Poly n k, a.totalDegree ≤ B ∧
        b.totalDegree ≤ B ∧ a ∉ I ∧ b ∉ I ∧ a*b ∈ I) ∧
      (∀ g ∈ I, g.totalDegree ≤ d → ∃ h : Fin d → Bounded.Poly n k,
        (∀ i, (h i).totalDegree ≤ B) ∧ g = ∑ i, f i * h i) := by
  by_contra h
  simp only [not_exists,not_forall,not_imp] at h
  choose k hk v hv hbad using h
  letI : ∀ i, Field (k i) := hk
  obtain ⟨U,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let x (j : Fin d) := fun i => v i j
  choose f hf using fun j => bounded_lift U k (Fin n) (x j) d
    (Eventually.of_forall fun i => hv i j)
  let I := Ideal.span (Set.range f)
  let J (i : ℕ) := Ideal.span (Set.range (v i))
  have he : I.map (embed U k (Fin n)) = internal U J := span_map hf
  have ht := transfer U k
  have hm : ∀ᶠ i in U, ∀ P ∈ (J i).minimalPrimes, Equations P i := by
    rw [all_iff]
    intro P
    rw [Ultrafilter.eventually_imp]
    exact minimal_equations hu ht I J P he
  have hz := zero_divisor hu ht I J he
  have hg : ∀ᶠ i in U, ∀ g ∈ J i, g.totalDegree ≤ d →
      ∃ w : Fin d → Bounded.Poly n (k i),
        (∀ j, (w j).totalDegree ≤ i) ∧ g = ∑ j, v i j * w j := by
    rw [all_iff]
    intro g
    simp only [← and_imp]
    rw [Ultrafilter.eventually_imp]
    exact membership hu ht hf g
  obtain ⟨i,h1,h2,h3⟩ := (hm.and (hz.and hg)).exists
  exact hbad i ⟨h1,h2,h3⟩

end BCHM.Bounded.Ultra
end

/-! A monic-division criterion for flatness. A relation with a nonzero
coefficient descends modulo that coefficient to a flat intermediate ring.
After lifting, what remains is a sum of Koszul relations. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Bounded.Ultra
variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]

structure Division (φ : R →+* S) (a : R) (g : R →+* A) (e : A →+* S) : Prop where
  comm : ∀ x, e (g x) = φ x
  reduce : ∀ x : S, ∃ (b : A) (c : S), x = e b + φ a * c
  divides : ∀ b : A, φ a ∣ e b → g a ∣ b

lemma trivial_criterion (φ : R →+* S) :
    φ.Flat ↔ ∀ {l : ℕ} {f : Fin l → R} {x : Fin l → S},
      ∑ i, φ (f i) * x i = 0 →
      ∃ (k : ℕ) (a : Fin l → Fin k → R) (y : Fin k → S),
        (∀ i, x i = ∑ j, φ (a i j) * y j) ∧ ∀ j, ∑ i, f i * a i j = 0 := by
  letI := φ.toAlgebra
  exact Module.Flat.iff_forall_isTrivialRelation

lemma flat_of_division [IsDomain S] (φ : R →+* S) (hi : Function.Injective φ)
    (h : ∀ a, a ≠ 0 → ∃ (A : Type u) (_ : CommRing A)
      (g : R →+* A) (e : A →+* S), g.Flat ∧ Division φ a g e) : φ.Flat := by
  rw [trivial_criterion]
  intro l f x hx
  by_cases hf : ∀ i, f i = 0
  · exact ⟨l,fun i j => if j = i then 1 else 0,x,
      fun i => by simp,fun j => by simp [hf]⟩
  push Not at hf
  obtain ⟨p,hp⟩ := hf
  obtain ⟨A,_,g,e,hg,hg'⟩ := h (f p) hp
  choose b c he using fun i => hg'.reduce (x i)
  let t := ∑ i, φ (f i) * c i
  have hr : e (∑ i, g (f i) * b i) = φ (f p) * (-t) := by
    simp only [map_sum,map_mul,hg'.comm]
    simp only [he,mul_add,Finset.sum_add_distrib,← mul_assoc] at hx
    rw [mul_neg,eq_neg_of_add_eq_zero_left hx]
    simp only [t,Finset.mul_sum,mul_left_comm,mul_assoc]
  obtain ⟨w,hw⟩ := hg'.divides _ ⟨-t,hr⟩
  have hw' : e w = -t := by
    rw [hw,map_mul,hg'.comm] at hr
    exact mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr hp) hr
  let v (i) := b i - if i = p then w else 0
  have hv : ∑ i, g (f i) * v i = 0 := by
    simp only [v,mul_sub,Finset.sum_sub_distrib,hw,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,sub_self]
  obtain ⟨k,a,y,ha,hy⟩ := (trivial_criterion g).mp hg hv
  let d (i j : Fin l) := (if j = i then f p else 0) - (if i = p then f j else 0)
  have hd (j) : ∑ i, f i * d i j = 0 := by
    simp [d,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_comm]
  refine ⟨k+l,fun i => Fin.append (a i) (d i),Fin.append (e ∘ y) c,?_,?_⟩
  · intro i
    have ht : ∑ j, φ (d i j) * c j = φ (f p) * c i - if i = p then t else 0 := by
      by_cases h : i = p <;> simp [d,map_sub,sub_mul,apply_ite φ,ite_mul,Finset.sum_sub_distrib,h,t]
    have hz : e (v i) = ∑ j, φ (a i j) * e (y j) := by
      rw [ha]
      simp only [map_sum,map_mul,hg'.comm]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply,← hz,ht]
    by_cases h : i = p <;> simp only [v,h,ite_true,ite_false,map_sub,map_zero,hw',he] <;> ring
  · intro j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.append_left] using hy j
    | right j => simpa only [Fin.append_right] using hd j

end BCHM.Bounded.Ultra
end

/-! Division by a monic polynomial over an ultraproduct. Only the degree
in the last variable is bounded. The coefficient rings can vary freely. -/
@[expose] public noncomputable section
open Filter Polynomial
open scoped Classical
universe u
namespace BCHM.Bounded.Ultra
variable (U : Ultrafilter ℕ) (R : ℕ → Type u) [∀ i, CommRing (R i)]

abbrev Uni (R : ℕ → Type u) [∀ i, CommRing (R i)] := fun i => Polynomial (R i)

def uni : (Star U R)[X] →+* Star U (Uni R) :=
  eval₂RingHom (induce U (S := Uni R) (fun _ => C)) (mk U _ (fun _ => X))

@[simp] theorem uni_C (x : Star U R) :
    uni U R (C x) = induce U (S := Uni R) (fun _ => C) x := by
  rw [uni,coe_eval₂RingHom,eval₂_C]

@[simp] theorem uni_X : uni U R X = mk U (Uni R) (fun _ => X) := by
  rw [uni,coe_eval₂RingHom,eval₂_X]

def univary : (∀ i, R i)[X] →+* (∀ i, Uni R i) :=
  RingHom.pi fun i => mapRingHom (Pi.evalRingHom R i)

theorem uni_map (p : (∀ i, R i)[X]) :
    uni U R (p.map (mk U R)) = mk U _ (univary R p) := by
  suffices h : (uni U R).comp (mapRingHom (mk U R)) =
      (mk U (Uni R)).comp (univary R) from DFunLike.congr_fun h p
  ext a
  · change uni U R ((C a).map _) = _
    rw [map_C,uni_C,induce_mk,RingHom.comp_apply]
    apply congrArg (mk U _)
    funext i
    exact (map_C (Pi.evalRingHom R i)).symm
  · change uni U R (X.map _) = _
    rw [map_X,uni_X,RingHom.comp_apply]
    apply congrArg (mk U _)
    funext i
    exact (map_X (Pi.evalRingHom R i)).symm

lemma uni_coeff (p : (Star U R)[X]) {x : ∀ i, Uni R i} (h : uni U R p = mk U _ x) (j : ℕ) :
    p.coeff j = mk U R (fun i => (x i).coeff j) := by
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective _ (onto U R) p
  rw [uni_map,mk_eq_iff] at h
  rw [coeff_map,mk_eq_iff]
  filter_upwards [h] with i hi
  rw [← hi]
  exact (coeff_map (p := p) (Pi.evalRingHom R i) j).symm

lemma uni_injective : Function.Injective (uni U R) := by
  intro p q h
  obtain ⟨x,hx⟩ := onto U (Uni R) (uni U R p)
  ext j
  exact (uni_coeff U R p hx.symm j).trans (uni_coeff U R q (hx.trans h).symm j).symm

lemma uni_represent (p : (Star U R)[X]) :
    ∃ (D : ℕ) (x : ∀ i, Uni R i), (∀ i, (x i).natDegree ≤ D) ∧ uni U R p = mk U _ x := by
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective _ (onto U R) p
  exact ⟨p.natDegree,univary R p,fun i => natDegree_map_le,uni_map U R p⟩

lemma uni_lift {x : ∀ i, Uni R i} (D : ℕ) (h : ∀ᶠ i in U, (x i).natDegree ≤ D) :
    ∃ p : (Star U R)[X], uni U R p = mk U _ x := by
  let p : (∀ i, R i)[X] := ∑ j ∈ Finset.range (D+1), Polynomial.C (fun i => (x i).coeff j) * Polynomial.X^j
  refine ⟨p.map (mk U R),?_⟩
  rw [uni_map,mk_eq_iff]
  filter_upwards [h] with i hi
  change p.map (Pi.evalRingHom R i) = x i
  simp only [p,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X,
    Pi.evalRingHom_apply]
  exact ((x i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hi)).symm

lemma uni_monic {p : (Star U R)[X]} (hp : p.Monic) {x : ∀ i, Uni R i}
    (h : uni U R p = mk U _ x) {D : ℕ} (hd : ∀ i, (x i).natDegree ≤ D) :
    ∀ᶠ i in U, (x i).Monic := by
  have ht : ∀ᶠ i in U, (x i).coeff p.natDegree = 1 := by
    have h1 := hp.coeff_natDegree
    rw [uni_coeff U R _ h,← map_one (mk U R),mk_eq_iff] at h1
    exact h1
  have hs : ∀ᶠ i in U, ∀ j ∈ Finset.range (D+1), p.natDegree < j → (x i).coeff j = 0 := by
    apply (Finset.range (D+1)).eventually_all.mpr
    intro j hj
    rw [Ultrafilter.eventually_imp]
    intro h'
    have h0 := coeff_eq_zero_of_natDegree_lt h'.exists.choose_spec
    rw [uni_coeff U R _ h,mk_zero_iff] at h0
    exact h0
  filter_upwards [ht,hs] with i hi h'
  apply monic_of_natDegree_le_of_coeff_eq_one _ _ hi
  by_contra! hl
  have hh := h' (x i).natDegree (Finset.mem_range.mpr (Nat.lt_succ_of_le (hd i))) hl
  exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hl)) hh

lemma uni_reduce (p : (Star U R)[X]) (hp : IsUnit p.leadingCoeff) (x : Star U (Uni R)) :
    ∃ (b : (Star U R)[X]) (c : Star U (Uni R)), x = uni U R b + uni U R p * c := by
  let r := C ((hp.unit⁻¹).val)
  have hmon : (p*r).Monic := by
    rw [_root_.mul_comm p r]
    simpa only [Units.smul_def,smul_eq_C_mul,r] using
      monic_of_isUnit_leadingCoeff_inv_smul hp
  obtain ⟨D,w,hd,hw⟩ := uni_represent U R (p*r)
  obtain ⟨x,rfl⟩ := onto U _ x
  have hb := (uni_monic U R hmon hw hd).mono fun i hi =>
    (natDegree_modByMonic_le (x i) hi).trans (hd i)
  obtain ⟨b,he⟩ := uni_lift U R (x := fun i => x i %ₘ w i) D hb
  refine ⟨b,uni U R r * mk U _ (fun i => x i /ₘ w i),?_⟩
  rw [he,← mul_assoc,← _root_.map_mul,hw,← _root_.map_mul,← _root_.map_add,mk_eq_iff]
  exact Eventually.of_forall fun i => (modByMonic_add_div (x i) (w i)).symm

lemma uni_divides [∀ i, IsDomain (R i)] (p b : (Star U R)[X]) (hp : p ≠ 0)
    (h : uni U R p ∣ uni U R b) : p ∣ b := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨x,rfl⟩ := onto U _ z
  obtain ⟨_,w,_,hw⟩ := uni_represent U R p
  obtain ⟨D,y,hd,hy⟩ := uni_represent U R b
  have hw' : ∀ᶠ i in U, w i ≠ 0 := (mk_ne_zero_iff U).mp (hw ▸
    ((map_ne_zero_iff _ (uni_injective U R)).mpr hp))
  have h' := hz
  rw [hy,hw,← _root_.map_mul,mk_eq_iff] at h'
  have hb : ∀ᶠ i in U, (x i).natDegree ≤ D := by
    filter_upwards [h',hw'] with i hi hp
    by_cases h0 : x i = 0
    · simp [h0]
    have hh := hd i
    change y i = w i * x i at hi
    rw [hi,natDegree_mul hp h0] at hh
    exact (Nat.le_add_left _ _).trans hh
  obtain ⟨a,ha⟩ := uni_lift U R D hb
  exact ⟨a, uni_injective U R (by rw [_root_.map_mul,ha,hz])⟩

end BCHM.Bounded.Ultra
end

/-! The monic change of coordinates used in the flatness induction. The
change is chosen once over the standard polynomial ring, with its integer
exponents then held fixed throughout the family. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Polynomial
universe u
namespace BCHM.Bounded.Ultra
variable {R A S T : Type u} [CommRing R] [CommRing A] [CommRing S] [CommRing T]

theorem Division.extend {φ : R →+* S} {a : R} {g : R →+* A} {e : A →+* S}
    (d : Division φ a g e) (f : A →+* T) (h : f (g a) = 0) :
    ∃ u : S →+* T, ∀ y, u (e y) = f y := by
  choose b c hb using d.reduce
  have he (x : S) (y : A) (z : S) (hxy : x = e y + φ a * z) : f (b x) = f y := by
    have hh : φ a ∣ e (b x - y) := by
      rw [map_sub]
      refine ⟨z-c x,?_⟩
      linear_combination hxy - (hb x)
    obtain ⟨w,hw⟩ := d.divides _ hh
    exact sub_eq_zero.mp (by rw [← map_sub,hw,map_mul,h,zero_mul])
  refine ⟨{ toFun := fun x => f (b x)
            map_zero' := (he 0 0 0 (by simp)).trans (map_zero _)
            map_one' := (he 1 1 0 (by simp)).trans (map_one _)
            map_add' := ?_
            map_mul' := ?_ },fun y => he (e y) y 0 (by simp)⟩
  · intro x y
    refine (he (x*y) (b x*b y) (c x*y+e (b x)*c y) ?_).trans (map_mul _ _ _)
    rw [map_mul]
    linear_combination y * hb x + e (b x) * hb y
  · intro x y
    exact (he (x+y) (b x+b y) (c x+c y) (by
      rw [map_add,mul_add,add_add_add_comm,← hb,← hb])).trans (map_add _ _ _)

theorem Division.ext {φ : R →+* S} {a : R} {g : R →+* A} {e : A →+* S}
    (d : Division φ a g e) {f u : S →+* T} (hf : f (φ a) = 0)
    (h : ∀ y, f (e y) = u (e y)) (x : S) : f x = u x := by
  have hu : u (φ a) = 0 := by rw [← d.comm,← h,d.comm,hf]
  obtain ⟨b,c,rfl⟩ := d.reduce x
  rw [map_add,map_add,map_mul,map_mul,hf,hu,h,zero_mul,zero_mul]

lemma poly_flat (g : R →+* A) (h : g.Flat) : (Polynomial.mapRingHom g).Flat := by
  letI := g.toAlgebra
  letI : Algebra R[X] A[X] := Polynomial.algebra R A
  exact RingHom.Flat.isStableUnderBaseChange (R := R) (S := A) (R' := R[X]) (S' := A[X]) h

variable (U : Ultrafilter ℕ) {k : ℕ → Type u} [∀ i, Field (k i)] {n : ℕ}

def inducesEquiv {A B : ℕ → Type u} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    (e : ∀ i, A i ≃+* B i) : Star U A ≃+* Star U B :=
  RingEquiv.ofRingHom (induce U fun i => (e i).toRingHom)
    (induce U fun i => (e i).symm.toRingHom)
    (by apply RingHom.ext; intro x; obtain ⟨x,rfl⟩ := onto U _ x; simp)
    (by apply RingHom.ext; intro x; obtain ⟨x,rfl⟩ := onto U _ x; simp)

abbrev Aff (F : Type u) [Field F] (n : ℕ) := MvPolynomial (Fin n) F
def change (F : Type u) [Field F] (n D : ℕ) : Aff F (n+1) ≃+* (Aff F n)[X] :=
  ((NoetherNormalization.varChange ((MvPolynomial.X 0)^D : Aff F (n+1))).trans
    (MvPolynomial.finSuccEquiv F n)).toRingEquiv

lemma change_leading {F : Type u} [Field F] {f : Aff F (n+1)} (h : f ≠ 0) :
    IsUnit (change F n f.totalDegree f).leadingCoeff := by
  have he : NoetherNormalization.varChange ((MvPolynomial.X 0)^f.totalDegree : Aff F (n+1)) =
      NoetherNormalization.varChange f := by
    ext i
    simp [NoetherNormalization.varChange,NoetherNormalization.T1]
  simpa only [change,AlgEquiv.coe_toRingEquiv,he,
    AlgEquiv.trans_apply] using NoetherNormalization.varChange_leadingCoeff_isUnit f h

lemma change_C (F : Type u) [Field F] (n D : ℕ) (a : F) :
    change F n D (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
  simp [change,NoetherNormalization.varChange,NoetherNormalization.T1,
    MvPolynomial.finSuccEquiv_apply,MvPolynomial.eval₂Hom_C]

lemma change_zero (F : Type u) [Field F] (n D : ℕ) :
    change F n D (MvPolynomial.X 0) = Polynomial.X := by
  simp [change,NoetherNormalization.varChange,NoetherNormalization.T1,
    MvPolynomial.finSuccEquiv_X_zero]

lemma change_succ (F : Type u) [Field F] (n D : ℕ) (j : Fin n) :
    change F n D (MvPolynomial.X j.succ) =
      Polynomial.C (MvPolynomial.X j) + Polynomial.X ^ ((2 + D) ^ j.succ.val) := by
  simp [change,NoetherNormalization.varChange,NoetherNormalization.T1,
    MvPolynomial.finSuccEquiv_X_zero,MvPolynomial.finSuccEquiv_X_succ]

def coord (k : ℕ → Type u) [∀ i, Field (k i)] (n D : ℕ) :
    Star U (Poly k (Fin (n+1))) ≃+* Star U (Uni (Poly k (Fin n))) :=
  inducesEquiv U fun i => change (k i) n D

lemma coord_mk (D : ℕ) (x : ∀ i, Poly k (Fin (n+1)) i) :
    coord U k n D (mk U _ x) = mk U _ (fun i => change (k i) n D (x i)) := rfl

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 130000 in
lemma coord_embed (D : ℕ) (x : Aff (Star U k) (n+1)) :
    coord U k n D (embed U k (Fin (n+1)) x) =
      uni U (Poly k (Fin n)) ((change (Star U k) n D x).map (embed U k (Fin n))) := by
  suffices he : (coord U k n D).toRingHom.comp (embed U k (Fin (n+1))) =
      (uni U (Poly k (Fin n))).comp ((Polynomial.mapRingHom (embed U k (Fin n))).comp
        (change (Star U k) n D).toRingHom) from DFunLike.congr_fun he _
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨b,rfl⟩ := onto U k a
    change coord U k n D (embed U _ _ (MvPolynomial.C _)) =
      uni U (Poly k (Fin n)) ((change _ n D (MvPolynomial.C _)).map _)
    simp only [change_C,Polynomial.map_C,uni_C,embed,MvPolynomial.eval₂Hom_C,
      induce_mk,coord_mk]
  · intro a
    change coord U k n D (embed U _ _ (MvPolynomial.X a)) =
      uni U (Poly k (Fin n)) ((change _ n D (MvPolynomial.X a)).map _)
    cases a using Fin.cases with
    | zero =>
      simp only [change_zero,Polynomial.map_X,uni_X,embed,MvPolynomial.eval₂Hom_X',coord_mk]
    | succ i =>
      simp only [change_succ,Polynomial.map_add,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_X,map_add,map_pow,uni_C,uni_X,embed,MvPolynomial.eval₂Hom_X',coord_mk,
        induce_mk]
      rw [← map_pow (mk U (Uni (Poly k (Fin n)))),← map_add (mk U (Uni (Poly k (Fin n))))]
      rfl

lemma division_coordinate {a : Aff (Star U k) (n+1)} (ha : a ≠ 0) :
    Division (A := (Star U (Poly k (Fin n)))[X]) (embed U k (Fin (n+1))) a
      ((Polynomial.mapRingHom (embed U k (Fin n))).comp (change (Star U k) n a.totalDegree).toRingHom)
      ((coord U k n a.totalDegree).symm.toRingHom.comp (uni U (Poly k (Fin n)))) := by
  let E := coord U k n a.totalDegree
  let F := change (Star U k) n a.totalDegree
  let p := (F a).map (embed U k (Fin n))
  have hu : IsUnit p.leadingCoeff := by
    rw [show p = _ from rfl,Polynomial.leadingCoeff_map_of_injective (embed_injective U k (Fin n))]
    exact (change_leading ha).map _
  have hp : p ≠ 0 := fun h => by simp [h] at hu
  refine ⟨fun x => ?_,fun x => ?_,fun b h => ?_⟩
  · exact E.symm_apply_eq.mpr (coord_embed U _ x).symm
  · obtain ⟨b,c,hbc⟩ := uni_reduce U _ p hu (E x)
    refine ⟨b,E.symm c,E.injective ?_⟩
    change E x = E (E.symm (uni U (Poly k (Fin n)) b) + embed U _ _ a * E.symm c)
    rw [map_add,map_mul,E.apply_symm_apply,E.apply_symm_apply,show E (embed U _ _ a) = _ from
      coord_embed U _ a]
    exact hbc
  · apply uni_divides U _ p b hp
    obtain ⟨c,hc⟩ := h
    change E.symm (uni U (Poly k (Fin n)) b) = embed U _ _ a * c at hc
    refine ⟨E c,?_⟩
    rw [← E.apply_symm_apply (uni U (Poly k (Fin n)) b),hc,map_mul]
    exact congrArg (· * E c) (coord_embed U _ a)

lemma flat (k : ℕ → Type u) [∀ i, Field (k i)] (n : ℕ) :
    (embed U k (Fin n)).Flat := by
  induction n with
  | zero =>
    apply RingHom.Flat.of_isField
    exact MulEquiv.isField (Field.toIsField (Star U k)) (MvPolynomial.isEmptyRingEquiv (Star U k) (Fin 0)).toMulEquiv
  | succ n ih =>
    apply flat_of_division _ (embed_injective U k _)
    intro a ha
    exact ⟨(Star U (Poly k (Fin n)))[X],inferInstance,_,_,(RingHom.Flat.of_bijective (f := (change (Star U k) n a.totalDegree).toRingHom)
      (change (Star U k) n a.totalDegree).bijective).comp (poly_flat _ ih),
      division_coordinate U ha⟩

end BCHM.Bounded.Ultra
end

/-! Relative algebraic closure in the generic fibre. A monic relation with
bounded coefficients forces a uniform degree bound on the root in every
fibre fraction field. -/

@[expose] public noncomputable section
open Filter
open scoped Classical Polynomial
universe u
namespace BCHM.Bounded.Ultra

section Degree
open MvPolynomial
variable {k : Type u} [Field k] {σ : Type} [Fintype σ]

lemma variable_bound (d : ℕ) {p : MvPolynomial σ k} (h : ∀ j, p.degreeOf j ≤ d) :
    p.totalDegree ≤ Fintype.card σ * d := by
  refine Finset.sup_le fun a ha => ?_
  change a.sum (fun _ e => e) ≤ _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : σ, d := Finset.sum_le_sum fun j _ =>
      (le_degreeOf_of_mem_support j ha).trans (h _)
    _ = _ := by simp

lemma monic_bound {m D : ℕ} (c : Fin m → MvPolynomial σ k)
    (hc : ∀ i, (c i).totalDegree ≤ D)
    (x : FractionRing (MvPolynomial σ k))
    (he : x^m = ∑ i : Fin m, algebraMap _ _ (c i) * x^(i:ℕ)) :
    ∃ y : MvPolynomial σ k, y.totalDegree ≤ Fintype.card σ * D ∧ algebraMap _ _ y = x := by
  have hi : IsIntegral (MvPolynomial σ k) x := by
    refine ⟨Polynomial.X^m - ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X^(i:ℕ),
      Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c),?_⟩
    change Polynomial.aeval x (Polynomial.X^m - ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X^(i:ℕ)) = 0
    simp only [map_sub,map_pow,map_sum,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,he,sub_self]
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  have hpow : y^m = ∑ i : Fin m, c i * y^(i:ℕ) := by
    apply IsFractionRing.injective _ (FractionRing (MvPolynomial σ k))
    rw [map_pow,he,map_sum]
    simp only [map_mul,map_pow]
  refine ⟨y,variable_bound D (fun j => ?_),rfl⟩
  by_cases hy : y = 0
  · simp [hy]
  by_contra! h
  have hpos : 0 < m*y.degreeOf j := by
    cases m with
    | zero => simp at hpow
    | succ n => exact Nat.mul_pos n.succ_pos (Nat.zero_lt_of_lt h)
  have hl : degreeOf j (y^m) < m*y.degreeOf j := by
    rw [hpow]
    refine (degreeOf_sum_le _ _ _).trans_lt ((Finset.sup_lt_iff hpos).mpr fun i _ => ?_)
    calc
      _ ≤ degreeOf j (c i) + degreeOf j (y^(i:ℕ)) := degreeOf_mul_le _ _ _
      _ ≤ D + (i:ℕ)*degreeOf j y :=
        Nat.add_le_add ((degreeOf_le_totalDegree _ _).trans (hc i)) (degreeOf_pow_le _ _ _)
      _ < (i.val+1)*degreeOf j y := by rw [Nat.succ_mul,add_comm]; omega
      _ ≤ m * _ := Nat.mul_le_mul_right _ i.isLt
  exact hl.ne (degreeOf_pow_eq _ _ _ hy)

end Degree

variable {U : Ultrafilter ℕ} {k : ℕ → Type u} [∀ i, Field (k i)] {σ : Type} [Fintype σ]

abbrev Q (k : ℕ → Type u) [∀ i, Field (k i)] (σ : Type) (i : ℕ) :=
  FractionRing (Poly k σ i)

def fractions (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)] (σ : Type) :
    Star U (Poly k σ) →+* Star U (Q k σ) :=
  induce U (fun i => algebraMap (Poly k σ i) (Q k σ i))

lemma fractions_injective : Function.Injective (fractions U k σ) := by
  intro x y h
  obtain ⟨a,rfl⟩ := onto U _ x
  obtain ⟨b,rfl⟩ := onto U _ y
  rw [fractions,induce_mk,induce_mk,mk_eq_iff] at h
  exact (mk_eq_iff U).mpr (h.mono fun i hi => IsFractionRing.injective _ _ hi)

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 100000 in
lemma standard_root {m : ℕ} (c : Fin m → MvPolynomial σ (Star U k))
    (x : Star U (Q k σ))
    (he : x^m = ∑ j : Fin m, fractions U k σ (embed U k σ (c j)) * x^(j:ℕ)) :
    ∃ y : MvPolynomial σ (Star U k), fractions U k σ (embed U k σ y) = x := by
  obtain ⟨v,rfl⟩ := onto U _ x
  choose D a ha hb using fun j => bounded U k σ (c j)
  have hh : ∀ᶠ i in U, v i ^ m = ∑ j : Fin m, algebraMap _ _ (a j i) * v i ^ (j:ℕ) := by
    simp only [hb,fractions,induce_mk,← map_pow,← map_mul,← map_sum,mk_eq_iff,
      Finset.sum_apply,Pi.mul_apply,Pi.pow_apply] at he
    exact he
  let N := Finset.univ.sup D
  have hn (i : ℕ) : ∃ y : Poly k σ i, y.totalDegree ≤ Fintype.card σ * N ∧
      (v i ^ m = ∑ j : Fin m, algebraMap _ _ (a j i) * v i ^ (j:ℕ) →
        algebraMap _ _ y = v i) := by
    by_cases h : v i ^ m = ∑ j : Fin m, algebraMap _ _ (a j i) * v i ^ (j:ℕ)
    · obtain ⟨y,hy,hy'⟩ := monic_bound (D := N) (fun j => a j i)
        (fun j => (ha j i).trans (Finset.le_sup (f := D) (Finset.mem_univ j))) (v i) h
      exact ⟨y,hy,fun _ => hy'⟩
    · exact ⟨0,by simp,fun h' => (h h').elim⟩
  choose y hy ht using hn
  obtain ⟨p,hp⟩ := bounded_lift U k σ y _ (Eventually.of_forall hy)
  refine ⟨p,?_⟩
  rw [hp,fractions,induce_mk,mk_eq_iff]
  exact hh.mono ht

section Fraction
variable {R S L K : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Field L] [Field K] [Algebra R S] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
  [Algebra R K] [IsFractionRing R K] [Algebra K L] [IsScalarTower R K L]

lemma closed_of_standard
    (h : ∀ (m : ℕ) (c : Fin m → R) (x : L),
      x^m = ∑ j : Fin m, algebraMap R L (c j) * x^(j:ℕ) → ∃ y, algebraMap R L y = x)
    (x : L) (hx : IsAlgebraic K x) : x ∈ Set.range (algebraMap K L) := by
  obtain ⟨r,hr,hi⟩ := ((IsFractionRing.isAlgebraic_iff R K L).mpr hx).exists_integral_multiple
  obtain ⟨p,hp,he⟩ := hi
  change Polynomial.aeval (r • x) p = 0 at he
  rw [hp.as_sum,map_add,map_pow,Polynomial.aeval_X,map_sum] at he
  simp only [map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X] at he
  obtain ⟨z,hz⟩ := h p.natDegree (fun j => -p.coeff j) (r • x) (by
    rw [eq_neg_of_add_eq_zero_left he,← Fin.sum_univ_eq_sum_range]
    simp only [map_neg,neg_mul,Finset.sum_neg_distrib])
  refine ⟨algebraMap R K z / algebraMap R K r,?_⟩
  rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,hz,Algebra.smul_def]
  exact mul_div_cancel_left₀ _ (by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)))

end Fraction

set_option maxHeartbeats 500000 in
lemma relative_closed {K L : Type u} [Field K] [Field L]
    [Algebra (Star U (Poly k σ)) L] [IsFractionRing (Star U (Poly k σ)) L]
    [Algebra (MvPolynomial σ (Star U k)) L] [Algebra (MvPolynomial σ (Star U k)) K]
    [IsFractionRing (MvPolynomial σ (Star U k)) K] [Algebra K L]
    [IsScalarTower (MvPolynomial σ (Star U k)) K L]
    (hφ : ∀ x, algebraMap _ L x = algebraMap _ L (embed U k σ x))
    (x : L) (hx : IsAlgebraic K x) : x ∈ Set.range (algebraMap K L) := by
  refine closed_of_standard (R := MvPolynomial σ (Star U k)) ?_ x hx
  intro m c x he
  let f : L →+* Star U (Q k σ) := IsFractionRing.lift fractions_injective
  have hf (a) : f (algebraMap _ L a) = fractions U k σ (embed U k σ a) := by
    rw [hφ]
    exact IsFractionRing.lift_algebraMap _ _
  have he' := congrArg f he
  simp only [map_pow,map_sum,map_mul,hf] at he'
  obtain ⟨y,hy⟩ := standard_root c _ he'
  exact ⟨y,f.injective ((hf y).trans hy)⟩

end BCHM.Bounded.Ultra
end

/-! Finite domain base changes. Modulo a monic relation we may descend
both a finite algebra and its base change by one variable. The remaining
case is a finite extension of the rational function field. -/
@[expose] public noncomputable section
open Filter
open scoped Classical Polynomial
universe u
namespace BCHM.Bounded.Ultra
variable {R A B S T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S] [CommRing T]

def DomainPushout (φ : R →+* S) (h : R →+* B) : Prop :=
  ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (b : B →+* D) (s : S →+* D),
    (∀ r, b (h r) = s (φ r)) ∧
    ∀ (E : Type u) [CommRing E] (v : B →+* E) (w : S →+* E), (∀ r, v (h r) = w (φ r)) →
      ∃ t : D →+* E, (∀ x, t (b x) = v x) ∧ ∀ y, t (s y) = w y

lemma DomainPushout.prime {φ : R →+* S} {I : Ideal R}
    (h : DomainPushout φ (Ideal.Quotient.mk I)) : (I.map φ).IsPrime := by
  obtain ⟨D,_,_,b,s,he,hu⟩ := h
  let v := Ideal.quotientMap (I.map φ) φ (Ideal.le_comap_map)
  let w := Ideal.Quotient.mk (I.map φ)
  obtain ⟨t,_,ht⟩ := hu _ v w (fun _ => rfl)
  have hker : I.map φ = RingHom.ker s := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change s (φ x) = 0
      rw [← he,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
    · intro x hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← show t (s x) = _ from ht x,RingHom.mem_ker.mp hx,map_zero]
  rw [hker]
  exact RingHom.ker_isPrime s

lemma finite_under_monic (H : A[X] →+* B) (hh : H.Finite) (p : A[X])
    (hp : IsUnit p.leadingCoeff) (h0 : H p = 0) :
    (H.comp Polynomial.C).Finite := by
  let g := hp.unit⁻¹ • p
  let I : Ideal A[X] := Ideal.span {g}
  have hi : I ≤ RingHom.ker H := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    simp only [g,Units.smul_def,Polynomial.smul_eq_C_mul,map_mul,h0,mul_zero]
  let z := Ideal.Quotient.lift I H (fun _ h => hi h)
  let q := Ideal.Quotient.mk I
  have hz : z.Finite := RingHom.Finite.of_comp_finite (f := q)
    (show (z.comp q).Finite by exact hh)
  have hc : (q.comp Polynomial.C).Finite := by
    change (algebraMap A (A[X] ⧸ I)).Finite
    exact RingHom.finite_algebraMap.mpr
      (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hp).finite_quotient
  exact hz.comp hc

lemma reduce_domain (φ : R →+* S) (a : R) (ρ : R ≃+* A[X])
    (χ : A →+* T) (e : T[X] →+* S)
    (d : Division φ a ((Polynomial.mapRingHom χ).comp ρ.toRingHom) e)
    (h : R →+* B) (h0 : h a = 0)
    (hh : DomainPushout χ ((h.comp ρ.symm.toRingHom).comp Polynomial.C)) :
    DomainPushout φ h := by
  let H := h.comp ρ.symm.toRingHom
  let M := Polynomial.mapRingHom χ
  have hc (p : A[X]) : e (M p) = φ (ρ.symm p) := by
    have h := d.comm (ρ.symm p)
    change e (M (ρ (ρ.symm p))) = _ at h
    rwa [ρ.apply_symm_apply] at h
  obtain ⟨D,_,_,b,s,he,hu⟩ := hh
  let α := Polynomial.eval₂RingHom s (b (H Polynomial.X))
  have hα (p : A[X]) : α (M p) = b (H p) := by
    suffices h' : α.comp M = b.comp H from DFunLike.congr_fun h' _
    ext x
    · change α ((Polynomial.C x).map χ) = _
      unfold α
      rw [Polynomial.map_C,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact (he x).symm
    · change α (Polynomial.X.map χ) = _
      unfold α
      rw [Polynomial.map_X,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      rfl
  have hb (r : R) : α (M (ρ r)) = b (h r) := by
    rw [hα]
    change b (h (ρ.symm (ρ r))) = _
    rw [ρ.symm_apply_apply]
  obtain ⟨u,hu'⟩ := d.extend α (by
    change α (M (ρ a)) = 0
    rw [hb,h0,map_zero])
  refine ⟨D,inferInstance,inferInstance,b,u,fun r => ?_,?_⟩
  · rw [← d.comm,hu']
    exact (hb r).symm
  intro E _ v w hv
  have hC (x : A) : v (H (Polynomial.C x)) = w (e (Polynomial.C (χ x))) := by
    rw [show Polynomial.C (χ x) = M (Polynomial.C x) from (Polynomial.map_C χ).symm,hc]
    exact hv _
  obtain ⟨t,ht,hs⟩ := hu E v (w.comp (e.comp Polynomial.C)) hC
  have het : t.comp α = w.comp e := by
    ext x
    · unfold α
      rw [RingHom.comp_apply,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact hs x
    · unfold α
      rw [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,ht]
      rw [show Polynomial.X = M Polynomial.X from (Polynomial.map_X χ).symm,
        RingHom.comp_apply,RingHom.comp_apply,hc]
      exact hv _
  refine ⟨t,ht,d.ext (f := t.comp u) ?_ ?_⟩
  · rw [RingHom.comp_apply,← d.comm,hu']
    change t (α (M (ρ a))) = 0
    rw [hb,h0,map_zero,map_zero]
  · intro y
    rw [RingHom.comp_apply,hu']
    exact DFunLike.congr_fun het _

variable (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)]

lemma pushout_induction
    (generic : ∀ (n : ℕ) (B : Type u) [CommRing B] [IsDomain B]
      (h : Aff (Star U k) n →+* B), h.Finite → Function.Injective h →
      DomainPushout (embed U k (Fin n)) h)
    (n : ℕ) [IsDomain B] (h : Aff (Star U k) n →+* B) (hh : h.Finite) :
    DomainPushout (embed U k (Fin n)) h := by
  induction n with
  | zero =>
    letI : Field (Aff (Star U k) 0) :=
      (MulEquiv.isField (Field.toIsField (Star U k)) (MvPolynomial.isEmptyRingEquiv (Star U k) (Fin 0)).toMulEquiv).toField
    exact generic 0 B h hh h.injective
  | succ n ih =>
    by_cases hi : Function.Injective h
    · exact generic _ _ h hh hi
    obtain ⟨a,ha,he⟩ : ∃ a, a ≠ 0 ∧ h a = 0 := by
      by_contra! h'
      exact hi ((injective_iff_map_eq_zero h).mpr fun x hx =>
        by_contra fun hn => h' x hn hx)
    let ρ := change (Star U k) n a.totalDegree
    let H := h.comp ρ.symm.toRingHom
    have hh' : H.Finite := hh.comp ρ.symm.finite
    have hf := finite_under_monic H hh' (ρ a) (change_leading ha) (by simp [H,he])
    exact reduce_domain _ a ρ (embed U k (Fin n)) _ (division_coordinate U ha) _ he (ih _ hf)

theorem transfer_of_generic
    (generic : ∀ (n : ℕ) (B : Type u) [CommRing B] [IsDomain B]
      (h : Aff (Star U k) n →+* B), h.Finite → Function.Injective h →
      DomainPushout (embed U k (Fin n)) h) (n : ℕ) :
    Transfer U k n := by
  let R := Aff (Star U k) n
  let S := Star U (Poly k (Fin n))
  let φ : R →+* S := embed U k (Fin n)
  have hp (I : Ideal R) (hi : I.IsPrime) : (I.map φ).IsPrime :=
    (pushout_induction U k generic n (Ideal.Quotient.mk I)
      (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)).prime
  refine ⟨?_,hp⟩
  letI := φ.toAlgebra
  have : Module.Flat R S := flat U k n
  have : Module.FaithfullyFlat R S := by
    refine ⟨fun m hm => ?_⟩
    rw [Ideal.smul_top_eq_map]
    exact (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr (hp m hm.isPrime).ne_top
  exact fun I => I.comap_map_eq_self_of_faithfullyFlat (B := S)

end BCHM.Bounded.Ultra
end

/-! In arbitrary characteristic p, a bounded relation on p-th powers
gives a bounded relation on the original polynomials. No bound on the
p-rank of the coefficient field is required. -/

@[expose] public noncomputable section
open Filter MvPolynomial
open scoped Classical
universe u
namespace BCHM.Bounded.Ultra

variable {k : Type u} [Field k] {σ : Type} [Fintype σ]
  {p m : ℕ}

private lemma dual {F : Type u} [Field F] (g : k →+* F) {x : F} (hx : x ≠ 0) :
    ∃ f : F →+ k, f x ≠ 0 ∧ ∀ a b, f (a * g b) = f a * b := by
  letI := g.toAlgebra
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hx
  refine ⟨f.toAddMonoidHom,hf,fun a b => ?_⟩
  change f (a * g b) = f a * b
  rw [mul_comm,← show b • a = g b * a from Algebra.smul_def _ _,map_smul,smul_eq_mul,mul_comm]

private lemma smul_order (hp : 0 < p) {a b : σ →₀ ℕ} : p • a ≤ p • b ↔ a ≤ b := by
  constructor
  · intro h i
    simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,Nat.mul_le_mul_left_iff hp] using h i
  intro h i
  simpa only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_left p (h i)

private def extract (hp : 0 < p) (f : k →+ k) : MvPolynomial σ k →+ MvPolynomial σ k where
  toFun a := ⟨(Finsupp.comapDomain (fun d => p • d) a.coeff
    (Function.Injective.injOn (fun _ _ h =>
      le_antisymm ((smul_order hp).mp h.le) ((smul_order hp).mp h.ge)))).mapRange f f.map_zero⟩
  map_add' a b := by
    ext i
    change f ((a+b).coeff (p • i)) = f (a.coeff (p • i)) + f (b.coeff (p • i))
    simp
  map_zero' := by
    ext i
    exact f.map_zero

private lemma coeff_extract (hp : 0 < p) (f : k →+ k) (a : MvPolynomial σ k) (d) :
    (extract hp f a).coeff d = f (a.coeff (p • d)) := rfl

private lemma extract_mul [Fact p.Prime] [CharP k p] (hp : 0 < p)
    (f : k →+ k) (hf : ∀ a b, f (a * b^p) = f a * b) (a x : MvPolynomial σ k) :
    extract hp f (a * x^p) = extract hp f a * x := by
  induction x using MvPolynomial.induction_on' with
  | add x y hx hy => rw [add_pow_char,mul_add,map_add,hx,hy,mul_add]
  | monomial b r =>
    ext d
    rw [monomial_pow,coeff_extract,coeff_mul_monomial',coeff_mul_monomial']
    simp only [smul_order hp]
    split
    · have he : p • d - p • b = p • (d-b) := by
        ext i
        simp only [Finsupp.tsub_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,Nat.mul_sub]
      rw [he,hf,coeff_extract]
    exact f.map_zero

private lemma extract_bound (hp : 0 < p) (f : k →+ k) (a : MvPolynomial σ k) :
    (extract hp f a).totalDegree ≤ a.totalDegree := by
  refine Finset.sup_le fun d hd => ?_
  have hs : p • d ∈ a.support := by
    rw [mem_support_iff] at hd ⊢
    rw [coeff_extract] at hd
    exact fun h => hd (by rw [h,map_zero])
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_le_sum fun i _ => by
    rw [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id]
    exact Nat.le_mul_of_pos_left _ hp

lemma extract_relation [Fact p.Prime] [CharP k p] {D : ℕ}
    (a x : Fin m → MvPolynomial σ k) (ha : ∀ j, (a j).totalDegree ≤ D)
    (j : Fin m) (hj : a j ≠ 0) (he : ∑ l, a l * x l ^ p = 0) :
    ∃ b : Fin m → MvPolynomial σ k, (∀ l, (b l).totalDegree ≤ p*D) ∧ b j ≠ 0 ∧
      ∑ l, b l * x l = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨d,hd⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hj)
  obtain ⟨f,hf,hf'⟩ := dual (frobenius k p) (mem_support_iff.mp hd)
  let w := MvPolynomial.monomial d (1 : k) ^ (p-1)
  refine ⟨fun i => extract hp f (a i * w),fun l => ?_,?_,?_⟩
  · calc
      _ ≤ (a l * w).totalDegree := extract_bound _ _ _
      _ ≤ _ := (totalDegree_mul _ _).trans <| (Nat.add_le_add (ha l)
        ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left (p-1)
          ((totalDegree_monomial_le _ _).trans ((le_totalDegree hd).trans (ha _)))))).trans
            (by rw [Nat.add_comm,← Nat.succ_mul,show (p-1).succ = p from by omega])
  · intro h
    have he' : (extract hp f (a j * w)).coeff d = 0 := by simp [h]
    unfold w at he'
    rw [coeff_extract,monomial_pow,one_pow,show p • d = d + (p-1) • d from by
      rw [add_comm,← succ_nsmul,Nat.sub_add_cancel hp],coeff_mul_monomial,mul_one] at he'
    exact hf he'
  · have h := congrArg (extract hp f) (congrArg (fun t => t * w) he)
    simp only [Finset.sum_mul,mul_right_comm (a _) (_ ^ p) w,map_sum,
      extract_mul hp f hf',zero_mul,map_zero] at h
    exact h

end BCHM.Bounded.Ultra
end

/-! The generic extension is geometrically reduced. Clearing common
denominators gives a relation over the ultraproduct polynomial ring,
to which we apply the characteristic-p descent in each fibre. -/

@[expose] public noncomputable section
open Filter
open scoped Classical
universe u
namespace BCHM.Bounded.Ultra

variable {U : Ultrafilter ℕ} {k : ℕ → Type u} [∀ i, Field (k i)] {σ : Type} [Fintype σ]
  {m p : ℕ}

private lemma eventually_choose {α : ℕ → Type u} [∀ i, Nonempty (α i)] {P : ∀ i, α i → Prop}
    (h : ∀ᶠ i in U, ∃ t, P i t) : ∃ t : ∀ i, α i, ∀ᶠ i in U, P i (t i) := by
  have hh (i) : ∃ t, (∃ t, P i t) → P i t := by
    by_cases hi : ∃ t, P i t
    · exact ⟨hi.choose,fun _ => hi.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun he => (hi he).elim⟩
  choose t ht using hh
  exact ⟨t,h.mono ht⟩

theorem star_relation [Fact p.Prime] [CharP (MvPolynomial σ (Star U k)) p]
    (c : Fin m → MvPolynomial σ (Star U k)) (x : Fin m → Star U (Poly k σ))
    (j : Fin m) (hj : c j ≠ 0) (he : ∑ l, embed U k σ (c l) * x l ^ p = 0) :
    ∃ b : Fin m → MvPolynomial σ (Star U k), b j ≠ 0 ∧ ∑ l, embed U k σ (b l) * x l = 0 := by
  have hp : ∀ᶠ i in U, CharP (k i) p := by
    have h : (p : Star U k) = 0 := MvPolynomial.C_injective σ (Star U k) (by
      rw [map_natCast,CharP.cast_eq_zero _ p,map_zero])
    rw [← map_natCast (mk U k),mk_zero_iff] at h
    exact h.mono fun i hi => (CharP.charP_iff_prime_eq_zero Fact.out).mpr hi
  choose D a ha hb using fun j => bounded U k σ (c j)
  choose t ht using fun j => onto U _ (x j)
  have hj' : ∀ᶠ i in U, a j i ≠ 0 := (mk_ne_zero_iff U).mp (by
    rw [← hb]
    exact (map_ne_zero_iff _ (embed_injective U k σ)).mpr hj)
  have hrel : ∀ᶠ i in U, ∑ l, a l i * t l i ^ p = 0 := by
    simp only [hb,← ht,← map_pow,← map_mul,← map_sum,mk_zero_iff,
      Finset.sum_apply,Pi.mul_apply,Pi.pow_apply] at he
    exact he
  let N := Finset.univ.sup D
  have h' : ∀ᶠ i in U, ∃ b : Fin m → Poly k σ i, (∀ l, (b l).totalDegree ≤ p*N) ∧ b j ≠ 0 ∧
      ∑ l, b l * t l i = 0 := by
    filter_upwards [hp,hj',hrel] with i hp' hj' he'
    exact extract_relation (p := p) (fun l => a l i) (fun l => t l i)
      (fun l => (ha l i).trans (Finset.le_sup (f := D) (Finset.mem_univ l))) j hj' he'
  obtain ⟨b,hb'⟩ := eventually_choose h'
  choose g hg using fun l => bounded_lift U k σ (fun i => b i l) (p*N)
    (hb'.mono fun i hi => hi.1 l)
  refine ⟨g,fun h => ?_,?_⟩
  · exact (mk_ne_zero_iff U).mpr (hb'.mono fun i hi => hi.2.1) ((hg j).symm.trans
      (by rw [h,map_zero]))
  · simp only [hg,← ht,← map_mul,← map_sum,mk_zero_iff,Finset.sum_apply,Pi.mul_apply]
    exact hb'.mono fun i hi => hi.2.2

variable {R S K L : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Field K] [Field L] [Algebra R K] [Algebra S L] [IsFractionRing R K] [IsFractionRing S L]
  [Algebra K L]

private lemma clear_denoms (R : Type u) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    (x : Fin m → K) :
    ∃ d : K, d ≠ 0 ∧ ∃ a : Fin m → R, ∀ i, algebraMap R K (a i) = d * x i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  refine ⟨algebraMap R K d.val,(map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
    (nonZeroDivisors.ne_zero d.prop),?_⟩
  exact ⟨fun i => (hd i).choose,fun i => (hd i).choose_spec.trans (Algebra.smul_def _ _)⟩

private theorem independent_after_pow (φ : R →+* S)
    (hφ : ∀ x, algebraMap K L (algebraMap R K x) = algebraMap S L (φ x))
    (h : ∀ (m : ℕ) (a : Fin m → R) (b : Fin m → S) (j : Fin m), a j ≠ 0 →
      (∑ i, φ (a i) * b i ^ p = 0) → ∃ u : Fin m → R, u j ≠ 0 ∧ ∑ i, φ (u i) * b i = 0)
    (x : Fin m → L) (hx : LinearIndependent K x) :
    LinearIndependent K (fun i => x i ^ p) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j => ?_
  by_contra hj
  simp only [Algebra.smul_def] at hc
  obtain ⟨e,he,a,ha⟩ := clear_denoms R c
  obtain ⟨d,hd,b,hb⟩ := clear_denoms S x
  have hr : ∑ i, φ (a i) * b i ^ p = 0 := by
    apply IsFractionRing.injective S L
    rw [map_sum,map_zero]
    simp only [map_mul,map_pow,← hφ,ha,hb,map_mul,mul_pow]
    simp only [mul_mul_mul_comm (algebraMap K L e) _ (d^p) _,← Finset.mul_sum,hc,mul_zero]
  obtain ⟨u,hu,hu'⟩ := h _ a b j (fun h => mul_ne_zero he hj ((ha j).symm.trans (by rw [h,map_zero]))) hr
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hu
  apply hne
  apply Fintype.linearIndependent_iff.mp hx (fun i => algebraMap R K (u i))
  have hsum := congrArg (algebraMap S L) hu'
  simp only [map_sum,map_mul,← hφ,hb,map_zero,mul_left_comm _ d (x _),← Finset.mul_sum] at hsum
  simp only [Algebra.smul_def]
  exact (mul_eq_zero.mp hsum).resolve_left hd

theorem geometric_reduced {K L : Type u} [Field K] [Field L]
    [Algebra (Star U (Poly k σ)) L] [IsFractionRing (Star U (Poly k σ)) L]
    [Algebra (MvPolynomial σ (Star U k)) K] [IsFractionRing (MvPolynomial σ (Star U k)) K]
    [Algebra K L]
    (hφ : ∀ x, algebraMap K L (algebraMap _ K x) = algebraMap _ L (embed U k σ x)) :
    Algebra.IsGeometricallyReduced K L := by
  let p := ringExpChar K
  have hp : ExpChar K p := inferInstanceAs (ExpChar K (ringExpChar K))
  apply ((Algebra.isTranscendentalSeparable_tfae K L p).out 2 4).mp
  intro s hs
  rcases expChar_is_prime_or_one K p with hp'|he
  · have hcp : CharP K p := (expChar_prime_iff K hp').mp hp
    letI : Fact p.Prime := ⟨hp'⟩
    let R := MvPolynomial σ (Star U k)
    have : CharP R p := (CharP.charP_iff_prime_eq_zero hp').mpr (IsFractionRing.injective R K
      (by rw [map_natCast,CharP.cast_eq_zero K p,map_zero]))
    refine linearIndependent_iff_linearIndepOn_finset.mpr fun t => ?_
    let e := (Fintype.equivFin t).symm
    let x := fun i => (e i).val.val
    have hx : LinearIndependent K x := (hs.comp (fun i => (e i).val)
      (Subtype.val_injective.comp e.injective))
    have hq := independent_after_pow (p := p) _ hφ (fun _ => star_relation) x hx
    exact (linearIndependent_equiv e).mp hq
  · rw [show (fun x : L => x ^ p) = id by funext x; simp [he]]
    exact hs

end BCHM.Bounded.Ultra
end

/-! A flat map whose generic fibre is a regular field extension preserves
domains under finite injective base enlargement. This supplies the generic
case left over from monic division. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Ultra

section Domain
variable {R S B K L E : Type u} [CommRing R] [CommRing S] [CommRing B]
  [IsDomain R] [IsDomain S] [IsDomain B]
  [Field K] [Field L] [Field E]

lemma pushout_equiv (φ : R →+* S) (h : Function.Bijective φ) (v : R →+* B) :
    DomainPushout φ v := by
  let e := RingEquiv.ofBijective φ h
  refine ⟨B,inferInstance,inferInstance,RingHom.id B,v.comp e.symm.toRingHom,fun r => ?_,?_⟩
  · exact (congrArg v (e.symm_apply_apply r)).symm
  intro E _ a b he
  exact ⟨a,fun _ => rfl,fun y => (he _).trans (congrArg b (e.apply_symm_apply y))⟩

lemma tensor_pushout [Algebra R S] [Algebra R B] [IsDomain (B ⊗[R] S)] :
    DomainPushout (algebraMap R S) (algebraMap R B) := by
  refine ⟨B ⊗[R] S,inferInstance,inferInstance,algebraMap B _,Algebra.TensorProduct.includeRight.toRingHom,
    fun r => Algebra.TensorProduct.tmul_one_eq_one_tmul r,?_⟩
  intro E _ a b he
  letI : Algebra R E := (a.comp (algebraMap R B)).toAlgebra
  let u : B →ₐ[R] E := { a with commutes' := fun _ => rfl }
  let v : S →ₐ[R] E := { b with commutes' := fun x => (he x).symm }
  exact ⟨(Algebra.TensorProduct.lift u v (fun _ _ => mul_comm _ _)).toRingHom,
    fun x => ((congrArg (a x * ·) (map_one b)).trans (mul_one _)),
    fun y => ((congrArg (· * b y) (map_one a)).trans (one_mul _))⟩

lemma field_tensor [Infinite K] [Algebra K E] [Algebra K L] [Algebra.IsAlgebraic K E]
    [Algebra.IsGeometricallyReduced K L]
    (hc : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L)) :
    IsDomain (E ⊗[K] L) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, ?_⟩
  · intro x y h
    rcases GraphChange.algebraic hc x with hx | hx
    · exact Or.inr (hx.mul_right_eq_zero.mp h)
    exact Or.inl (isNilpotent_iff_eq_zero.mp hx)
  exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K E L
    (algebraMap K E).injective (algebraMap K L).injective

set_option maxHeartbeats 500000 in
lemma tensor_injection (K E L : Type u) [Field K] [Field E] [Field L]
    [Algebra R B] [Algebra R S] [Module.Flat R S] [Algebra R K] [IsFractionRing R K]
    [Algebra B E] [IsFractionRing B E] [Algebra R E] [IsScalarTower R B E]
    [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
    [Algebra K E] [IsScalarTower R K E] [Algebra K L] [IsScalarTower R K L]
    (h : IsDomain (E ⊗[K] L)) : IsDomain (B ⊗[R] S) := by
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have : Module.Flat R E := Module.Flat.trans R K E
  let e := IsLocalization.algebraTensorEquiv (nonZeroDivisors R) K E L
  have : IsDomain (E ⊗[R] L) := e.symm.injective.isDomain _
  let f := Algebra.TensorProduct.map (AlgHom.id R E) (IsScalarTower.toAlgHom R S L)
  have hf : Function.Injective f := Module.Flat.lTensor_preserves_injective_linearMap _
    (IsFractionRing.injective S L)
  have : IsDomain (E ⊗[R] S) := hf.isDomain f
  let g := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R B E) (AlgHom.id R S)
  have hg : Function.Injective g := Module.Flat.rTensor_preserves_injective_linearMap _
    (IsFractionRing.injective B E)
  exact hg.isDomain g

lemma fraction_algebra (R : Type u) [CommRing R] [IsDomain R] (K E : Type u) [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra R E] (h : Function.Injective (algebraMap R E)) :
    ∃ _ : Algebra K E, IsScalarTower R K E := by
  let f : K →+* E := IsFractionRing.lift h
  letI := f.toAlgebra
  exact ⟨_,IsScalarTower.of_algebraMap_eq (fun x => (IsFractionRing.lift_algebraMap h x).symm)⟩

lemma generic_pushout [Algebra R S] [Module.Flat R S] [Infinite R]
    (hφ : Function.Injective (algebraMap R S))
    (regular : ∀ (K L : Type u) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
      [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L]
      [Algebra K L] [IsScalarTower R K L],
      Algebra.IsGeometricallyReduced K L ∧
      ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L))
    (h : R →+* B) (hh : h.Finite) (hi : Function.Injective h) :
    DomainPushout (algebraMap R S) h := by
  letI := h.toAlgebra
  have : Module.Finite R B := hh
  let K := FractionRing R
  let E := FractionRing B
  let L := FractionRing S
  have : Infinite K := Infinite.of_injective _ (IsFractionRing.injective R K)
  obtain ⟨_,hE⟩ := fraction_algebra R K E (by
    rw [IsScalarTower.algebraMap_eq R B E]
    exact (IsFractionRing.injective B E).comp hi)
  obtain ⟨_,hL⟩ := fraction_algebra R K L (by
    rw [IsScalarTower.algebraMap_eq R S L]
    exact (IsFractionRing.injective S L).comp hφ)
  have : Algebra.IsAlgebraic K E := isAlgebraic_of_isFractionRing R B K E
  obtain ⟨hgeom,hc⟩ := regular K L
  have : IsDomain (B ⊗[R] S) := tensor_injection K E L (field_tensor hc)
  exact tensor_pushout

end Domain

theorem transfer (U : Ultrafilter ℕ) (k : ℕ → Type u) [∀ i, Field (k i)] (n : ℕ) :
    Transfer U k n := by
  refine transfer_of_generic U k ?_ n
  intro n B _ _ h hh hi
  cases n with
  | zero =>
    refine pushout_equiv _ ⟨embed_injective _ _ _,?_⟩ h
    intro x
    obtain ⟨x,rfl⟩ := onto U _ x
    apply bounded_lift U k _ x 0
    exact Filter.Eventually.of_forall fun i => by
      rw [MvPolynomial.eq_C_of_isEmpty (x i),MvPolynomial.totalDegree_C]
  | succ n =>
    let R := Aff (Star U k) (n+1)
    let S := Star U (Poly k (Fin (n+1)))
    let φ : R →+* S := embed U k (Fin (n+1))
    letI := φ.toAlgebra
    have : Module.Flat R S := flat U k _
    refine generic_pushout (R := R) (S := S) (embed_injective U k _) ?_ h hh hi
    intro K L _ _ _ _ _ _ _ _ _ _
    have hf (x : R) : algebraMap R L x = algebraMap S L (embed U k (Fin (n+1)) x) :=
      IsScalarTower.algebraMap_apply R S L x
    exact ⟨geometric_reduced (fun x => (IsScalarTower.algebraMap_apply R K L x).symm.trans (hf x)),
      relative_closed hf⟩

end BCHM.Bounded.Ultra
end
