module

public import BCHM.Session1.ChartClearing
public import BCHM.Session2.FoundationsParameters
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

universe u

/-!
# Laurent monomials in projective coordinates

The lattice of balanced integral exponents works in all affine charts at
once. A Laurent monomial of degree zero is a product of powers of the d
independent ratios on any chart. Distinct exponent vectors remain linearly
independent after simultaneously clearing the negative powers.
-/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical

namespace BCHM.Foundations.Projection

variable {k F : Type u} [Field k] [Field F] [Algebra k F]
    {n d : ℕ}

def balanced (n : ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := {e | ∑ i, e i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (Finset.sum_add_distrib).trans (by rw [show ∑ i, a i = 0 from ha,
      show ∑ i, b i = 0 from hb,zero_add])
  neg_mem' := by
    intro a ha
    change ∑ i, -a i = 0
    rw [Finset.sum_neg_distrib,show ∑ i, a i = 0 from ha,neg_zero]

theorem balanced_sum (e : balanced n) : ∑ i, e.val i = 0 := e.property

def Laurent (a : Fin n → F) (e : balanced n) : F := ∏ i, a i ^ e.val i

theorem Laurent_ne {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (e : balanced n) :
    Laurent a e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ha i)

@[simp] theorem Laurent_zero (a : Fin n → F) : Laurent a 0 = 1 := by
  simp [Laurent]

theorem Laurent_add {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (e f : balanced n) :
    Laurent a (e+f) = Laurent a e * Laurent a f := by
  unfold Laurent
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (ha i) (e.val i) (f.val i)

theorem Laurent_sub {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (e f : balanced n) :
    Laurent a (e-f) = Laurent a e / Laurent a f := by
  rw [eq_div_iff (Laurent_ne ha _),← Laurent_add ha,sub_add_cancel]

def delta (i j : Fin n) : balanced n :=
  ⟨Pi.single i 1 - Pi.single j 1,by
    change ∑ l, ((Pi.single i 1 : Fin n → ℤ) l - (Pi.single j 1 : Fin n → ℤ) l) = 0
    simp [Pi.single_apply,Finset.sum_sub_distrib]⟩

theorem Laurent_delta {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (i j : Fin n) :
    Laurent a (delta i j) = a i / a j := by
  have h (i : Fin n) : ∏ l, a l ^ ((Pi.single i 1 : Fin n → ℤ) l) = a i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  calc
    _ = ∏ l, a l ^ ((Pi.single i 1 : Fin n → ℤ) l) / a l ^ ((Pi.single j 1 : Fin n → ℤ) l) :=
          Finset.prod_congr rfl fun l _ => zpow_sub₀ (ha l) _ _
    _ = _ := by rw [Finset.prod_div_distrib,h,h]

private theorem zpow_sum {x : F} (hx : x ≠ 0) (s : Finset (Fin n)) (v : Fin n → ℤ) :
    x ^ (∑ i ∈ s, v i) = ∏ i ∈ s, x ^ v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h,zpow_add₀ hx,ih]

theorem Laurent_chart {a : Fin (d+1) → F} (ha : ∀ i, a i ≠ 0) (i : Fin (d+1))
    (e : balanced (d+1)) :
    Laurent a e = ∏ j, coordinate a i j ^ e.val (i.succAbove j) := by
  have h := balanced_sum e
  rw [Fin.sum_univ_succAbove _ i] at h
  unfold Laurent
  rw [Fin.prod_univ_succAbove _ i,eq_neg_of_add_eq_zero_left h,zpow_neg,zpow_sum (ha i)]
  simp only [coordinate,div_zpow,Finset.prod_div_distrib]
  rw [div_eq_mul_inv,mul_comm]

private theorem balanced_ext {i : Fin (d+1)} {e f : balanced (d+1)}
    (h : ∀ j, e.val (i.succAbove j) = f.val (i.succAbove j)) : e = f := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    have h₁ := balanced_sum e
    have h₂ := balanced_sum f
    rw [Fin.sum_univ_succAbove _ i] at h₁ h₂
    simp_rw [h] at h₁
    exact add_right_cancel (h₁.trans h₂.symm)
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  exact h l

/-- Distinct degree-zero Laurent monomials are independent. -/
theorem Laurent_independent {a : Fin (d+1) → F} (ha : ∀ i, a i ≠ 0)
    (i : Fin (d+1)) (hi : AlgebraicIndependent k (coordinate a i)) :
    LinearIndependent k (Laurent a) := by
  rw [linearIndependent_iff']
  intro s b hb e he
  let v (f : balanced (d+1)) (j : Fin d) := f.val (i.succAbove j)
  let r (j) := s.sup fun f => (-v f j).toNat
  let p (f : balanced (d+1)) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => (v f j + r j).toNat)
  have hp (f) (hf : f ∈ s) (j) : (p f j : ℤ) = v f j + r j := by
    have hr : (-v f j).toNat ≤ r j := Finset.le_sup (f := fun g => (-v g j).toNat) hf
    change ((v f j + r j).toNat : ℤ) = _
    omega
  have hinj : Set.InjOn p s := by
    intro f hf g hg he
    apply balanced_ext (i := i)
    intro j
    have h := (hp f hf j).symm.trans
      ((congrArg (fun z : Fin d →₀ ℕ => (z j : ℤ)) he).trans (hp g hg j))
    exact add_right_cancel h
  let x := coordinate a i
  have hx (j) : x j ≠ 0 := div_ne_zero (ha _) (ha i)
  let c := ∏ j, x j ^ r j
  have ho : ∑ f ∈ s, monomial (p f) (b f) = 0 := by
    apply hi
    rw [map_sum,map_zero]
    refine Eq.trans ?_ (show (∑ f ∈ s, b f • Laurent a f)*c = 0 by rw [hb,zero_mul])
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Algebra.smul_def,mul_assoc]
    congr 1
    unfold c
    rw [Laurent_chart ha i,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change x j ^ p f j = x j ^ v f j * x j ^ r j
    rw [← zpow_natCast (x j) (p f j),hp f hf j,zpow_add₀ (hx j),zpow_natCast]
  have h0 := congrArg (fun t : MvPolynomial (Fin d) k => t.coeff (p e)) ho
  simp only [coeff_sum,coeff_monomial] at h0
  rw [Finset.sum_eq_single e] at h0
  · simpa using h0
  · exact fun f hf hfe => ite_eq_right (fun h => hfe (hinj hf he h))
  · exact fun h => (h he).elim

/-- Extend the Laurent constant coefficient functional to the full function field.
No value away from the span of the Laurent monomials is used later. -/
theorem constant_coefficient {a : Fin n → F} (hi : LinearIndependent k (Laurent a)) :
    ∃ L : F →ₗ[k] k, ∀ e, L (Laurent a e) = if e = 0 then 1 else 0 := by
  let t := Finsupp.linearCombination k (Laurent a)
  obtain ⟨q,hq⟩ := t.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp hi))
  refine ⟨(Finsupp.lapply 0).comp q,fun e => ?_⟩
  have h : q (t (Finsupp.single e 1)) = Finsupp.single e 1 :=
    DFunLike.congr_fun hq _
  simp only [t,Finsupp.linearCombination_single,one_smul] at h
  change (q (Laurent a e)) 0 = _
  rw [h,Finsupp.single_apply]

end BCHM.Foundations.Projection
end

/-!
# Laurent support on a projective cover

A linear functional killing the faces of the top chamber defines a
finite Laurent polynomial by its values on all degree-zero translates.
Regularity on a larger open forces extra vanishing of the coefficients.
-/

@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace
open scoped Classical

namespace BCHM.Foundations.Projection

attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {M D : Divisor X} {n s : ℕ}

theorem balanced_finite (m : Fin n → ℕ) :
    {e : balanced n | ∀ i, -(m i : ℤ) ≤ e.val i}.Finite := by
  let t (i) := Set.Icc (-(m i : ℤ)) (∑ j, (m j : ℤ))
  have h : {e : Fin n → ℤ | ∀ i, e i ∈ t i}.Finite :=
    Set.Finite.pi' (fun _ => Set.finite_Icc _ _)
  refine (h.preimage (Subtype.val_injective (p := fun e => e ∈ balanced n)).injOn).subset ?_
  intro e he i
  refine ⟨he i,?_⟩
  have h' := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => e.val j + (m j : ℤ)) (fun j _ => by linarith [he j]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib,balanced_sum,zero_add] at h'
  exact le_trans (le_add_of_nonneg_right (Int.natCast_nonneg (m i))) h'

def divisorOrder (M : Divisor X) (f : X.F) (P : Prime X) : ℝ := (ord P f : ℝ) + M P

theorem Laurent_order (M : Divisor X) {a : Fin n → X.F} (ha : ∀ i, a i ≠ 0)
    (e : balanced n) (P : Prime X) :
    (ord P (Laurent a e) : ℝ) = ∑ i, (e.val i : ℝ) * divisorOrder M (a i) P := by
  unfold Laurent ord divisorOrder
  rw [Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (ha i))]
  simp only [Scheme.ord_zpow,Int.cast_sum,Int.cast_mul,mul_add,Finset.sum_add_distrib,ord]
  rw [← Finset.sum_mul,← Int.cast_sum,balanced_sum,Int.cast_zero,zero_mul,add_zero]

variable {V : Rational.Atlas X n} {a : Fin n → X.F}
  (h : ∀ i, BB.Chart M (a i) (V.U i))

include h in
theorem chart_order (i : Fin n) (P : Prime X) : 0 ≤ divisorOrder M (a i) P := by
  simpa [divisorOrder] using (unroundedSectionTest _ _ _ _ (h i).1).mp (h i).2.1 P trivial

include h in
theorem chart_order_zero (i : Fin n) (P : Prime X) (hP : P.val ∈ V.U i) :
    divisorOrder M (a i) P = 0 := by
  obtain ⟨_,_,hx,he⟩ := ((h i).2.2.2 _).mp hP
  simpa [divisorOrder] using he P hx

include h in
theorem chart_order_pos (i : Fin n) (P : Prime X) (hP : P.val ∉ V.U i) :
    0 < divisorOrder M (a i) P := by
  simpa [divisorOrder] using Session1.generator_boundary (h i).1 (h i).2.1 P trivial
    (mt ((h i).2.2.2 _).mpr hP)

theorem mem_chamber (V : Rational.Atlas X n) (x : X.S) :
    x ∈ (⨅ i, V.U i : X.S.Opens) ↔ ∀ i, x ∈ V.U i := by
  rw [← SetLike.mem_coe,Opens.coe_iInf,Set.mem_iInter]
  rfl

theorem mem_face (V : Rational.Atlas X (n+1)) (i : Fin (n+1)) (x : X.S) :
    x ∈ (⨅ j, V.U (i.succAbove j) : X.S.Opens) ↔ ∀ j, j ≠ i → x ∈ V.U j := by
  rw [← SetLike.mem_coe,Opens.coe_iInf,Set.mem_iInter]
  constructor
  · intro h j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact h l
  · exact fun h j => h _ (Fin.succAbove_ne i j)

variable {W : Rational.Atlas X (s+2)} {t : Fin (s+2) → X.F}
  (ht : ∀ i, BB.Chart M (t i) (W.U i)) {l : X.F →ₗ[k] k}

include ht in
private theorem face_order (i : Fin (s+2)) (e : balanced (s+2)) (P : Prime X)
    (hP : P.val ∈ (⨅ j, W.U (i.succAbove j) : X.S.Opens)) :
    (ord P (Laurent t e) : ℝ) = (e.val i : ℝ) * divisorOrder M (t i) P := by
  rw [Laurent_order M (fun j => (ht j).1),Finset.sum_eq_single i]
  · intro j _ hji
    rw [chart_order_zero ht _ _ ((mem_face W i P.val).mp hP j hji),mul_zero]
  · simp

include ht in
theorem coefficient_pos (hl : Rational.Ordered.Vanish D W l) (j : Fin (s+2))
    {f : X.F} (hf : IsSection D (W.U j) 1 f) (e : balanced (s+2))
    (he : l (f / Laurent t e) ≠ 0) (i : Fin (s+2)) (hi : i ≠ j) :
    0 < e.val i := by
  by_contra! hle
  have hf' : f ≠ 0 := by intro h; simp [h] at he
  have ht' := Laurent_ne (fun j => (ht j).1) e
  apply he
  apply hl i
  apply (unroundedSectionTest _ _ _ _ (div_ne_zero hf' ht')).mpr
  intro P hP
  have hfP := (unroundedSectionTest _ _ _ _ hf').mp hf P ((mem_face W i P.val).mp hP j hi.symm)
  rw [ord,Scheme.ord_div _ hf' ht',Int.cast_sub]
  have hx : (ord P (Laurent t e) : ℝ) ≤ 0 := by
    rw [face_order ht i e P hP]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hle) (chart_order ht i P)
  unfold ord at hx hfP
  linarith

include ht in
private theorem face_bound (hl : Rational.Ordered.Vanish D W l)
    {f : X.F} (hf : IsSection D (⨅ i, W.U i) 1 f) (i : Fin (s+2)) :
    ∃ m : ℕ, ∀ e : balanced (s+2), l (f / Laurent t e) ≠ 0 → -(m : ℤ) ≤ e.val i := by
  by_cases h0 : f = 0
  · exact ⟨0,fun _ he => (he (by simp [h0])).elim⟩
  have hn := (ht i).1
  obtain ⟨m,hm⟩ := Session1.clear_poles (V := ⨅ j, W.U j)
    (W := ⨅ j, W.U (i.succAbove j)) D M f (t i) h0 hn
    (fun P hP => by simpa using (unroundedSectionTest _ _ _ _ h0).mp hf P hP)
    (fun P hP => chart_order_zero ht i P ((mem_chamber W P.val).mp hP i))
    (fun P hP hn => chart_order_pos ht i P (fun h => hn ((mem_chamber W P.val).mpr
      (fun j => by
        by_cases hj : j = i
        · exact hj.symm ▸ h
        exact (mem_face W i P.val).mp hP j hj))))
  refine ⟨m,fun e he => ?_⟩
  by_contra! hlt
  have ht' := Laurent_ne (fun j => (ht j).1) e
  apply he
  apply hl i
  apply (unroundedSectionTest _ _ _ _ (div_ne_zero h0 ht')).mpr
  intro P hP
  have hfP := hm P hP
  rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,ord,
    Scheme.ord_mul h0 (pow_ne_zero _ hn),Scheme.ord_pow,Int.cast_add,Int.cast_mul,
    Int.cast_natCast] at hfP
  rw [ord,Scheme.ord_div _ h0 ht',Int.cast_sub,Nat.cast_one,one_mul]
  have hx : (ord P (Laurent t e) : ℝ) ≤ -(m : ℝ) * divisorOrder M (t i) P := by
    rw [face_order ht i e P hP]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) (chart_order ht i P)
  unfold divisorOrder ord at hx
  linarith

include ht in
theorem coefficient_finite (hl : Rational.Ordered.Vanish D W l)
    {f : X.F} (hf : IsSection D (⨅ i, W.U i) 1 f) :
    (Function.support (fun e => l (f / Laurent t e))).Finite := by
  choose m hm using face_bound ht hl hf
  exact (balanced_finite m).subset fun e he i => hm i e he

end BCHM.Foundations.Projection
end

/-!
# A codimension-one test for fractional functionals

A reduced denominator in a polynomial ring gives a height-one prime. In a
finite domain extension, incomparability lets us detect a failure of the
dual lattice condition above that prime. No separability is used.
-/

@[expose] public noncomputable section
namespace BCHM.Foundations.Projection
open IsFractionRing

variable {B A E : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
  [IsNoetherianRing B] [CommRing A] [IsDomain A] [Algebra B A] [Algebra.IsIntegral B A]
  [Field E] [Algebra B E] [IsFractionRing B E]

omit [IsNoetherianRing B] in
private theorem reduced_denominator {x : E} {b : B}
    (h : IsLocalization.IsInteger B (algebraMap B E b * x)) :
    (den B x : B) ∣ b := by
  obtain ⟨y,hy⟩ := h
  refine (num_den_reduced B x).symm.dvd_of_dvd_mul_right ?_
  refine ⟨y,IsFractionRing.injective B E ?_⟩
  rw [map_mul,map_mul,hy,mul_comm (algebraMap B E (den B x)),mul_assoc,
    (num_mul_den_eq_num_iff_eq (A := B)).mpr (rfl : x = x)]

omit [IsDomain B] [UniqueFactorizationMonoid B] [IsNoetherianRing B] in
private theorem height_above {P : Ideal B} [P.IsPrime] (hP : P.height = 1)
    {I : Ideal A} (hI : I ≠ ⊥) (h : I.under B ≤ P) :
    ∃ Q : Ideal A, Q.IsPrime ∧ Q.height = 1 ∧ I ≤ Q := by
  obtain ⟨Q,hQ,hp,hq⟩ := Ideal.exists_ideal_comap_le_prime (f := algebraMap B A) P I h
  have hmono : StrictMono (PrimeSpectrum.comap (algebraMap B A)) := by
    intro p q hpq
    exact Ideal.IsIntegral.under_lt_under (R := B) (I := p.asIdeal) (J := q.asIdeal) hpq
  have he := Order.height_le_height_apply_of_strictMono _ hmono (⟨Q,hp⟩ : PrimeSpectrum A)
  rw [← PrimeSpectrum.height_eq_orderHeight,← PrimeSpectrum.height_eq_orderHeight] at he
  have hle : Q.height ≤ P.height := he.trans (Ideal.height_mono hq)
  have hne : Q ≠ ⊥ := fun e => hI (eq_bot_iff.mpr (hQ.trans_eq e))
  refine ⟨Q,hp,le_antisymm (hle.trans_eq hP) ?_,hQ⟩
  rw [Order.one_le_iff_ne_zero,Ne,Ideal.height_eq_zero_iff_eq_bot]
  exact hne

/-- If an ideal of a finite extension has no codimension-one base point,
and its intersection with the base ring clears a denominator, the element
was already integral in the base ring. -/
theorem denominator_test (I : Ideal A) (hI : I ≠ ⊥)
    (hlocal : ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ¬ I ≤ Q)
    (x : E) (hx : ∀ b ∈ I.under B, IsLocalization.IsInteger B (algebraMap B E b * x)) :
    IsLocalization.IsInteger B x := by
  by_contra hn
  have hu : ¬ IsUnit (den B x : B) := mt isInteger_of_isUnit_den hn
  have h := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors (den B x).property hu
  obtain ⟨P,hP,hp,he⟩ := Ideal.exists_isPrime_height_eq (I := Ideal.span {(den B x : B)}) (n := 1) (by simpa using h)
  have hle : I.under B ≤ P :=
    fun b hb => hp (Ideal.mem_span_singleton.mpr (reduced_denominator (hx b hb)))
  obtain ⟨Q,hQ,he',hq⟩ := height_above (by simpa using he) hI hle
  exact hlocal Q hQ he' hq

end BCHM.Foundations.Projection
end

/-!
# Extension of the Laurent coefficient pairing

For a functional with finite translates, the translates are the coefficients
of a Laurent polynomial. The operation of taking this polynomial commutes
with Laurent multiplication. Clearing denominators then gives a linear map
from the function field to the field of coordinate ratios.
-/

@[expose] public noncomputable section
open scoped Classical

namespace BCHM.Foundations.Projection

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ}

def LaurentRing (k : Type u) [Field k] [Algebra k F] (a : Fin n → F) : Subalgebra k F :=
  Algebra.adjoin k (Set.range (Laurent a))

def LaurentField (k : Type u) [Field k] [Algebra k F] (a : Fin n → F) : IntermediateField k F :=
  IntermediateField.adjoin k (Set.range (Laurent a))

variable {a : Fin n → F} (ha : ∀ i, a i ≠ 0) {L l : F →ₗ[k] k}
  (hL : ∀ e, L (Laurent a e) = if e = 0 then 1 else 0)

theorem Laurent_mem (k : Type u) [Field k] [Algebra k F] (a : Fin n → F) (e : balanced n) :
    Laurent a e ∈ LaurentRing k a :=
  Algebra.subset_adjoin (Set.mem_range_self e)

include ha in
theorem LaurentRing_mem_iff {z : F} :
    z ∈ LaurentRing k a ↔ z ∈ Submodule.span k (Set.range (Laurent a)) := by
  let G : Submonoid F := {
    carrier := Set.range (Laurent a)
    one_mem' := ⟨0,Laurent_zero a⟩
    mul_mem' := by rintro _ _ ⟨e,rfl⟩ ⟨f,rfl⟩; exact ⟨e+f,Laurent_add ha e f⟩ }
  change z ∈ (Algebra.adjoin k (G : Set F)).toSubmodule ↔ _
  rw [Algebra.adjoin_eq_span,G.closure_eq]
  rfl

include ha hL in
theorem Laurent_coefficient (b : balanced n →₀ k) (e : balanced n) :
    L (Finsupp.linearCombination k (Laurent a) b / Laurent a e) = b e := by
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_div,map_sum,
    Finset.sum_eq_single e]
  · rw [smul_div_assoc,map_smul,div_self (Laurent_ne ha _),
      ← Laurent_zero a,hL,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro j _ h
    rw [smul_div_assoc,map_smul,← Laurent_sub ha,hL,ite_eq_right (sub_ne_zero.mpr h),smul_zero]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

def Match (a : Fin n → F) (L l : F →ₗ[k] k) (f z : F) : Prop :=
  z ∈ LaurentRing k a ∧ ∀ e, L (z / Laurent a e) = l (f / Laurent a e)

include ha hL in
theorem exists_match (f : F) (h : (Function.support fun e => l (f / Laurent a e)).Finite) :
    ∃ z, Match a L l f z := by
  let b := Finsupp.ofSupportFinite _ h
  refine ⟨Finsupp.linearCombination k (Laurent a) b,?_,Laurent_coefficient ha hL b⟩
  rw [LaurentRing_mem_iff ha,← Finsupp.range_linearCombination]
  exact ⟨_,rfl⟩

include ha hL in
theorem Match.unique {f z z' : F} (h : Match a L l f z) (h' : Match a L l f z') :
    z = z' := by
  have h₁ := h.1
  have h₂ := h'.1
  rw [LaurentRing_mem_iff ha,← Finsupp.range_linearCombination] at h₁ h₂
  obtain ⟨b,rfl⟩ := h₁
  obtain ⟨c,rfl⟩ := h₂
  refine congrArg _ (show b = c from Finsupp.ext fun e => ?_)
  rw [← Laurent_coefficient ha hL,← Laurent_coefficient ha hL,h.2,h'.2]

theorem Match.add {f g z w : F} (hf : Match a L l f z) (hg : Match a L l g w) :
    Match a L l (f+g) (z+w) :=
  ⟨add_mem hf.1 hg.1,fun e => by rw [add_div,add_div,map_add,map_add,hf.2,hg.2]⟩

include ha in
theorem Match.mul {f z : F} (hf : Match a L l f z) {r : F} (hr : r ∈ LaurentRing k a) :
    Match a L l (r*f) (r*z) := by
  refine ⟨mul_mem hr hf.1,?_⟩
  rw [LaurentRing_mem_iff ha] at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d,rfl⟩ := hx
    intro e
    have ht (w : F) : Laurent a d * w / Laurent a e = w / Laurent a (e-d) := by
      rw [Laurent_sub ha,div_div_eq_mul_div,mul_comm]
    rw [ht,ht,hf.2]
  | zero => simp
  | add x y _ _ hx hy =>
    intro e
    rw [add_mul,add_mul,add_div,add_div,map_add,map_add,hx,hy]
  | smul c x _ hx =>
    intro e
    rw [smul_mul_assoc,smul_mul_assoc,smul_div_assoc,smul_div_assoc,map_smul,map_smul,hx]

def RationalMatch (a : Fin n → F) (L l : F →ₗ[k] k) (f z : F) : Prop :=
  ∃ u ∈ LaurentRing k a, u ≠ 0 ∧ Match a L l (u*f) (u*z)

theorem Match.rational {f z : F} (hf : Match a L l f z) : RationalMatch a L l f z :=
  ⟨1,one_mem _,one_ne_zero,by simpa using hf⟩

theorem RationalMatch.mem {f z : F} (hf : RationalMatch a L l f z) :
    z ∈ LaurentField k a := by
  obtain ⟨u,hu,hn,h⟩ := hf
  exact IntermediateField.mem_adjoin_iff_div.mpr ⟨_,h.1,_,hu,(mul_div_cancel_left₀ z hn).symm⟩

include ha in
private theorem RationalMatch.extend {f z : F} (hf : RationalMatch a L l f z)
    {r : F} (hr : r ∈ LaurentRing k a) : RationalMatch a L l (r*f) (r*z) := by
  obtain ⟨u,hu,hn,h⟩ := hf
  refine ⟨u,hu,hn,?_⟩
  rw [mul_left_comm u r,mul_left_comm u r]
  exact Match.mul ha h hr

include ha hL in
theorem RationalMatch.unique {f z z' : F} (h : RationalMatch a L l f z)
    (h' : RationalMatch a L l f z') : z = z' := by
  obtain ⟨u,hu,hn,h⟩ := h
  obtain ⟨v,hv,hm,h'⟩ := h'
  have h₁ := Match.mul ha h hv
  have h₂ := Match.mul ha h' hu
  rw [mul_left_comm u v,mul_left_comm u v] at h₂
  exact mul_left_cancel₀ hn (mul_left_cancel₀ hm (Match.unique ha hL h₁ h₂))

include ha in
theorem RationalMatch.add {f g z w : F} (hf : RationalMatch a L l f z)
    (hg : RationalMatch a L l g w) : RationalMatch a L l (f+g) (z+w) := by
  obtain ⟨u,hu,hn,h⟩ := hf
  obtain ⟨v,hv,hm,h'⟩ := hg
  refine ⟨v*u,mul_mem hv hu,mul_ne_zero hm hn,?_⟩
  have h₁ := Match.mul ha h hv
  have h₂ := Match.mul ha h' hu
  rw [mul_left_comm u v,mul_left_comm u v] at h₂
  rw [mul_add,mul_add,mul_assoc,mul_assoc,mul_assoc,mul_assoc]
  exact h₁.add h₂

include ha hL in
theorem extend_match
    (h : ∀ f : F, ∃ u ∈ LaurentRing k a, u ≠ 0 ∧
      (Function.support (fun e => l (u*f / Laurent a e))).Finite) :
    ∃ ψ : F →ₗ[LaurentField k a] LaurentField k a, ∀ f, RationalMatch a L l f (ψ f).val := by
  have exists_match' (f : F) : ∃ z : LaurentField k a, RationalMatch a L l f z.val := by
    obtain ⟨u,hu,hn,hs⟩ := h f
    obtain ⟨z,hz⟩ := exists_match ha hL _ hs
    have e : RationalMatch a L l f (z/u) := ⟨u,hu,hn,by rwa [mul_div_cancel₀ _ hn]⟩
    exact ⟨⟨_,e.mem⟩,e⟩
  choose ψ hψ using exists_match'
  have he (u : F) (hu : u ∈ LaurentRing k a) (f : F) :
      (ψ (u*f)).val = u*(ψ f).val :=
    RationalMatch.unique ha hL (hψ _) (RationalMatch.extend ha (hψ _) hu)
  refine ⟨{ toFun := ψ
            map_add' := fun f g => Subtype.ext (RationalMatch.unique ha hL (hψ _)
              (RationalMatch.add ha (hψ f) (hψ g)))
            map_smul' := fun c f => ?_ },hψ⟩
  apply Subtype.ext
  change (ψ (c.val*f)).val = c.val*(ψ f).val
  obtain ⟨r,hr,v,hv,hc⟩ := IntermediateField.mem_adjoin_iff_div.mp c.property
  by_cases h0 : v = 0
  · rw [hc,h0,div_zero,he _ (zero_mem _)]
  apply mul_left_cancel₀ h0
  rw [← he _ hv,← mul_assoc v c.val,← mul_assoc v c.val,hc,
    mul_div_cancel₀ _ h0,he _ hr]

end BCHM.Foundations.Projection
end
