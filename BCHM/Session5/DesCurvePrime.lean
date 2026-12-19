module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Jacobson.Ring
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

/-! Cutting a one-dimensional component through a closed specialization
of a prescribed prime, over an arbitrary ground field. -/
@[expose] public noncomputable section
open scoped Classical
open Polynomial
universe u
namespace BCHM.NV.Cutting
variable {R k : Type u} [CommRing R] [Field k] [Algebra k R]

include k in
lemma closedOnPrime [Algebra.FiniteType k R] (P : Ideal R) [hp : P.IsPrime]
    (g : R) (hg : g ∉ P) :
    ∃ M : Ideal R, M.IsMaximal ∧ P ≤ M ∧ g ∉ M := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have hn : g ∉ P.jacobson := by rwa [← P.radical_eq_jacobson,hp.radical]
  rw [Ideal.jacobson,Ideal.mem_sInf] at hn
  by_contra! h
  exact hn (fun M hM => h M hM.2 hM.1)

lemma avoidComponents [IsNoetherianRing R] (I P : Ideal R) (hp : P ∈ I.minimalPrimes) :
    ∃ g : R, g ∉ P ∧ ∀ L : Ideal R, L.IsPrime → I ≤ L → g ∉ L → P ≤ L := by
  let A := {Q : Ideal R | Q ∈ I.minimalPrimes ∧ Q ≠ P}
  have : Fintype A := (I.finite_minimalPrimes_of_isNoetherianRing.subset
    (show A ⊆ I.minimalPrimes from fun Q hQ => hQ.1)).fintype
  have hall (Q : A) : ∃ g : R, g ∈ Q.val ∧ g ∉ P := by
    by_contra! h
    have hle : Q.val ≤ P := fun x hx => h x hx
    exact Q.property.2 (le_antisymm hle (hp.2 Q.property.1.1 hle))
  choose t ht hn using hall
  let g := ∏ i, t i
  have hg : g ∉ P := by
    intro h
    obtain ⟨i,_,hi⟩ := hp.1.1.prod_mem_iff.mp h
    exact hn i hi
  refine ⟨g,hg,fun L hL hI hne => ?_⟩
  obtain ⟨Q,hQ,hql⟩ := Ideal.exists_minimalPrimes_le hI
  by_cases he : Q = P
  · rwa [← he]
  let q : A := ⟨Q,hQ,he⟩
  exact (hne (L.prod_mem (Finset.mem_univ q) (hql (ht q)))).elim

variable [Algebra.FiniteType k R] [IsDomain R] {n : ℕ}

lemma cutPrime (t : Fin n → R) (M : Ideal R) [hm : M.IsMaximal]
    (hd : ringKrullDim R = (n+1 : ℕ)) :
    ∃ q : Ideal R, q.IsPrime ∧ q < M ∧ ∀ i, IsIntegral k (Ideal.Quotient.mk q (t i)) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let K := R ⧸ M
  letI : Field K := Ideal.Quotient.field M
  have : Module.Finite k K := finite_of_finite_type_of_isJacobsonRing k K
  choose p hp he using fun i =>
    (show IsIntegral k (Ideal.Quotient.mk M (t i)) from Algebra.IsIntegral.isIntegral _)
  let f (i) := aeval (t i) (p i)
  let T := Finset.univ.image f
  have hT : Ideal.span (T : Set R) ≤ M := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change f i ∈ M
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ k M (aeval (t i) (p i)) = 0
    rw [← aeval_algHom_apply]
    exact he i
  obtain ⟨q,hq,hle⟩ := Ideal.exists_minimalPrimes_le hT
  have hlt : q < M := by
    refine lt_of_le_of_ne hle ?_
    intro e
    have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq
    have hcard : T.card ≤ n := Finset.card_image_le.trans (by simp)
    have h' : q.height ≤ n := h.trans (by exact_mod_cast hcard)
    have ha := (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k R).1 M
    rw [← e,hd] at ha
    have heq : (n+1 : ℕ) ≤ n := by
      have : ((n+1 : ℕ) : WithBot ℕ∞) ≤ ↑(n : ℕ∞) := ha.le.trans (by exact_mod_cast h')
      exact_mod_cast this
    omega
  refine ⟨q,hq.1.1,hlt,fun i => ⟨p i,hp i,?_⟩⟩
  have hq' := hq.1.2 (Ideal.subset_span (show f i ∈ (T : Set R) from
    Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩))
  have h : Ideal.Quotient.mkₐ k q (aeval (t i) (p i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq'
  rw [← aeval_algHom_apply] at h
  exact h

lemma cutsAvoid (P : Ideal R) [hp : P.IsPrime] (t : Fin n → R)
    (hd : ringKrullDim R = (n+1 : ℕ)) (z : R) (hz : P ∈ (Ideal.span {z}).minimalPrimes)
    (v : R) (hv : v ∉ P)
    (hfin : ∀ p : Ideal R, p.IsPrime → P ≤ p → v ∉ p →
      (∀ i, IsIntegral k (Ideal.Quotient.mk p (t i))) → p.IsMaximal) :
    ∃ (q M : Ideal R), q.IsPrime ∧ M.IsMaximal ∧ q < M ∧ P ≤ M ∧ v ∉ M ∧
      (∀ i, IsIntegral k (Ideal.Quotient.mk q (t i))) ∧
      Transcendental k (Ideal.Quotient.mk q z) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨g,hg,h⟩ := avoidComponents _ _ hz
  obtain ⟨M,hM,hpM,hnot⟩ := closedOnPrime (k := k) P (g*v) (hp.mul_notMem hg hv)
  obtain ⟨q,hq,hlt,ht⟩ := cutPrime (k := k) t M hd
  have hv' : v ∉ M := fun h => hnot (M.mul_mem_left _ h)
  have hg' : g ∉ M := fun h => hnot (M.mul_mem_right _ h)
  have hz' : z ∉ q := by
    intro hzq
    have hsub := h q hq (q.span_singleton_le_iff_mem.mpr hzq) (fun h => hg' (hlt.le h))
    have hh := hfin q hq hsub (fun h => hv' (hlt.le h)) ht
    exact hlt.ne (hh.eq_of_le hM.isPrime.ne_top hlt.le)
  refine ⟨q,M,hq,hM,hlt,hpM,hv',ht,fun ha => ?_⟩
  obtain ⟨a,_,c,hc,he⟩ := ha.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero
    (mt Ideal.Quotient.eq_zero_iff_mem.mp hz'))
  apply (map_ne_zero (algebraMap k (R ⧸ M))).mpr hc
  let f := Ideal.Quotient.factorₐ k hlt.le
  rw [← f.commutes,← he,map_mul]
  simp [f,Ideal.Quotient.eq_zero_iff_mem.mpr (hpM (P.span_singleton_le_iff_mem.mp hz.1.2))]

end BCHM.NV.Cutting
end

@[expose] public noncomputable section
open scoped Classical
open Polynomial
universe u
namespace BCHM.NV.Cutting
variable {R S k : Type u} [CommRing R] [CommRing S] [Field k]
    [Algebra k R] [Algebra k S] {n : ℕ}

lemma mapAeval (A : Subalgebra k R) (B : Subalgebra k S)
    (g : R →ₐ[k] S) (f : A →+* B) (hc : ∀ a : A, g a = (f a).val)
    (x : R) (p : A[X]) : g (aeval x p) = aeval (g x) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a =>
    simp only [aeval_monomial,map_monomial, map_mul,map_pow]
    change g a.val * _ = (f a).val * _
    rw [hc]

lemma integralCoeff (t : Fin n → R) (g : R →ₐ[k] S)
    (ht : ∀ i, IsIntegral k (g (t i))) {a : R} (ha : a ∈ Algebra.adjoin k (Set.range t)) :
    IsIntegral k (g a) := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact ht i
  | algebraMap c => rw [g.commutes]; exact isIntegral_algebraMap
  | add u v _ _ hu hv => rw [map_add]; exact hu.add hv
  | mul u v _ _ hu hv => rw [map_mul]; exact hu.mul hv

lemma relationNe [IsDomain S] (A : Subalgebra k R) (g : R →ₐ[k] S)
    (ha : ∀ a ∈ A, IsIntegral k (g a)) {x : R} (hx : Transcendental k (g x))
    (p : A[X]) (i : ℕ) (hp : g (p.coeff i) ≠ 0) : g (aeval x p) ≠ 0 := by
  let f : A →+* integralClosure k S :=
    (g.toRingHom.comp A.val.toRingHom).codRestrict _ (fun a => ha _ a.property)
  rw [mapAeval A _ g f (fun _ => rfl)]
  intro he
  apply hx.integralClosure
  refine ⟨_,?_,he⟩
  intro hn
  have h := congrArg (fun q => q.coeff i) hn
  rw [coeff_map,coeff_zero] at h
  exact hp (congrArg Subtype.val h)

lemma liftsRelation (A : Subalgebra k R) (g : R →ₐ[k] S)
    (x : R) (hx : IsAlgebraic (A.map g) (g x)) :
    ∃ (p : A[X]) (i : ℕ), g (p.coeff i) ≠ 0 ∧ g (aeval x p) = 0 := by
  obtain ⟨q,hq,h⟩ := hx
  let f : A →+* A.map g := (g.toRingHom.comp A.val.toRingHom).codRestrict _
    (fun a => ⟨a.val,a.property,rfl⟩)
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a,ha,he⟩ := b.property
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  obtain ⟨p,rfl⟩ := Polynomial.map_surjective f hf q
  refine ⟨p,(p.map f).natDegree,?_,by rw [mapAeval A _ g f (fun _ => rfl),h]⟩
  have hne := leadingCoeff_ne_zero.mpr hq
  rw [leadingCoeff,coeff_map] at hne
  exact fun he => hne (Subtype.ext he)

lemma integralOpen [Algebra.FiniteType k R] (P : Ideal R) [hp : P.IsPrime]
    (t : Fin n → R)
    (ha : ∀ x : R, IsAlgebraic ((Algebra.adjoin k (Set.range t)).map (Ideal.Quotient.mkₐ k P))
      (Ideal.Quotient.mkₐ k P x)) :
    ∃ v : R, v ∉ P ∧ ∀ q : Ideal R, q.IsPrime → P ≤ q → v ∉ q →
      (∀ i, IsIntegral k (Ideal.Quotient.mk q (t i))) → q.IsMaximal := by
  let A := Algebra.adjoin k (Set.range t)
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType k R)
  choose p i hne he using fun x : s => liftsRelation A (Ideal.Quotient.mkₐ k P) x.val (ha x.val)
  let b : s → R := fun x => ((p x).coeff (i x)).val
  let v := ∏ x : s, b x
  have hv : v ∉ P := by
    intro h
    obtain ⟨x,_,hx⟩ := hp.prod_mem_iff.mp h
    exact hne x (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  refine ⟨v,hv,fun q hq hsub hn ht => ?_⟩
  let g := Ideal.Quotient.mkₐ k q
  have hv' (x : s) : g (b x) ≠ 0 :=
    fun h => hn (q.prod_mem (Finset.mem_univ x) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hall (x : R) : IsIntegral k (g x) := by
    have hx : x ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      by_contra h
      have htr : Transcendental k (g x) := mt IsAlgebraic.isIntegral h
      let a : s := ⟨x,hx⟩
      exact relationNe A g (fun _ => integralCoeff t g ht) htr (p a) (i a) (hv' a)
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hsub (Ideal.Quotient.eq_zero_iff_mem.mp (he a))))
    | algebraMap c => rw [g.commutes]; exact isIntegral_algebraMap
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
  apply Ideal.isMaximal_iff.mpr
  refine ⟨q.ne_top_iff_one.mp hq.ne_top,fun I x hle hx hxi => ?_⟩
  obtain ⟨a,_,c,hc,he⟩ := (hall x).isAlgebraic.exists_ne_zero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective a
  have hy : x*y-algebraMap k R c ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change g (x*y-algebraMap k R c) = 0
    rw [map_sub,map_mul,g.commutes]
    exact sub_eq_zero.mpr he
  apply I.eq_top_iff_one.mp
  exact I.eq_top_of_isUnit_mem (show algebraMap k R c ∈ I from
    by simpa using I.sub_mem (I.mul_mem_right y hxi) (hle hy))
    ((isUnit_iff_ne_zero.mpr hc).map _)

variable [Algebra.FiniteType k R] [IsDomain R]
lemma cutAvoidingPrime (P : Ideal R) [hp : P.IsPrime] (z : R)
    (hz : P ∈ (Ideal.span {z}).minimalPrimes)
    (t : Fin n → R) (hd : ringKrullDim R = (n+1 : ℕ))
    (ha : ∀ x : R, IsAlgebraic ((Algebra.adjoin k (Set.range t)).map (Ideal.Quotient.mkₐ k P))
      (Ideal.Quotient.mkₐ k P x))
    (hi : ∀ a ∈ Algebra.adjoin k (Set.range t), a ∈ P → a = 0)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (Algebra.adjoin k (Set.range t)) ({z} : Set R)) R)
    {w : R} (hw : w ≠ 0) :
    ∃ (q M : Ideal R), q.IsPrime ∧ M.IsMaximal ∧ q < M ∧ P ≤ M ∧ w ∉ q ∧
      (∀ i, IsIntegral k (Ideal.Quotient.mk q (t i))) ∧
      Transcendental k (Ideal.Quotient.mk q z) := by
  let A := Algebra.adjoin k (Set.range t)
  let B := Algebra.adjoin A ({z} : Set R)
  obtain ⟨u,_,b,hb,hu⟩ := (halg.isAlgebraic w).exists_ne_zero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero hw)
  have hb' : b.val ∈ Algebra.adjoin A ({z} : Set R) := b.property
  have hb' : b.val ∈ (aeval z : A[X] →ₐ[A] R).range := by
    exact (show Algebra.adjoin A ({z} : Set R) ≤ _ from
      le_of_eq (Algebra.adjoin_singleton_eq_range_aeval A z)) hb'
  obtain ⟨p,hp'⟩ := hb' 
  have hne : p ≠ 0 := by
    intro h
    exact hb (Subtype.ext (hp'.symm.trans (by rw [h,map_zero]; rfl)))
  let c := (p.leadingCoeff : R)
  have hc : c ∉ P := fun h => (leadingCoeff_ne_zero.mpr hne) (Subtype.ext (hi _ p.leadingCoeff.property h))
  obtain ⟨v,hv,hfin⟩ := integralOpen P t ha
  obtain ⟨q,M,hq,hM,hlt,hP,hcv,ht,hz'⟩ :=
    cutsAvoid (k := k) P t hd z hz (c*v) (hp.mul_notMem hc hv)
      (fun p h₁ h₂ h₃ => hfin p h₁ h₂ (fun h => h₃ (p.mul_mem_left c h)))
  refine ⟨q,M,hq,hM,hlt,hP,?_,ht,hz'⟩
  have hnc : c ∉ q := fun h => hcv (M.mul_mem_right _ (hlt.le h))
  have hneq := relationNe A (Ideal.Quotient.mkₐ k q) (fun _ => integralCoeff t _ ht) hz' p
    p.natDegree (mt Ideal.Quotient.eq_zero_iff_mem.mp hnc)
  intro h
  apply hneq
  change Ideal.Quotient.mk q (aeval z p) = 0
  change aeval z p = b.val at hp'
  rw [hp',Ideal.Quotient.eq_zero_iff_mem]
  change algebraMap B R b ∈ q
  rw [← hu]
  exact q.mul_mem_right _ h

end BCHM.NV.Cutting
end

@[expose] public noncomputable section
open scoped Classical
open Polynomial
universe u
namespace BCHM.NV.Cutting
variable {R k : Type u} [CommRing R] [Field k] [Algebra k R]
    [Algebra.FiniteType k R] [IsDomain R] {n : ℕ}

lemma cutThrough (P : Ideal R) [hp : P.IsPrime] (z : R) (hz0 : z ≠ 0)
    (hz : P ∈ (Ideal.span {z}).minimalPrimes)
    (t : Fin n → R) (hd : ringKrullDim R = (n+1 : ℕ))
    (hd' : Algebra.trdeg k R ≤ ↑(n+1 : ℕ))
    (ht : IsTranscendenceBasis k (Ideal.Quotient.mkₐ k P ∘ t))
    {w : R} (hw : w ≠ 0) :
    ∃ (q M : Ideal R), q.IsPrime ∧ M.IsMaximal ∧ q < M ∧ P ≤ M ∧ w ∉ q ∧
      (∀ i, IsIntegral k (Ideal.Quotient.mk q (t i))) ∧
      Transcendental k (Ideal.Quotient.mk q z) := by
  let A := Algebra.adjoin k (Set.range t)
  let g := Ideal.Quotient.mkₐ k P
  have ha (x : R) : IsAlgebraic (A.map g) (g x) := by
    unfold A
    rw [← Algebra.adjoin_image,← Set.range_comp]
    exact ht.isAlgebraic.isAlgebraic _
  have hi (x : R) (hx : x ∈ A) (h : x ∈ P) : x = 0 := by
    unfold A at hx
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p,rfl⟩ := hx
    have he : g (MvPolynomial.aeval t p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [MvPolynomial.comp_aeval_apply] at he
    have hzero : p = 0 :=
      (algebraicIndependent_iff_injective_aeval.mp ht.1) (he.trans (map_zero _).symm)
    rw [hzero,map_zero]
  have htr : Transcendental A z := by
    intro h
    obtain ⟨v,_,a,ha,he⟩ := h.exists_ne_zero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hz0)
    have hz' : z ∈ P := P.span_singleton_le_iff_mem.mp hz.1.2
    refine ha (Subtype.ext (hi a.val a.property ?_))
    change algebraMap A R a ∈ P
    rw [← he]
    exact P.mul_mem_right _ hz'
  have h₁ := ((ht.1.of_comp g).option_iff_transcendental z).mpr htr
  have h₂ := h₁.isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (by simpa using hd')
  let C := Algebra.adjoin k (Set.range fun i : Option (Fin n) => i.elim z t)
  let B := Algebra.adjoin A ({z} : Set R)
  have hle : C ≤ B.restrictScalars k := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact Algebra.subset_adjoin (Set.mem_singleton z)
    | some i => exact B.algebraMap_mem (⟨t i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : A)
  let f := (Subalgebra.inclusion hle).toRingHom
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun a : B.restrictScalars k => a.val) h)
  have hB : Algebra.IsAlgebraic B R := by
    constructor
    intro u
    have hu : IsAlgebraic C u := h₂.isAlgebraic.isAlgebraic _
    exact hu.ringHom_of_comp_eq f (RingHom.id R) hf rfl
  exact cutAvoidingPrime P z hz t hd ha hi hB hw

end BCHM.NV.Cutting
end
