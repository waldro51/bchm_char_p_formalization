module

public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
public import StacksFrontier.RingTheory.RegularLocalRing.AssociatedGradedPolynomial
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Data.Finset.Lattice.Fold

/-! A uniform lower bound on iterated sumsets of bounded exponent vectors.
Slice by the first coordinate and group the other coordinates according
to how many lifts they have. Apply Cauchy–Davenport on each fibre. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace BCHM.Bounded.Sumsets

variable {d M n : ℕ}
abbrev Vector (d : ℕ) := Fin d → ℕ
def tail (a : Vector (d+1)) : Vector d := fun i => a i.succ

def fibre (A : Finset (Vector (d+1))) (y : Vector d) : Finset ℕ :=
  (A.filter fun a => tail a = y).image fun a => a 0

lemma fibre_card (A : Finset (Vector (d+1))) :
    A.card = ∑ y ∈ A.image tail, (fibre A y).card := by
  rw [card_eq_sum_card_image tail A]
  refine sum_congr rfl fun y _ => (card_image_of_injOn ?_).symm
  intro a ha b hb e
  have ht := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  exact funext (Fin.cases e (fun i => congrFun ht i))

lemma fibre_add (A B : Finset (Vector (d+1))) (x y : Vector d) :
    fibre A x + fibre B y ⊆ fibre (A+B) (x+y) := by
  intro t ht
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  obtain ⟨ha',rfl⟩ := mem_filter.mp ha
  obtain ⟨hb',rfl⟩ := mem_filter.mp hb
  exact mem_image.mpr ⟨a+b,mem_filter.mpr ⟨add_mem_add ha' hb',rfl⟩,rfl⟩

lemma fibre_bound (A : Finset (Vector (d+1))) (B : Finset (Vector d)) (u : ℕ)
    (h : ∀ y ∈ B, u+1 ≤ (fibre A y).card) (n : ℕ) :
    ∀ y ∈ n • B, n*u+1 ≤ (fibre (n • A) y).card := by
  induction n with
  | zero =>
    intro y hy
    rw [zero_smul,mem_zero] at hy
    rw [zero_mul,zero_add,zero_smul,hy]
    exact card_pos.mpr ⟨0,mem_image.mpr ⟨0,mem_filter.mpr ⟨mem_zero.mpr rfl,rfl⟩,rfl⟩⟩
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    have h₁ := ih x hx
    have h₂ := h y hy
    have he := (cauchy_davenport_add_of_linearOrder_isCancelAdd
      (card_pos.mp (by omega : 0 < (fibre (n • A) x).card))
      (card_pos.mp (by omega : 0 < (fibre A y).card))).trans (card_le_card (fibre_add _ _ _ _))
    rw [Nat.succ_mul]
    omega

private lemma sum_transpose {α : Type*} [DecidableEq α] (A : Finset α) (M : ℕ)
    (B : ℕ → Finset α) (h : ∀ i ∈ range M, B i ⊆ A) :
    (∑ i ∈ range M, (B i).card) =
      ∑ y ∈ A, ((range M).filter fun i => y ∈ B i).card := by
  classical
  have he (i) (hi : i ∈ range M) : A.filter (· ∈ B i) = B i :=
    by
      ext y
      exact mem_filter.trans (and_iff_right_of_imp (fun h' => h i hi h'))
  calc
    _ = ∑ i ∈ range M, ∑ y ∈ A, if y ∈ B i then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter,he i hi]; simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by rw [← sum_filter]; simp

private lemma box (A : Finset (Vector d)) (h : ∀ a ∈ A, ∀ i, a i < M) :
    A.card ≤ M^d := by
  let T := Finset.univ.image (fun v : Fin d → Fin M => fun i => (v i).val)
  have hc : T.card ≤ M^d := by
    refine card_image_le.trans ?_
    simp [Fintype.card_fun]
  refine (card_le_card ?_).trans hc
  exact fun a ha => mem_image.mpr ⟨fun i => ⟨_,h a ha i⟩,mem_univ _,rfl⟩

private lemma thresholds (A : Finset (Vector (d+1))) (h : ∀ a ∈ A, ∀ i, a i < M) :
    ∃ B : ℕ → Finset (Vector d),
      (∀ j, ∀ a ∈ B j, ∀ i, a i < M) ∧
      A.card ≤ (∑ j ∈ range M, (B j).card) + M^d ∧
      ∀ n : ℕ, n * (∑ j ∈ range M, (n • B j).card) ≤ (n • A).card := by
  let T := A.image tail
  let B (j : ℕ) := T.filter fun y => j+2 ≤ (fibre A y).card
  have hT (a) (ha : a ∈ T) : ∀ i, a i < M := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact fun i => h z hz i.succ
  refine ⟨B,fun j a ha => hT _ (mem_filter.mp ha).1,?_,fun n => ?_⟩
  · rw [fibre_card, sum_transpose T M B (fun i _ => filter_subset _ _)]
    refine le_trans ?_ (Nat.add_le_add_left (box T hT) _)
    rw [show T.card = ∑ _ ∈ T, (1 : ℕ) by simp,← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have hb : (fibre A y).card ≤ M := by
      rw [← card_range M]
      refine card_le_card ?_
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (h z (mem_filter.mp hz).1 0)
    have hs : range ((fibre A y).card-1) ⊆ (range M).filter fun j => y ∈ B j := by
      intro j hj
      rw [mem_range] at hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨hy,by omega⟩⟩
    have hi := card_le_card hs
    rw [card_range] at hi
    omega
  · let U := (n • A).image tail
    have hb (j y) (hy : y ∈ n • B j) : n*(j+1)+1 ≤ (fibre (n • A) y).card :=
      fibre_bound A (B j) (j+1) (fun z hz => (mem_filter.mp hz).2) n y hy
    have hu (j) (_ : j ∈ range M) : n • B j ⊆ U := by
      intro y hy
      obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) (hb _ _ hy))
      obtain ⟨z,hz,_⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    rw [sum_transpose U M _ hu,mul_sum,fibre_card]
    apply sum_le_sum
    intro y _
    let S := (range M).filter fun j => y ∈ n • B j
    by_cases hs : S.Nonempty
    · let j := S.max' hs
      have hj := hb j y (mem_filter.mp (S.max'_mem hs)).2
      have hsub : S ⊆ range (j+1) :=
        fun i hi => mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi))
      have hc := card_le_card hsub
      rw [card_range] at hc
      exact (Nat.mul_le_mul_left n hc).trans (Nat.le_of_succ_le hj)
    change n*S.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hs]

theorem lower (A : Finset (Vector d)) (h : ∀ a ∈ A, ∀ i, a i < M) (n : ℕ) :
    n^d * A.card ≤ (n • A).card + n^d * (d * M^(d-1)) := by
  induction d with
  | zero =>
    by_cases ha : A.Nonempty
    · obtain ⟨a,ha⟩ := ha
      have hlo : 0 < (n • A).card := card_pos.mpr ⟨_,nsmul_mem_nsmul ha⟩
      have hhi := box A h
      simp only [pow_zero,one_mul,zero_mul,add_zero] at hhi ⊢
      omega
    simp [not_nonempty_iff_eq_empty.mp ha]
  | succ d ih =>
    obtain ⟨B,hB,h₁,h₂⟩ := thresholds A h
    have hc := sum_le_sum (s := range M) fun j _ => ih (B j) (hB j)
    rw [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at hc
    have he : M * (d * M^(d-1)) + M^d = (d+1) * M^d := by
      cases d with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel,pow_succ]; ring
    rw [Nat.add_sub_cancel,← he]
    calc
      _ ≤ n^(d+1) * ((∑ j ∈ range M, (B j).card) + M^d) := Nat.mul_le_mul_left _ h₁
      _ = n * (n^d * ∑ j ∈ range M, (B j).card) + n^(d+1) * M^d := by rw [mul_add,pow_succ']; ring
      _ ≤ n * ((∑ j ∈ range M, (n • B j).card) + M*(n^d * (d*M^(d-1)))) +
          n^(d+1) * M^d := Nat.add_le_add_right (Nat.mul_le_mul_left n hc) _
      _ = n * (∑ j ∈ range M, (n • B j).card) +
          n^(d+1) * (M*(d*M^(d-1)) + M^d) := by ring
      _ ≤ _ := Nat.add_le_add_right (h₂ n) _

end BCHM.Bounded.Sumsets
end
end

/-! Counting leading exponents one homogeneous layer at a time. -/
@[expose] public section
noncomputable section
open MvPolynomial Module
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Pivot
variable {k : Type u} [Field k] {d r s : ℕ}
abbrev Poly (d : ℕ) (k : Type u) [CommSemiring k] := MvPolynomial (Fin d) k
abbrev Exponents (d : ℕ) := Fin d → ℕ
def order (d : ℕ) : MonomialOrder (Fin d) := .lex
def leading (f : Poly d k) : Exponents d := (order d).degree f

theorem leading_mul {f g : Poly d k} (hf : f ≠ 0) (hg : g ≠ 0) :
    leading (f*g) = leading f + leading g := by
  ext i; exact DFunLike.congr_fun ((order d).degree_mul hf hg) i

theorem sum_leading {f : Poly d k} (hf : f ≠ 0) (hr : f.IsHomogeneous r) :
    ∑ i, leading f i = r := by
  rw [hr.degree_eq_sum_deg_support ((order d).degree_mem_support hf)]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  exact Finsupp.notMem_support_iff.mp hi

theorem independent {ι : Type*} [Fintype ι] (f : ι → Poly d k)
    (hf : ∀ i, f i ≠ 0) (hin : Function.Injective (fun i => leading (f i))) :
    LinearIndependent k f := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! h
  obtain ⟨a,ha⟩ := h
  let m := order d
  let S := Finset.univ.filter fun i => c i ≠ 0
  obtain ⟨b,hb,hm⟩ := S.exists_max_image (fun i => m.toSyn (m.degree (f i)))
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  let φ := MvPolynomial.lcoeff (R := k) (m.degree (f b))
  have hφ := congrArg φ hc
  rw [map_sum,map_zero,Finset.sum_eq_single b] at hφ
  · rw [map_smul,smul_eq_mul] at hφ
    exact mul_ne_zero (Finset.mem_filter.mp hb).2 (m.coeff_degree_ne_zero_iff.mpr (hf b)) hφ
  · intro i _ hi
    by_cases hc : c i = 0
    · simp [hc]
    have lt : m.toSyn (m.degree (f i)) < m.toSyn (m.degree (f b)) :=
      lt_of_le_of_ne (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
        fun h => hi (hin (congrArg DFunLike.coe (m.toSyn.injective h)))
    have hz : φ (f i) = 0 := m.coeff_eq_zero_of_lt lt
    rw [map_smul,hz,smul_zero]
  · simp

def spectrum (V : Submodule k (Poly d k)) : Set (Exponents d) :=
  {a | ∃ f ∈ V, f ≠ 0 ∧ leading f = a}

theorem count (V : Submodule k (Poly d k)) (h : ∀ f ∈ V, f.IsHomogeneous r) :
    ∃ A : Finset (Exponents d), (A : Set _) = spectrum V ∧
      A.card = finrank k V ∧ ∀ a ∈ A, ∑ i, a i = r := by
  have he (a) (ha : a ∈ spectrum V) : ∑ i, a i = r := by
    obtain ⟨f,hf,hf',rfl⟩ := ha
    exact sum_leading hf' (h _ hf)
  have hf : (spectrum V).Finite := by
    let box := fun v : Fin d → Fin (r+1) => fun i => (v i).val
    refine (Set.finite_range box).subset fun a ha => ⟨fun i => ⟨a i,?_⟩,rfl⟩
    have hle := Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [he a ha] at hle
    exact Nat.lt_succ_of_le hle
  let A := hf.toFinset
  have ha : (A : Set _) = spectrum V := hf.coe_toFinset
  refine ⟨A,ha,?_,fun a h => he a (ha ▸ h)⟩
  choose f hV hf' hdeg using (fun i : A => show ∃ g ∈ V, g ≠ 0 ∧ leading g = i.val from
    show i.val ∈ spectrum V by rw [← ha]; exact i.property)
  have hin : Function.Injective (fun i => leading (f i)) := by
    intro i j h; exact Subtype.ext ((hdeg i).symm.trans (h.trans (hdeg j)))
  let L : V →ₗ[k] (A → k) :=
    LinearMap.pi fun i => (MvPolynomial.lcoeff (R := k) ((order d).degree (f i))).comp V.subtype
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra he
    have hg' : g.val ≠ 0 := fun h => he (Subtype.ext h)
    have hmem : leading g.val ∈ A := by
      change leading g.val ∈ (A : Set _)
      rw [ha]
      exact ⟨g.val,g.property,hg',rfl⟩
    let i : A := ⟨_,hmem⟩
    have hc : (order d).degree (f i) = (order d).degree g.val :=
      Finsupp.ext (congrFun (hdeg i))
    have hz : g.val.coeff ((order d).degree (f i)) = 0 := congrFun hg i
    rw [hc] at hz
    exact ((order d).coeff_degree_ne_zero_iff.mpr hg') hz
  have : Module.Finite k V := Module.Finite.of_injective L hL
  refine le_antisymm ?_ (by simpa using LinearMap.finrank_le_finrank_of_injective hL)
  let g := fun i => (⟨f i,hV i⟩ : V)
  have hi : LinearIndependent k g :=
    LinearIndependent.of_comp V.subtype (independent f hf' hin)
  simpa using hi.fintype_card_le_finrank

end BCHM.Bounded.Pivot
end
end

/-! Initial forms in regular local coordinates. -/
@[expose] public section
noncomputable section
open AssociatedGraded IsLocalRing Module
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Pivot
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {d r s : ℕ}

structure Chart (k R : Type u) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] (d : ℕ) where
  equiv : Poly d k ≃+* gradedRing (maximalIdeal R)
  constants : ∀ c : k, equiv (MvPolynomial.C c) = degreeZeroRingHom (maximalIdeal R) (algebraMap k R c)
  homogeneous : ∀ n (a : ↥(maximalIdeal R ^ n)),
    (equiv.symm (classOfPow (maximalIdeal R) n a)).IsHomogeneous n

set_option maxHeartbeats 800000 in
theorem chart [IsRegularLocalRing R] (hd : ringKrullDim R = d)
    (h : Function.Bijective ((Ideal.Quotient.mk (maximalIdeal R)).comp (algebraMap k R))) :
    Nonempty (Chart k R d) := by
  let m := maximalIdeal R
  obtain ⟨S,hc,hS⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank m.fg_of_isNoetherianRing
  let x := S.toList
  have hx : Ideal.ofList x = m := by
    rw [Stacks.QuasiregularSequence.ofList_eq_span_range]
    have he : Set.range (fun i : Fin x.length => x[i]) = (↑S : Set R) := by
      ext a
      change (∃ i : Fin x.length, x[i] = a) ↔ a ∈ S
      rw [← Finset.mem_toList, List.mem_iff_get]
      rfl
    rwa [he]
  have hm : x.length = m.spanFinrank := by simpa [x] using hc
  have hd' : (x.length : WithBot ℕ∞) = d := by
    rw [hm,IsRegularLocalRing.spanFinrank_maximalIdeal,hd]
  have hd'' : x.length = d := by exact_mod_cast hd'
  subst d
  have hv (i : Fin x.length) : x[i] ∈ m := by
    rw [← hx,Stacks.QuasiregularSequence.ofList_eq_span_range]
    exact Ideal.subset_span (Set.mem_range_self i)
  let e₀ := RingEquiv.ofBijective _ h
  let e₁ := MvPolynomial.mapEquiv (Fin x.length) e₀
  let e₂ := IsRegularLocalRing.gradedRingEquivMvPolynomial x hx hm hv
  refine ⟨e₁.trans e₂,fun c => ?_,fun n a => ?_⟩
  · rw [RingEquiv.trans_apply]
    change e₂ (MvPolynomial.map e₀ (MvPolynomial.C c)) = _
    rw [MvPolynomial.map_C]
    change polyGradedHom m (fun i : Fin x.length => x[i]) hv (MvPolynomial.C (e₀ c)) = _
    rw [polyGradedHom,MvPolynomial.eval₂Hom_C]
    rfl
  · obtain ⟨f,hf,he⟩ :=
      ((IsRegularLocalRing.gradedRing_maximalIdeal_isPolynomialAlgebra x hx hm hv).2 n
        (classOfPow m n a)).mp (of_mem_grading m _)
    have he' : e₂ f = classOfPow m n a := he
    rw [RingEquiv.symm_trans_apply,← he',RingEquiv.symm_apply_apply]
    exact hf.map e₀.symm.toRingHom

variable (C : Chart k R d)

theorem class_zero (m : Ideal R) (n : ℕ) (a : ↥(m^n)) :
    classOfPow m n a = 0 ↔ a.val ∈ m^(n+1) := by
  change DirectSum.of _ n (mk m n ⟨a.val,_⟩) = 0 ↔ _
  rw [← map_zero (DirectSum.of (fun j => piece (M := R) m j) n),
    (DirectSum.of_injective n).eq_iff,AssociatedGraded.mk,Submodule.Quotient.mk_eq_zero]
  simp [ring_power_eq]

abbrev level (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] [IsLocalRing R]
    (n : ℕ) := (maximalIdeal R ^ n).restrictScalars k

def Chart.initial (n : ℕ) : level k R n →ₗ[k] Poly d k where
  toFun a := C.equiv.symm (classOfPow (maximalIdeal R) n a)
  map_add' x y := by erw [map_add,map_add]
  map_smul' c a := by
    change C.equiv.symm (classOfPow (maximalIdeal R) n (c • a)) =
      c • C.equiv.symm (classOfPow (maximalIdeal R) n a)
    apply C.equiv.injective
    erw [RingEquiv.apply_symm_apply,MvPolynomial.smul_eq_C_mul,map_mul,C.constants,
      RingEquiv.apply_symm_apply,degreeZeroRingHom_apply _ _ (by simp),← classOfPow_mul]
    exact classOfPow_congr _ (by simp) (Algebra.smul_def c a.val)

theorem Chart.zero (n : ℕ) (a : level k R n) :
    C.initial n a = 0 ↔ a.val ∈ level k R (n+1) := by
  change C.equiv.symm (classOfPow _ _ a) = 0 ↔ _
  erw [map_eq_zero_iff _ C.equiv.symm.injective,class_zero]
  rfl

theorem Chart.mul (n m : ℕ) (a : level k R n) (b : level k R m)
    (h : a.val*b.val ∈ level k R (n+m)) :
    C.initial (n+m) ⟨a.val*b.val,h⟩ = C.initial n a * C.initial m b := by
  change C.equiv.symm (classOfPow _ _ _) = C.equiv.symm _ * C.equiv.symm _
  erw [← map_mul,← classOfPow_mul]
  rfl

end BCHM.Bounded.Pivot
end
end

/-! Counting the distinct initial exponents of a finite space and its powers. -/
@[expose] public section
noncomputable section
open IsLocalRing Module
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Pivot
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {d : ℕ}
variable (C : Chart k R d)

def hits (W : Submodule k R) (a : Exponents d) : Prop :=
  ∃ (n : ℕ) (z : level k R n), z.val ∈ W ∧ C.initial n z ≠ 0 ∧ leading (C.initial n z) = a

theorem hits.mul {W U : Submodule k R} {a b : Exponents d} (ha : hits C W a) (hb : hits C U b) :
    hits C (W*U) (a+b) := by
  obtain ⟨n,x,hx,hx',rfl⟩ := ha
  obtain ⟨m,y,hy,hy',rfl⟩ := hb
  have hxy : x.val*y.val ∈ level k R (n+m) := by
    change _ ∈ maximalIdeal R ^ (n+m)
    rw [pow_add]
    exact Ideal.mul_mem_mul x.property y.property
  refine ⟨n+m,⟨x.val*y.val,hxy⟩,Submodule.mul_mem_mul hx hy,?_,?_⟩
  · rw [C.mul n m x y hxy]; exact mul_ne_zero hx' hy'
  · rw [C.mul n m x y hxy]; exact leading_mul hx' hy'

theorem hits.zero : hits C 1 0 := by
  let x : level k R 0 := ⟨1,by simp [level]⟩
  have hx : C.initial 0 x = 1 := by
    change C.equiv.symm (1 : AssociatedGraded.gradedRing (maximalIdeal R)) = 1
    rw [map_one]
  exact ⟨0,x,Submodule.mem_one.mpr ⟨1,map_one _⟩,by rw [hx]; exact one_ne_zero,
    by rw [hx]; exact congrArg DFunLike.coe ((order d).degree_one (R := k))⟩

theorem hits.powers (W : Submodule k R) (A : Finset (Exponents d)) (h : ∀ a ∈ A, hits C W a)
    (n : ℕ) : ∀ a ∈ n • A, hits C (W^n) a := by
  induction n with
  | zero =>
    intro a ha
    rw [zero_smul,Finset.mem_zero] at ha
    rw [ha,pow_zero]; exact hits.zero C
  | succ n ih =>
    rw [succ_nsmul,pow_succ]
    intro a ha
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp ha
    exact hits.mul C (ih _ hx) (h _ hy)

theorem layer (W : Submodule k R) [Module.Finite k W] (n : ℕ) :
    ∃ A : Finset (Exponents d),
      (∀ a, a ∈ A ↔ hits C W a ∧ ∑ i, a i = n) ∧
      A.card + finrank k (W ⊓ level k R (n+1) : Submodule k R) =
        finrank k (W ⊓ level k R n : Submodule k R) := by
  let U := W ⊓ level k R n
  let U' := W ⊓ level k R (n+1)
  have hle : U' ≤ U :=
    inf_le_inf_left _ (show level k R (n+1) ≤ level k R n from
      fun _ h => Ideal.pow_le_pow_right (Nat.le_succ _) h)
  let φ := (C.initial n).comp (Submodule.inclusion (show U ≤ level k R n from inf_le_right))
  have hk : LinearMap.ker φ = U'.comap U.subtype := by
    ext a
    have h : φ a = 0 ↔ a.val ∈ level k R (n+1) := C.zero _ _
    exact ⟨fun ha => ⟨a.property.1,h.mp ha⟩,fun ha => h.mpr ha.2⟩
  obtain ⟨A,hA,hc,hs⟩ := count (LinearMap.range φ) (r := n)
    (by rintro _ ⟨x,rfl⟩; exact C.homogeneous n _)
  refine ⟨A,fun a => ?_,?_⟩
  · constructor
    · intro ha
      obtain ⟨z,⟨x,rfl⟩,hz,he⟩ := show a ∈ spectrum (LinearMap.range φ) from hA ▸ ha
      exact ⟨⟨n,⟨x.val,x.property.2⟩,x.property.1,hz,he⟩,hs _ ha⟩
    · rintro ⟨⟨m,x,hx,hx',rfl⟩,h⟩
      have he := sum_leading hx' (C.homogeneous m x)
      obtain rfl := he.symm.trans h
      change leading (C.initial _ x) ∈ (A : Set (Exponents d))
      rw [hA]
      exact ⟨_,⟨⟨_,hx,x.property⟩,rfl⟩,hx',rfl⟩
  · have : Module.Finite k U := Module.Finite.of_injective
      (Submodule.inclusion (show U ≤ W from inf_le_left)) (Submodule.inclusion_injective _)
    have h := φ.finrank_range_add_finrank_ker
    rw [hk,(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
    rwa [hc]

theorem truncated (W : Submodule k R) [Module.Finite k W] (b : ℕ) :
    ∃ A : Finset (Exponents d),
      (∀ a, a ∈ A ↔ hits C W a ∧ ∑ i, a i < b) ∧
      A.card + finrank k (W ⊓ level k R b : Submodule k R) = finrank k W := by
  induction b with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    have h : level k R 0 = ⊤ := by ext a; simp [level]
    rw [h,inf_top_eq,Finset.card_empty,zero_add]
  | succ b ih =>
    obtain ⟨A,hA,hc⟩ := ih
    obtain ⟨B,hB,hd⟩ := layer C W b
    have hdis : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb =>
      ((hA _).mp ha).2.ne ((hB _).mp hb).2
    refine ⟨A ∪ B,fun a => ?_,?_⟩
    · rw [Finset.mem_union,hA,hB,← and_or_left,Nat.lt_succ_iff,le_iff_lt_or_eq]
    rw [Finset.card_union_of_disjoint hdis,add_assoc,hd,hc]

include C in
theorem lower (W : Submodule k R) [Module.Finite k W] (b : ℕ)
    (h : W ⊓ level k R b = ⊥) (m : ℕ) :
    m^d * finrank k W ≤ finrank k (W^m : Submodule k R) + m^d * (d*b^(d-1)) := by
  obtain ⟨A,hA,hc⟩ := truncated C W b
  rw [h,finrank_bot,add_zero] at hc
  have hb (a) (ha : a ∈ A) (i) : a i < b :=
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
      ((hA a).mp ha).2
  have hi := Sumsets.lower A hb m
  have : Module.Finite k (W^m : Submodule k R) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ‹Module.Finite k W›).pow m)
  obtain ⟨B,hB,hc'⟩ := truncated C (W^m) ((m • A).sup (fun a => ∑ i, a i)+1)
  have hs : m • A ⊆ B := by
    intro a ha
    refine (hB a).mpr ⟨hits.powers C W A (fun a h => ((hA a).mp h).1) m a ha,?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun a => ∑ i, a i) ha)
  rw [← hc]
  exact hi.trans (Nat.add_le_add_right ((Finset.card_le_card hs).trans
    ((Nat.le_add_right _ _).trans hc'.le)) _)

end BCHM.Bounded.Pivot
end
end
