module

public import BCHM.Session1.LayerBlocks
public import BCHM.Session1.BrunnField
public import BCHM.Session1.LayerModel
public import BCHM.Session1.LayerPath
public import BCHM.Session1.LayerPick
public import BCHM.Session5.DesCorrection
public import BCHM.Session5.DesFieldIntersection
public import BCHM.Session1.BoundedPivot
import BCHM.Session1.Brunn
import BCHM.Session1.LayerStrict
import BCHM.Session1.PrincipalDegree
import BCHM.Session5.DimCurve
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.RingTheory.RegularLocalRing.AssociatedGradedPolynomial

/-! Extending Session 1's discrete Brunn argument from a rational point to
a regular closed point. Saturating each space of initial forms over the
residue field costs at most a single multiplication by the span of lifts
of a residue basis, independent of the degree or space of sections. -/
@[expose] public noncomputable section
open Module AssociatedGraded IsLocalRing MvPolynomial
open scoped Classical Pointwise
universe u
namespace BCHM.NV.Increment.Local
open BCHM.Bounded.Pivot BCHM.Session1.Brunn
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {d : ℕ}

structure ResidueChart (R : Type u) [CommRing R] [IsLocalRing R] (d : ℕ) where
  equiv : Poly d (ResidueField R) ≃+* gradedRing (maximalIdeal R)
  constants : ∀ c : R, equiv (MvPolynomial.C (residue R c)) = degreeZeroRingHom (maximalIdeal R) c
  homogeneous : ∀ n (a : ↥(maximalIdeal R ^ n)),
    (equiv.symm (classOfPow (maximalIdeal R) n a)).IsHomogeneous n

set_option maxHeartbeats 800000 in
lemma chart [IsRegularLocalRing R] (hd : ringKrullDim R = d) :
    Nonempty (ResidueChart R d) := by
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
  let e := IsRegularLocalRing.gradedRingEquivMvPolynomial x hx hm hv
  refine ⟨e,fun c => ?_,fun n a => ?_⟩
  · change polyGradedHom m (fun i : Fin x.length => x[i]) hv (MvPolynomial.C (residue R c)) = _
    erw [polyGradedHom,MvPolynomial.eval₂Hom_C]
    rfl
  obtain ⟨f,hf,he⟩ :=
    ((IsRegularLocalRing.gradedRing_maximalIdeal_isPolynomialAlgebra x hx hm hv).2 n
      (classOfPow m n a)).mp (of_mem_grading m _)
  have he' : e f = classOfPow m n a := he
  erw [← he',RingEquiv.symm_apply_apply]
  exact hf

variable (C : ResidueChart R d)

def ResidueChart.initial (n : ℕ) : level k R n →ₗ[k] Poly d (ResidueField R) where
  toFun a := C.equiv.symm (classOfPow (maximalIdeal R) n a)
  map_add' x y := by erw [map_add,map_add]
  map_smul' c a := by
    change C.equiv.symm (classOfPow (maximalIdeal R) n (c • a)) =
      c • C.equiv.symm (classOfPow (maximalIdeal R) n a)
    rw [← IsScalarTower.algebraMap_smul (ResidueField R) c (C.equiv.symm _)]
    apply C.equiv.injective
    erw [RingEquiv.apply_symm_apply,MvPolynomial.smul_eq_C_mul,map_mul,
      show algebraMap k (ResidueField R) c = residue R (algebraMap k R c) from rfl,
      C.constants,RingEquiv.apply_symm_apply,degreeZeroRingHom_apply _ _ (by simp),
      ← classOfPow_mul]
    exact classOfPow_congr _ (by simp) (Algebra.smul_def c a.val)

lemma ResidueChart.zero (n : ℕ) (a : level k R n) :
    C.initial n a = 0 ↔ a.val ∈ level k R (n+1) := by
  change C.equiv.symm (classOfPow _ _ a) = 0 ↔ _
  erw [map_eq_zero_iff _ C.equiv.symm.injective,class_zero]
  rfl

lemma ResidueChart.mul (n m : ℕ) (a : level k R n) (b : level k R m)
    (h : a.val*b.val ∈ level k R (n+m)) :
    C.initial (n+m) ⟨a.val*b.val,h⟩ = C.initial n a * C.initial m b := by
  change C.equiv.symm (classOfPow _ _ _) = C.equiv.symm _ * C.equiv.symm _
  erw [← map_mul,← classOfPow_mul]
  rfl

def levelMap (W : Submodule k R) (m : ℕ) :
    (W ⊓ level k R m : Submodule k R) →ₗ[k] Poly d (ResidueField R) :=
  (C.initial m).comp (Submodule.inclusion (show W ⊓ level k R m ≤ level k R m from inf_le_right))

def forms (W : Submodule k R) (m : ℕ) :=
  Submodule.span (ResidueField R) (LinearMap.range (levelMap C W m) : Set (Poly d (ResidueField R)))

lemma ofLevel {m : ℕ} {W : Submodule k R} (x : level k R m) (hx : x.val ∈ W) :
    C.initial m x ∈ forms C W m :=
  Submodule.subset_span ⟨⟨x.val,hx,x.property⟩,rfl⟩

lemma homogeneous (W : Submodule k R) (m : ℕ) :
    forms C W m ≤ homogeneousSubmodule (Fin d) (ResidueField R) m := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,rfl⟩
  exact C.homogeneous m _

lemma form_mul {W U : Submodule k R} {m n : ℕ} :
    forms C W m * forms C U n ≤ forms C (W*U) (m+n) := by
  unfold forms
  rw [Submodule.span_mul_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  have hxy : x.val*y.val ∈ level k R (m+n) := by
    change _ ∈ maximalIdeal R ^ (m+n)
    rw [pow_add]
    exact Ideal.mul_mem_mul x.property.2 y.property.2
  exact Submodule.subset_span ⟨⟨_,Submodule.mul_mem_mul x.property.1 y.property.1,hxy⟩,
    C.mul m n ⟨_,x.property.2⟩ ⟨_,y.property.2⟩ hxy⟩

def hits (W : Submodule k R) (a : Exponents d) : Prop :=
  ∃ n, a ∈ spectrum (forms C W n)

lemma hit_mul {W U : Submodule k R} {a b : Exponents d} (ha : hits C W a) (hb : hits C U b) :
    hits C (W*U) (a+b) := by
  obtain ⟨n,x,hx,hx',rfl⟩ := ha
  obtain ⟨m,y,hy,hy',rfl⟩ := hb
  exact ⟨n+m,x*y,form_mul C (Submodule.mul_mem_mul hx hy),mul_ne_zero hx' hy',
    leading_mul hx' hy'⟩

def Lifts (T : Submodule k R) := ∀ c : ResidueField R, ∃ t ∈ T, residue R t = c

lemma lifts_exists [Module.Finite k (ResidueField R)] : ∃ T : Submodule k R, T.FG ∧ Lifts T := by
  let b := finBasis k (ResidueField R)
  choose x hx using fun i => (residue_surjective (R := R) (b i))
  let T := Submodule.span k (Set.range x)
  refine ⟨T,Submodule.fg_span (Set.finite_range x),fun c => ?_⟩
  have h : (Submodule.map (IsScalarTower.toAlgHom k R (ResidueField R)).toLinearMap T) = ⊤ := by
    rw [← b.span_eq]
    refine le_antisymm (by rw [b.span_eq]; exact le_top) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨x i,Submodule.subset_span (Set.mem_range_self _),hx i⟩
  exact (show c ∈ Submodule.map (IsScalarTower.toAlgHom k R (ResidueField R)).toLinearMap T from
    by rw [h];trivial)

lemma lifts_level {T : Submodule k R} (h : Lifts T) (W : Submodule k R) (m : ℕ) :
    (forms C W m).restrictScalars k ≤ LinearMap.range (levelMap C (W*T) m) := by
  intro z hz
  suffices hh : ∀ c : ResidueField R, c • z ∈ LinearMap.range (levelMap C (W*T) m) by
    simpa using hh 1
  change z ∈ forms C W m at hz
  induction hz using Submodule.span_induction with
  | zero => intro c; rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => intro c; rw [smul_add]; exact Submodule.add_mem _ (ha c) (hb c)
  | smul a x _ hx => intro c;rw [smul_smul];exact hx _
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    intro c
    obtain ⟨t,ht,rfl⟩ := h c
    let a : level k R m := ⟨y.val,y.property.2⟩
    let b : level k R 0 := ⟨t,by simp [level]⟩
    have hb : C.initial 0 b = MvPolynomial.C (residue R t) := by
      apply C.equiv.injective
      change C.equiv (C.equiv.symm _) = _
      erw [RingEquiv.apply_symm_apply,C.constants,degreeZeroRingHom_apply _ _ (by simp)]
    have he : y.val*t ∈ level k R (m+0) := Ideal.mul_mem_right _ _ y.property.2
    refine ⟨⟨_,Submodule.mul_mem_mul y.property.1 ht,he⟩,?_⟩
    rw [MvPolynomial.smul_eq_C_mul,← hb,mul_comm (C.initial 0 b)]
    exact C.mul m 0 a b he


private lemma rankLevel (W : Submodule k R) [Module.Finite k W] (n : ℕ) :
    finrank k (LinearMap.range (levelMap C W n)) + finrank k (W ⊓ level k R (n+1) : Submodule k R) =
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
  have : Module.Finite k U := Module.Finite.of_injective
    (Submodule.inclusion (show U ≤ W from inf_le_left)) (Submodule.inclusion_injective _)
  have h := φ.finrank_range_add_finrank_ker
  rw [hk,(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  exact h

variable [Module.Finite k (ResidueField R)] {T : Submodule k R}

lemma layer (W : Submodule k R) (hw : W.FG) (ht : T.FG) (hT : Lifts T) (n : ℕ) :
    ∃ A : Finset (Exponents d), (∀ a, a ∈ A ↔ hits C W a ∧ ∑ i, a i = n) ∧
      finrank k (LinearMap.range (levelMap C W n)) ≤ finrank k (ResidueField R) * A.card ∧
      finrank k (ResidueField R) * A.card ≤ finrank k (LinearMap.range (levelMap C (W*T) n)) := by
  have : Module.Finite k W := .of_fg hw
  have : Module.Finite k (W*T : Submodule k R) := .of_fg (hw.mul ht)
  have : Module.Finite k (W*T ⊓ level k R n : Submodule k R) := Module.Finite.of_injective
    (Submodule.inclusion (show W*T ⊓ level k R n ≤ W*T from inf_le_left))
      (Submodule.inclusion_injective _)
  have : Module.Finite k ((forms C W n).restrictScalars k) := Module.Finite.of_injective
    (Submodule.inclusion (lifts_level C hT W n)) (Submodule.inclusion_injective _)
  obtain ⟨A,hA,hc,hs⟩ := count (forms C W n) (r := n) (fun _ h => homogeneous C W n h)
  refine ⟨A,fun a => ?_,?_⟩
  · constructor
    · exact fun ha => ⟨⟨n,show a ∈ spectrum (forms C W n) from hA ▸ ha⟩,hs _ ha⟩
    rintro ⟨⟨m,x,hx,hx',rfl⟩,h⟩
    have he := sum_leading hx' (r := m) (homogeneous C W m hx)
    obtain rfl := he.symm.trans h
    change leading x ∈ (A : Set (Exponents d))
    rw [hA]
    exact ⟨_,hx,hx',rfl⟩
  rw [hc,Module.finrank_mul_finrank]
  have hle : LinearMap.range (levelMap C W n) ≤ (forms C W n).restrictScalars k :=
    fun _ h => Submodule.subset_span h
  exact ⟨Submodule.finrank_mono hle,Submodule.finrank_mono (lifts_level C hT W n)⟩

lemma truncated (W : Submodule k R) (hw : W.FG) (ht : T.FG) (hT : Lifts T) (b : ℕ) :
    ∃ A : Finset (Exponents d), (∀ a, a ∈ A ↔ hits C W a ∧ ∑ i, a i < b) ∧
      finrank k W ≤ finrank k (ResidueField R) * A.card +
        finrank k (W ⊓ level k R b : Submodule k R) ∧
      finrank k (ResidueField R) * A.card + finrank k (W*T ⊓ level k R b : Submodule k R) ≤
        finrank k (W*T : Submodule k R) := by
  have : Module.Finite k W := .of_fg hw
  have : Module.Finite k (W*T : Submodule k R) := .of_fg (hw.mul ht)
  induction b with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    have h : level k R 0 = ⊤ := by ext a; simp [level]
    rw [h,inf_top_eq,inf_top_eq,Finset.card_empty,mul_zero,zero_add,zero_add]
    exact ⟨le_rfl,le_rfl⟩
  | succ b ih =>
    obtain ⟨A,hA,hc,hc'⟩ := ih
    obtain ⟨B,hB,hd,hd'⟩ := layer C W hw ht hT b
    have hdis : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb =>
      ((hA _).mp ha).2.ne ((hB _).mp hb).2
    refine ⟨A ∪ B,fun a => ?_,?_⟩
    · rw [Finset.mem_union,hA,hB,← and_or_left,Nat.lt_succ_iff,le_iff_lt_or_eq]
    rw [Finset.card_union_of_disjoint hdis,mul_add,add_assoc,add_assoc]
    rw [← rankLevel C W b] at hc
    rw [← rankLevel C (W*T) b] at hc'
    exact ⟨hc.trans (Nat.add_le_add_left (Nat.add_le_add_right hd _) _),
      (Nat.add_le_add_left (Nat.add_le_add_right hd' _) _).trans hc'⟩

omit [Module.Finite k (ResidueField R)] in
private lemma separated [IsNoetherianRing R] (W : Submodule k R) [Module.Finite k W] :
    ∃ b : ℕ, W ⊓ level k R b = ⊥ := by
  let f : ℕ →o (Submodule k W)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((level k R n).comap W.subtype),
      fun _ _ h _ hx => Ideal.pow_le_pow_right h hx⟩
  obtain ⟨b,hb⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨b,bot_unique (fun x hx => ?_)⟩
  change x ∈ W ∧ _ at hx
  suffices h : x ∈ ⨅ i : ℕ, maximalIdeal R ^ i by
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at h
    exact h
  apply (Submodule.mem_iInf _).mpr
  intro i
  have hx' : (⟨x,hx.1⟩ : W) ∈ OrderDual.ofDual (f b) := hx.2
  rw [hb (b+i) (by omega)] at hx'
  exact Ideal.pow_le_pow_right (Nat.le_add_left i b) hx'

private lemma lift_component (k : Type u) [Field k] [Algebra k R] (m : ℕ) (x : gradedRing (maximalIdeal R)) :
    ∃ a : level k R m, C.initial m a = homogeneousComponent m (C.equiv.symm x) := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,map_add]⟩
  | of i y =>
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let z : level k R i := ⟨a.val,by simpa only [level,Submodule.restrictScalars_mem,ring_power_eq] using a.property⟩
    change ∃ b : level k R m, C.initial m b =
      homogeneousComponent m (C.equiv.symm (classOfPow (maximalIdeal R) i z))
    rw [homogeneousComponent_of_mem (C.homogeneous i z)]
    split
    · subst m
      exact ⟨z,rfl⟩
    exact ⟨0,map_zero _⟩

private lemma lift_vector (k : Type u) [Field k] [Algebra k R] (a : Vector d) :
    ∃ m : ℕ, ∃ z : level k R m, C.initial m z ≠ 0 ∧ leading (C.initial m z) = a := by
  let p : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  let u : Poly d (ResidueField R) := monomial p 1
  obtain ⟨z,hz⟩ := lift_component C k p.degree (C.equiv u)
  rw [RingEquiv.symm_apply_apply,homogeneousComponent_of_mem
    (isHomogeneous_monomial (1 : ResidueField R) (d := p) rfl),ite_eq_left rfl] at hz
  refine ⟨_,z,?_⟩
  rw [hz]
  refine ⟨mt monomial_eq_zero.mp one_ne_zero,?_⟩
  unfold leading
  rw [MonomialOrder.degree_monomial,ite_eq_right one_ne_zero]
  exact Finsupp.equivFunOnFinite.apply_symm_apply a

private lemma lift_box (k : Type u) [Field k] [Algebra k R] :
    ∃ T : Submodule k R, T.FG ∧ ∀ z : Vector d, (∀ i, z i ≤ 1) → hits C T z := by
  choose m w hw he using lift_vector C k
  let f : (Fin d → Fin 2) → R := fun a => (w (fun i => (a i).val)).val
  refine ⟨Submodule.span k (Set.range f),Submodule.fg_span (Set.finite_range f),?_⟩
  intro a ha
  refine ⟨m a,_,ofLevel C (w a) (Submodule.subset_span ?_),hw a,he a⟩
  exact ⟨fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩,rfl⟩


include C in
theorem localProduct [IsNoetherianRing R] : ProductBound k R d := by
  obtain ⟨T,ht,hT⟩ := lifts_exists (k := k) (R := R)
  obtain ⟨U,hu,hU⟩ := lift_box C k
  refine ⟨U*T,hu.mul ht,fun A B ha hb => ?_⟩
  have : Module.Finite k A := .of_fg ha
  have : Module.Finite k B := .of_fg hb
  obtain ⟨m,hm⟩ := separated A
  obtain ⟨n,hn⟩ := separated B
  obtain ⟨S,hS,hs,_⟩ := truncated C A ha ht hT m
  obtain ⟨V,hV,hv,_⟩ := truncated C B hb ht hT n
  obtain ⟨W,hW,_,hw⟩ := truncated C (A*B*U) ((ha.mul hb).mul hu) ht hT (m+n+d)
  rw [hm,finrank_bot,add_zero] at hs
  rw [hn,finrank_bot,add_zero] at hv
  have hi := discrete S V W (fun x hx y hy z hz => by
    obtain ⟨hx,hx'⟩ := (hS x).mp hx
    obtain ⟨hy,hy'⟩ := (hV y).mp hy
    refine (hW _).mpr ⟨hit_mul C (hit_mul C hx hy) (hU z hz),?_⟩
    have hle : ∑ i, z i ≤ d := (Finset.sum_le_sum (fun i _ => hz i)).trans (by simp)
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    omega)
  let e := finrank k (ResidueField R)
  rw [← mul_assoc]
  calc
    _ ≤ 4^d * (e*S.card) * (e*V.card) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hv
    _ = e^2 * (4^d * S.card * V.card) := by ring
    _ ≤ e^2 * W.card^2 := Nat.mul_le_mul_left _ hi
    _ = (e*W.card)^2 := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left ((Nat.le_add_right _ _).trans hw) _

end BCHM.NV.Increment.Local
end

/-! Apply the preceding estimate to the local ring at a closed regular point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.Increment
open Session1 Session1.Brunn
open BCHM.Bounded.Pivot
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}

private lemma at_point (hd : topologicalKrullDim X.S = n)
    (x : X.S) (hc : IsClosed ({x} : Set X.S)) (hr : IsRegularLocalRing (X.S.presheaf.stalk x)) :
    ProductBound k X.F n := by
  have := X.locallyFiniteType
  let R := X.S.presheaf.stalk x
  let g := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
  let : Algebra k R := (g ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : IsScalarTower k R X.F := IsScalarTower.of_algebraMap_eq fun c =>
    (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) (g c)).symm
  have : Module.Finite k (ResidueField R) := residueFinite X x hc
  have he : topologicalKrullDim (closure ({x} : Set X.S)) = 0 := by
    rw [hc.closure_eq]
    exact topologicalKrullDim_eq_zero_of_subsingleton
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec x,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X.S X.toSpec x,he,zero_add] at hd
  obtain ⟨C⟩ := Local.chart hd
  exact (Local.localProduct C).fractionRing

theorem residueProduct (hd : topologicalKrullDim X.S = n) : ProductBound k X.F n := by
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hreg := (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)
  obtain ⟨x,hr,hc⟩ := nonempty_inter_closedPoints (Z := AlgebraicGeometry.regularLocus X.S)
    ⟨genericPoint X.S,inferInstanceAs (IsRegularLocalRing X.F)⟩ hreg.isLocallyClosed
  exact at_point hd x hc hr

end BCHM.NV.Increment
end

/-! The curve test of Session 1, with the residue-weighted degree in
place of the geometric degree over an algebraically closed field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Fibre
open Session1 Session1.Loss Session1.Brunn
variable {k : Type u} [Field k] {X : Variety k} {r d : ℕ}
  {E : Fin r → Divisor X} {I : (Fin (d+1) → Divisor X) → ℝ}
  {a b t : ℝ} {C : Curve X}

def weight (C : Curve X) (D : Divisor X) : ℝ :=
  if h : ∃ B, Restricts C.f D B then weighted C.T h.choose else 0

lemma weight_eq (hx : IsNormal X.S) (C : Curve X) {D : Divisor X} {B : Divisor C.T}
    (h : Restricts C.f D B) : weight C D = weighted C.T B := by
  have he : ∃ B, Restricts C.f D B := ⟨_,h⟩
  rw [weight,dite_eq_left he]
  exact weightedUnique hx C he.choose_spec h

lemma weight_linear (hx : IsNormal X.S) (C : Curve X) (A B : Divisor X) (t : ℝ)
    (ha : RCartier A) (hb : RCartier B) : weight C (A + t • B) = weight C A + t * weight C B := by
  obtain ⟨U,hU⟩ := takeRes hx C.f ha
  obtain ⟨V,hV⟩ := takeRes hx C.f hb
  rw [weight_eq hx C (restrictLinear hU hV t),weight_eq hx C hU,weight_eq hx C hV,
    map_add,map_smul,smul_eq_mul]

lemma weight_zero (hx : IsNormal X.S) (C : Curve X) : weight C 0 = 0 := by
  rw [weight_eq hx C (cartierRes (restrict_zero C.f)),map_zero]

lemma weight_smul (hx : IsNormal X.S) (C : Curve X) {D : Divisor X} (hd : RCartier D)
    (t : ℝ) : weight C (t • D) = t * weight C D := by
  simpa only [zero_add,weight_zero hx] using weight_linear hx C 0 D t realZero hd

lemma weight_sum (hx : IsNormal X.S) (C : Curve X) {ι : Type*} (s : Finset ι) (D : ι → Divisor X)
    (hd : ∀ i, RCartier (D i)) : weight C (∑ i ∈ s,D i) = ∑ i ∈ s,weight C (D i) := by
  induction s using Finset.induction_on with
  | empty => simp [weight_zero hx]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simpa only [one_smul,one_mul,ih] using weight_linear hx C (D i) _ 1 (hd i) (realSum s D hd)

def weightedCost (I : (Fin (d+1) → Divisor X) → ℝ) (C : Curve X) (a b : ℝ)
    (D : Divisor X) (s : ℝ) :=
  diag I D / ((d+1).factorial:ℝ) - s^d * (a * weight C D + s*b)


lemma weightedCost_scale (hx : IsNormal X.S) (hi : Degree.LinearSlots I)
    {D : Divisor X} (hD : RCartier D) (u : ℝ) :
    weightedCost I C a b (u • D) (u*t) = u^(d+1) * weightedCost I C a b D t := by
  unfold weightedCost diag
  rw [hi.smul (fun _ => D) (fun _ => hD) u,weight_smul hx C hD,mul_pow,pow_succ]
  ring

lemma weightedCost_limit (hx : IsNormal X.S) (hi : Degree.LinearSlots I)
    (hE : ∀ i, RCartier (E i)) {x : Fin r → ℝ} (y : ℕ → Fin r → ℕ) (s : ℕ → ℕ)
    (hy : ∀ i, Tendsto (fun m => (y m i:ℝ)/m) atTop (𝓝 (x i)))
    (hs : Tendsto (fun m => (s m:ℝ)/m) atTop (𝓝 t)) :
    Tendsto (fun m => weightedCost I C a b (mix E (weights (y m))) (s m) / (m:ℝ)^(d+1))
      atTop (𝓝 (weightedCost I C a b (mix E x) t)) := by
  let z := fun m : ℕ => (m:ℝ)⁻¹ • weights (y m)
  have hz (i) : Tendsto (fun m => z m i) atTop (𝓝 (x i)) := by
    simpa only [z,Pi.smul_apply,weights,smul_eq_mul,div_eq_inv_mul] using hy i
  have hh : Tendsto (fun m => diag I (mix E (z m))) atTop (𝓝 (diag I (mix E x))) := by
    simpa only [diag,mix,zero_add] using Top.sum_tendsto hi realZero E hE x z hz
  have hdeg : Tendsto (fun m => weight C (mix E (z m))) atTop (𝓝 (weight C (mix E x))) := by
    have he (w : Fin r → ℝ) : weight C (mix E w) = ∑ i, w i * weight C (E i) := by
      unfold mix
      rw [weight_sum hx C _ _ (fun i => realSmul (hE i) _)]
      exact Finset.sum_congr rfl fun i _ => weight_smul hx C (hE i) _
    simp_rw [he]
    exact tendsto_finsetSum _ fun i _ => (hz i).mul_const _
  have hc := (hh.div_const ((d+1).factorial:ℝ)).sub ((hs.pow d).mul
    ((hdeg.const_mul a).add (hs.mul_const b)))
  refine hc.congr fun m => ?_
  change weightedCost I C a b (mix E (z m)) ((s m:ℝ)/m) = _
  unfold z
  rw [mix_scale,div_eq_inv_mul,weightedCost_scale hx hi (mix_real hE _),inv_pow,← div_eq_inv_mul]

def WeightedBound (E : Fin r → Divisor X) (c : Fin r → ℕ)
    (I : (Fin (d+1) → Divisor X) → ℝ) (C : Curve X) (a b : ℝ) : Prop :=
  ∀ (x y : Fin r → ℕ) (s t : ℕ), 0 < s → 0 < t →
    (∀ i, s*c i < x i) → (∀ i, t*c i < y i) →
    4^(d+1) * weightedCost I C a b (mix E (weights x)) s * weightedCost I C a b (mix E (weights y)) t ≤
      weightedCost I C a b (mix E (weights (x+y))) (s+t : ℕ) ^ 2

private lemma approx_weights {x : Fin r → ℝ} {s : ℝ} {c : Fin r → ℕ}
    (hs : 0 < s) (h : ∀ i, s*c i < x i) :
    ∃ (y : ℕ → Fin r → ℕ) (u : ℕ → ℕ),
      (∀ i, Tendsto (fun m => (y m i:ℝ)/m) atTop (𝓝 (x i))) ∧
      Tendsto (fun m => (u m:ℝ)/m) atTop (𝓝 s) ∧
      ∀ᶠ m in atTop, 0 < u m ∧ ∀ i, u m*c i < y m i := by
  let y := fun (m : ℕ) i => ⌈x i * m⌉₊
  let u := fun (m : ℕ) => ⌈s * m⌉₊
  have ht {w : ℝ} (hw : 0 ≤ w) : Tendsto (fun m : ℕ => (⌈w*m⌉₊:ℝ)/m) atTop (𝓝 w) :=
    (tendsto_nat_ceil_mul_div_atTop hw).comp tendsto_natCast_atTop_atTop
  have hy (i) := ht (show 0 ≤ x i from le_trans (by positivity) (h i).le)
  have hu := ht hs.le
  refine ⟨y,u,hy,hu,?_⟩
  have hh (i) := (hu.mul_const (c i:ℝ)).eventually_lt (hy i) (h i)
  filter_upwards [eventually_all.mpr hh,hu.eventually (lt_mem_nhds hs),
    eventually_gt_atTop 0] with m hm hu' hm'
  have hpos : (0:ℝ) < m := by positivity
  change 0 < (u m:ℝ) / m at hu'
  refine ⟨by exact_mod_cast (div_pos_iff_of_pos_right hpos).mp hu',fun i => ?_⟩
  have h' : (u m:ℝ) / m * c i < (y m i:ℝ) / m := hm i
  rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hpos] at h'
  exact_mod_cast h'

theorem WeightedBound.real {c : Fin r → ℕ} (h : WeightedBound E c I C a b)
    (hx : IsNormal X.S) (hi : Degree.LinearSlots I) (hE : ∀ i, RCartier (E i))
    {x y : Fin r → ℝ} {s : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h₁ : ∀ i, s*c i < x i) (h₂ : ∀ i, t*c i < y i) :
    4^(d+1) * weightedCost I C a b (mix E x) s * weightedCost I C a b (mix E y) t ≤
      weightedCost I C a b (mix E x + mix E y) (s+t) ^ 2 := by
  obtain ⟨X₁,S,hX₁,hS,hS'⟩ := approx_weights hs h₁
  obtain ⟨X₂,T,hX₂,hT,hT'⟩ := approx_weights ht h₂
  have hx' (i) : Tendsto (fun m => ((X₁ m i + X₂ m i : ℕ):ℝ)/m) atTop (𝓝 ((x+y) i)) := by
    simpa only [Pi.add_apply,Nat.cast_add,add_div] using (hX₁ i).add (hX₂ i)
  have hy' : Tendsto (fun m => ((S m + T m : ℕ):ℝ)/m) atTop (𝓝 (s+t)) := by
    simpa only [Nat.cast_add,add_div] using hS.add hT
  rw [← mix_add]
  apply le_of_tendsto_of_tendsto (((weightedCost_limit (C := C) (a := a) (b := b) hx hi hE X₁ S hX₁ hS).const_mul ((4:ℝ)^(d+1))).mul
    (weightedCost_limit (C := C) (a := a) (b := b) hx hi hE X₂ T hX₂ hT)) ((weightedCost_limit (C := C) (a := a) (b := b) hx hi hE (X₁+X₂) (S+T) hx' hy').pow 2)
  filter_upwards [hS',hT'] with m hm hm'
  rw [← mul_div_assoc ((4:ℝ)^(d+1)),div_mul_div_comm,div_pow,sq ((m:ℝ)^(d+1))]
  exact div_le_div_of_nonneg_right (h _ _ _ _ hm.1 hm'.1 hm.2 hm'.2) (by positivity)

end BCHM.NV.Increment.Fibre
end

/-! Passing from a midpoint inequality with imposed vanishing to the
strict equality case of the index inequality on one curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.Increment.Fibre
open Session1 Session1.Loss Session1.Brunn
variable {k : Type u} [Field k] {X : Variety k}
  {D H : Divisor X} {r n : ℕ} {E : Fin r → Divisor X}
  {I : (Fin (n+2) → Divisor X) → ℝ} {C : Curve X}
  {c : Fin r → ℕ} {a b : ℝ} {u v : Fin r → ℝ}

private lemma path_positive (hu : ∀ i, 0 < u i) (v : Fin r → ℝ) (c : Fin r → ℕ) (x : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝 0,
      0 < s*(1+t) ∧ ∀ i, (s*(1+t)) * c i < (u + (t*x) • v) i := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, s * c i < u i := by
    refine eventually_all.mpr fun i => ?_
    exact (ht.mul_const (c i:ℝ)).eventually (gt_mem_nhds (by simpa using hu i))
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs0
  have h := (ht.const_add 1).const_mul s
  rw [add_zero,mul_one] at h
  refine (h.eventually (lt_mem_nhds (show 0 < s from hs0))).and (eventually_all.mpr ?_)
  intro i
  have h' := ((ht.mul_const x).mul_const (v i)).const_add (u i)
  simp only [zero_mul,add_zero] at h'
  exact (h.mul_const (c i:ℝ)).eventually_lt h' (hs i)

theorem WeightedBound.detect_degree (h : WeightedBound E c I C a b) (ha : 0 < a)
    (hx : IsNormal X.S) (hi : Form I) (hE : ∀ i, RCartier (E i))
    (hu : ∀ i, 0 < u i) (he : mix E u = H) (he' : mix E v = D)
    (hp : 0 < diag I H) (ho : diag (fix I D) H = 0)
    (hq : diag (fix (fix I D) D) H = 0) :
    weight C D = 0 := by
  have hh : RCartier H := he ▸ mix_real hE u
  have hd : RCartier D := he' ▸ mix_real hE v
  obtain ⟨f,hf,hf'⟩ := hi.second hh hd
  rw [hq,mul_zero] at hf
  simp only [ho,mul_zero,add_zero] at hf'
  let N := ((n+2).factorial:ℝ)
  let F := fun y : ℝ => diag I (H+y • D) / N
  have hv : 0 < diag I H / N := div_pos hp (by unfold N; positivity)
  have hF (t : ℝ) : F t = diag I H / N + t^2 * (f t / N) := by
    unfold F
    rw [hf',add_div,mul_div_assoc]
  have hft := hf.div_const N
  rw [zero_div] at hft
  have hweightedCost (t s : ℝ) :
      perturbed (n+1) F (a * weight C H) (a * weight C D) b t s =
        weightedCost I C a b (H+t • D) s := by
    unfold perturbed weightedCost F N
    rw [weight_linear hx C _ _ t hh hd,mul_add a,mul_left_comm a t]
  apply (mul_eq_zero.mp (detect (a := a * weight C H) (b := a * weight C D) (c := b)
    (Nat.succ_pos n) hv hft hF ?_)).resolve_left ha.ne'
  intro x
  filter_upwards [path_positive hu v c x] with s hs
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0:ℝ))).neg
  filter_upwards [hs,hn.eventually hs] with t ht ht'
  have hmid := h.real hx hi.linear hE ht.1 ht'.1 ht.2 ht'.2
  have hsum : H+(t*x) • D+(H+ (-t*x) • D) = (2:ℝ) • H := by
    rw [neg_mul,neg_smul,add_add_add_comm,add_neg_cancel,add_zero,two_smul]
  rw [mix_add,mix_add,mix_scale,mix_scale,he,he',hsum,
    show s*(1+t)+s*(1+ -t) = 2*s by ring,weightedCost_scale hx hi.linear hh,
    mul_pow,← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_assoc] at hmid
  rw [hweightedCost,hweightedCost,hweightedCost,zero_smul,add_zero]
  exact le_of_mul_le_mul_left hmid (by positivity)

end BCHM.NV.Increment.Fibre
end

/-! From growth of a multigraded system and its restriction to a curve,
derive the midpoint inequality with a prescribed vanishing order. -/
@[expose] public noncomputable section
open AlgebraicGeometry Filter IsLocalRing
open scoped Pointwise Classical Topology
universe u
namespace BCHM.NV.Increment.Fibre
open Session1 Session1.Loss Session1.Brunn
variable {k R F K : Type u} [Field k] [CommRing R] [Field F] [Field K]
  [Algebra k R] [Algebra k F] [Algebra k K] {r d : ℕ} {X : Variety k}
  {E : Fin r → Divisor X} {I : (Fin (d+1) → Divisor X) → ℝ} {C : Curve X}
  {A : Fin r → Submodule k R} {p : R →ₐ[k] K} {f : R →ₐ[k] F}
  {q a b : ℝ} {c : Fin r → ℕ}

/-- Each positive multidegree provides sections, normalized by a local frame. -/
structure WeightedModel (p : R →ₐ[k] K) (f : R →ₐ[k] F) (A : Fin r → Submodule k R)
    (E : Fin r → Divisor X) (I : (Fin (d+1) → Divisor X) → ℝ) (C : Curve X) (q : ℝ) : Prop where
  fg : ∀ i, (A i).FG
  one : ∀ i, 1 ∈ A i
  real : ∀ i, RCartier (E i)
  localizes : ∀ x, (∀ i, 0 < x i) → Clears p (grid A x)
  fraction : ∀ x, (∀ i, 0 < x i) → Degree.Clears ((grid A x).map f.toLinearMap)
  ambient : ∀ x, (∀ i, 0 < x i) → Rate (d+1) (grid A x)
    (diag I (mix E (weights x)) / ((d+1).factorial:ℝ))
  restricted : ∀ x, (∀ i, 0 < x i) → Rate 1 ((grid A x).map p.toLinearMap)
    (q * weight C (mix E (weights x)))

lemma weighted_bound_of_rates (hf : Function.Injective f) (h : ProductBound k F (d+1))
    (p : R →ₐ[k] K) (A : Fin r → Submodule k R)
    (hr : ∀ x s, 0 < s → (∀ i, s*c i < x i) →
      (layer p A c x s).FG ∧ Degree.Clears ((layer p A c x s).map f.toLinearMap) ∧
      Rate (d+1) (layer p A c x s) (weightedCost I C a b (mix E (weights x)) s)) :
    WeightedBound E c I C a b := by
  intro x y s t hs ht hx hy
  obtain ⟨h₁,_,h₁'⟩ := hr x s hs hx
  obtain ⟨h₂,_,h₂'⟩ := hr y t ht hy
  obtain ⟨_,h₃,h₃'⟩ := hr (x+y) (s+t) (by omega) (fun i => by
    rw [Pi.add_apply,add_mul]; exact Nat.add_lt_add (hx i) (hy i))
  rw [← layer_mul p A hx hy] at h₃ h₃'
  rw [Submodule.map_mul] at h₃
  refine h.limit (h₁.map _) (h₂.map _) h₃ ((rate_map f hf _).mpr h₁')
    ((rate_map f hf _).mpr h₂') ?_
  rw [← Submodule.map_mul]
  exact (rate_map f hf _).mpr h₃'

variable [IsLocalRing R] [IsNoetherianRing R]

theorem WeightedModel.bound (hm : WeightedModel p f A E I C q)
    (hx : IsNormal X.S) (hf : Function.Injective f) (hr : ∀ x ∈ maximalIdeal R, p x = 0)
    (hd : ringKrullDim R = d) (hd' : 0 < d) (hq : 0 < q) (h : ProductBound k F (d+1)) :
    ∃ (c : Fin r → ℕ) (a b : ℝ), 0 < a ∧ WeightedBound E c I C a b := by
  have hne : ringKrullDim R ≠ 0 := hd ▸ (by positivity : (d : WithBot ℕ∞) ≠ 0)
  obtain ⟨c,hc,hc',hV,hk⟩ := pick f hf hne p hr A hm.fg hm.one
    (hm.localizes _ (fun _ => Nat.zero_lt_one)) (hm.fraction _ (fun _ => Nat.zero_lt_one))
  let W := grid A c
  let V := vanish p W
  have hV' : V.map f.toLinearMap ≠ ⊥ := by
    intro hz
    have hz' := Submodule.map_injective_of_injective (f := f.toLinearMap) hf
      (hz.trans (Submodule.map_bot _).symm)
    apply max_ne_bot hne
    rw [← hc']
    exact Submodule.span_eq_bot.mpr (fun z hz => (Submodule.mem_bot k).mp
      (hz' ▸ (show z ∈ V from hz)))
  have hw := grid_fg hm.fg c
  have hv : V ≤ W := inf_le_left
  obtain ⟨b,hb⟩ := rate_subspace f hf hw hv (hm.ambient c hc)
  obtain ⟨u,hu,hu'⟩ := colength_growth R hd
  let G := mix E (weights c)
  let w := diag I G / ((d+1).factorial:ℝ)
  refine ⟨c,u*q,w-b-u*q*weight C G,mul_pos hu hq,weighted_bound_of_rates hf h p A ?_⟩
  intro x s hs hxs
  let y := fun i => x i - s*c i
  have hy : ∀ i, 0 < y i := fun i => Nat.sub_pos_of_lt (hxs i)
  have he : x = y + (fun i => s*c i) :=
    funext fun i => (Nat.sub_add_cancel (hxs i).le).symm
  have hW : grid A x = grid A y * W^s := by
    rw [he,grid_add,grid_scale]
  have hG : mix E (weights x) = mix E (weights y) + (s:ℝ) • G := by
    rw [he,weights_add,mix_add,show weights (fun i => s*c i) = (s:ℝ) • weights c by
      ext i; simp [weights],mix_scale]
  refine ⟨(grid_fg hm.fg y).mul ((finite_of_le hw hv).pow s),?_,?_⟩
  · unfold layer
    rw [Submodule.map_mul,Submodule.map_pow]
    exact clears_product ((grid A y).map f.toLinearMap) (V.map f.toLinearMap) ⟨1,grid_one hm.one y,map_one f⟩ hV hV' hs
  have ht := hm.ambient x (fun i => (Nat.zero_le _).trans_lt (hxs i))
  rw [hW] at ht
  have hk' : ∀ᶠ j : ℕ in atTop, vanish p (grid A y ^ j) * W ≤ grid A y ^ j * V := by
    filter_upwards with j
    rw [← grid_scale]
    exact hk _
  have hl := volume_loss f hf p (grid_fg hm.fg y) (grid_one hm.one y)
    (hm.localizes y hy) hw hv (grid_one hm.one c) hc' hr hk' (hm.fraction c hc) hV
    (hm.restricted y hy) hu' (hm.ambient c hc) hb hs ht
  unfold weightedCost
  rw [show weight C (mix E (weights x)) = weight C (mix E (weights y)) + s*weight C G by
    rw [hG,weight_linear hx C _ _ _ (mix_real hm.real _) (mix_real hm.real _)]]
  convert hl using 1
  · rfl
  unfold w G
  rw [pow_succ]
  ring

end BCHM.NV.Increment.Fibre
end

/-! Strictness over a possibly imperfect ground field. Use the full
degree of a parametrization over its image, then the weighted degree of
the normalized curve for the first intersection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Module Stacks.HProjective
open scoped Classical Pointwise Topology
universe u
namespace BCHM.NV.Increment.Fibre
open Session1 Session1.Loss Session1.Degree Session1.Brunn
attribute [local instance] Variety.scalars stalkScalar residueScalar
variable {k : Type u} [Field k] {X : Variety k} {H D : Divisor X} {C : Curve X} {n : ℕ}

lemma curveRates (hx : IsNormal X.S)
    (ht : Algebra.trdeg k (X.S.residueField (imagePoint C)) = 1)
    (hf : letI := (residual C).toAlgebra
          Module.Finite (X.S.residueField (imagePoint C)) C.T.F) :
    ∃ q : ℝ, 0 < q ∧ ∀ H A, Framed (U := specBase k) X.toSpec (imagePoint C) H A →
      Rate 1 (A.map (reduce X (imagePoint C)).toLinearMap) (q * weight C H) := by
  let := (residual C).toAlgebra
  have := residual_tower C
  have : Module.Finite (X.S.residueField (imagePoint C)) C.T.F := hf
  obtain ⟨J⟩ := formOfDim (n := 1) C.normal C.proper (by simpa using C.dim)
  let d := finrank (X.S.residueField (imagePoint C)) C.T.F
  have hd : (0:ℝ) < d := by exact_mod_cast (finrank_pos : 0 < d)
  refine ⟨(d:ℝ)⁻¹,inv_pos.mpr hd,fun H A ha => ?_⟩
  obtain ⟨G,hG⟩ := restrictCartier_exists hx C.f ha.ample.1
  obtain ⟨c,hc,hc'⟩ := ha.restrict hx hG
  obtain ⟨v,hv⟩ := curve_rate (ha.fg.map (reduce X (imagePoint C)).toLinearMap) ht.le
  have hh := curve_slope C.normal C.proper (specIso k) (overSpec C.T C.proper) C.dim
    (normalized C.normal C.proper J) (ha.fg.map _) ha.clears_residue hv hc hc'
  have h₁ : J.value (fun _ => G) = weighted C.T G := by
    have h := value_one_dim C.normal C.proper J (realCartier hG.2.1) (fun _ => G)
    rw [show (Fin.cons G (fun _ : Fin 0 => G) : Fin 1 → Divisor C.T) = fun _ => G by
      funext i; cases i using Fin.cases <;> simp] at h
    exact h
  rw [h₁] at hh
  rw [weight_eq hx C (cartierRes hG),hh,inv_mul_cancel_left₀ hd.ne']
  exact hv

theorem weightedIndexCore (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hpos : 0 < diag I.value H)
    (hdir : ∀ C : Curve X, ∃ (r : ℕ) (E : Fin (r+1) → Divisor X) (u v : Fin (r+1) → ℝ),
      (∀ i, ∃ A, Framed (U := specBase k) X.toSpec (imagePoint C) (E i) A) ∧
      (∀ i, 0 < u i) ∧ mix E u = H ∧ mix E v = D) (hd : RCartier D)
    (ho : q I D H = 0) (hq : I.pair H D D = 0) : FieldTrivial D := by
  refine ⟨hd,fun C => ?_⟩
  obtain ⟨T,hT⟩ := takeRes hx C.f hd
  refine ⟨T,hT,?_⟩
  change weighted C.T T = 0
  rw [← weight_eq hx C hT]
  let y := imagePoint C
  obtain ⟨ht,hf,hdim⟩ := local_dim (d := n+1) I.dimension C
  obtain ⟨q,hq',hr⟩ := curveRates (C := C) hx ht hf
  have hπ := overSpec X hp
  have hu := specIso k
  have hi := normalized hx hp I
  obtain ⟨r,E,u,v,he,hu',hU,hV⟩ := hdir C
  choose A hA using he
  have hm : WeightedModel (reduce X y) (incl X y) A E I.value C q :=
    ⟨fun i => (hA i).fg,fun i => (hA i).one,fun i => realCartier (hA i).ample.1,
      fun z hz => (framed_grid hA z hz).localizes,
      fun z hz => (framed_grid hA z hz).fraction,
      fun z hz => (framed_grid hA z hz).ambient hx hp hu hπ I.dimension hi,
      fun z hz => hr _ _ (framed_grid hA z hz)⟩
  obtain ⟨c,a,b,ha,hb⟩ := hm.bound hx (FaithfulSMul.algebraMap_injective _ X.S.functionField)
    (fun z hz => (IsLocalRing.residue_eq_zero_iff z).mpr hz) hdim (Nat.succ_pos _) hq'
    (residueProduct I.dimension)
  exact hb.detect_degree ha hx ⟨hi.linear,hi.symmetric⟩ hm.real hu' hU hV hpos ho hq

theorem weightedIndex (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+2)) (hh : PolarizedBy H) (hd : RCartier D)
    (ho : q I D H = 0) (hq : I.pair H D D = 0) : FieldTrivial D := by
  have hπ := overSpec X hp
  have hu := specIso k
  have hi := normalized hx hp I
  refine weightedIndexCore hx hp I ?_ (fun C => ample_direction hx hu hh hd
    (fun H => ∃ A, Framed (U := specBase k) X.toSpec (imagePoint C) H A)
    (fun _ => framed_multiple hx hu hπ (imagePoint C))) hd ho hq
  unfold diag
  rw [hi.diagonal _ hh]
  exact mul_pos (by positivity) (volume_spec hx hu hπ I.dimension hh).1

lemma finiteOfSameDimension {Y : Variety k} (I : IntersectionForm X n) (J : IntersectionForm Y n)
    (f : Y.S ⟶ X.S) (hk : f ≫ X.toSpec = Y.toSpec)
    (e : X.F →+* Y.F) (he : Degree.Compatible f e) :
    letI := e.toAlgebra
    Module.Finite X.F Y.F := by
  let := e.toAlgebra
  have : IsScalarTower k X.F Y.F := IsScalarTower.of_algebraMap_eq
    (fun x => (he.scalars hk x).symm)
  have h := dimension_trdeg J.dimension
  rw [← trdeg_add_eq k X.F (A := Y.F),dimension_trdeg I.dimension] at h
  have hz : Algebra.trdeg X.F Y.F = 0 := by
    by_contra hn
    have hl := (add_le_add_right (Cardinal.one_le_iff_ne_zero.mpr hn)
      (n:Cardinal.{u})).trans h.le
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hl)
  have := trdeg_eq_zero_iff.mp hz
  have := Y.genericDimension.1
  have := Algebra.EssFiniteType.of_comp k X.F Y.F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

lemma genericHom {Y : Variety k} {f : Y.S ⟶ X.S} (hf : f (genericPoint Y.S) = genericPoint X.S) :
    ∃ e : X.F →+* Y.F, Degree.Compatible f e := by
  let h := specializes_of_eq hf
  let e := X.S.presheaf.stalkSpecializes h ≫ f.stalkMap (genericPoint Y.S)
  refine ⟨e.hom,?_⟩
  unfold Degree.Compatible
  change _ = Spec.map e ≫ _
  unfold e
  rw [Spec.map_comp,Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk,Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- On a normal variety only real Cartier test classes are needed.
In positive codimension the tests are the ample diagonal and the
mixed product containing one further copy of the given divisor. -/
lemma mixedDetectCartier (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (hd : RCartier D)
    (h : ∀ A : Fin n → Divisor X, (∀ i, RCartier (A i)) →
      I.value (Fin.cons D A) = 0) : FieldTrivial D := by
  cases n with
  | zero =>
    refine ⟨hd,fun C => ?_⟩
    have hgen : C.f (genericPoint C.T.S) = genericPoint X.S := by
      let C' := Dimension.CurveTheory.asCurve hp (by simpa using I.dimension) hx
      exact curve_generic C' C
    obtain ⟨E,hE⟩ := takeRes hx C.f hd
    refine ⟨E,hE,?_⟩
    obtain ⟨J⟩ := formOfDim (n := 1) C.normal C.proper (by simpa using C.dim)
    obtain ⟨e,he⟩ := genericHom hgen
    have hf := finiteOfSameDimension I J C.f C.overK e he
    have hw := Increment.projection hx C.normal hp C.proper I J C.f C.overK e he hf
      (Fin.cons D (fun _ => D)) (Fin.cons E (fun _ => E)) (by simp [Fin.forall_fin_succ,hE])
    rw [value_one_dim C.normal C.proper J (realRes hE).2,h _ (fun _ => hd),mul_zero] at hw
    exact hw
  | succ m =>
    obtain ⟨H,hH⟩ := polarizedExists hx hp
    have hr := realCartier hH.1
    exact weightedIndex hx hp I hH hd (h _ (fun _ => hr))
      (h (Fin.cons D (fun _ => H)) (by simp [Fin.forall_fin_succ,hd,hr]))

lemma mixedDetect (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (n+1)) (hd : RCartier D)
    (h : ∀ A : Fin n → Divisor X, I.value (Fin.cons D A) = 0) : FieldTrivial D :=
  mixedDetectCartier hx hp I hd fun A _ => h A

lemma correction (hx : Regular X) (hp : IsHProjective X.toSpec)
    {V : Variety k} (hv : Regular V) (hq : IsHProjective V.toSpec)
    {g : X.S ⟶ V.S} {P L R : Divisor X} {B C : Divisor V} {r : ℕ}
    (hh : RCartier H) (hb : FibreAverage g r P H B)
    (hl : Restricts g (B+C) L) (he : FieldTrivial (P-(L+R)))
    (hr : ∀ F ∈ R.support, 2 ≤ Order.coheight (g F.val)) : FieldTrivial C := by
  rcases correctionTests hx hp hv hh hb hl he hr with h|⟨m,J,h⟩
  · rw [h]
    exact ⟨realZero,fun C => ⟨0,cartierRes (restrict_zero C.f),by simp⟩⟩
  exact mixedDetect (normalOfRegular hv) hq J (regularReal hv _) h

end BCHM.NV.Increment.Fibre
end
