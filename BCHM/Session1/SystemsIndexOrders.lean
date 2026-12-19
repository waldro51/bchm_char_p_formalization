module

public import BCHM.Session1.BoundedPivot
public import BCHM.Session1.BrunnField
import BCHM.Session1.Brunn
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Ring
/-! Initial forms at a regular point of arbitrary residue degree.
We first take the span of each layer over the residue field and
then compensate for this extension by multiplying with lifts of
a residue basis. -/
@[expose] public noncomputable section
open AssociatedGraded IsLocalRing Module
open scoped Classical Pointwise
universe u
namespace BCHM.Bounded.Index.Orders
open Pivot
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] {d : ℕ}
structure Chart (R : Type u) [CommRing R] [IsLocalRing R] (d : ℕ) where
  equiv : Poly d (ResidueField R) ≃+* gradedRing (maximalIdeal R)
  constants : ∀ c : R, equiv (MvPolynomial.C (residue R c)) = degreeZeroRingHom (maximalIdeal R) c
  homogeneous : ∀ n (a : ↥(maximalIdeal R ^ n)),
    (equiv.symm (classOfPow (maximalIdeal R) n a)).IsHomogeneous n

set_option maxHeartbeats 800000 in
theorem chart [IsRegularLocalRing R] (hd : ringKrullDim R = d)
    : Nonempty (Chart R d) := by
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
  let e₂ := IsRegularLocalRing.gradedRingEquivMvPolynomial x hx hm hv
  refine ⟨e₂,fun c => ?_,fun n a => ?_⟩
  · change polyGradedHom m (fun i : Fin x.length => x[i]) hv (MvPolynomial.C (residue R c)) = _
    erw [polyGradedHom,MvPolynomial.eval₂Hom_C]
    rfl
  · obtain ⟨f,hf,he⟩ :=
      ((IsRegularLocalRing.gradedRing_maximalIdeal_isPolynomialAlgebra x hx hm hv).2 n
        (classOfPow m n a)).mp (of_mem_grading m _)
    have he' : e₂ f = classOfPow m n a := he
    erw [← he',RingEquiv.symm_apply_apply]
    exact hf
variable (C : Chart R d)

def Chart.initial (k : Type u) [Field k] [Algebra k R] (n : ℕ) :
    level k R n →ₗ[k] Poly d (ResidueField R) where
  toFun a := C.equiv.symm (classOfPow (maximalIdeal R) n a)
  map_add' x y := by erw [map_add,map_add]
  map_smul' c a := by
    change C.equiv.symm (classOfPow (maximalIdeal R) n (c • a)) =
      c • C.equiv.symm (classOfPow (maximalIdeal R) n a)
    apply C.equiv.injective
    rw [← IsScalarTower.algebraMap_smul (ResidueField R) c (C.equiv.symm _)]
    erw [RingEquiv.apply_symm_apply,MvPolynomial.smul_eq_C_mul,map_mul]
    change _ = C.equiv (MvPolynomial.C (residue R (algebraMap k R c))) * _
    erw [C.constants,
      RingEquiv.apply_symm_apply,degreeZeroRingHom_apply _ _ (by simp),← classOfPow_mul]
    exact classOfPow_congr _ (by simp) (Algebra.smul_def c a.val)

theorem Chart.zero (n : ℕ) (a : level k R n) :
    C.initial k n a = 0 ↔ a.val ∈ level k R (n+1) := by
  change C.equiv.symm (classOfPow _ _ a) = 0 ↔ _
  erw [map_eq_zero_iff _ C.equiv.symm.injective,class_zero]
  rfl

theorem Chart.mul (n m : ℕ) (a : level k R n) (b : level k R m)
    (h : a.val*b.val ∈ level k R (n+m)) :
    C.initial k (n+m) ⟨a.val*b.val,h⟩ = C.initial k n a * C.initial k m b := by
  change C.equiv.symm (classOfPow _ _ _) = C.equiv.symm _ * C.equiv.symm _
  erw [← map_mul,← classOfPow_mul]
  rfl

def layer (W : Submodule k R) (m : ℕ) : Submodule k (Poly d (ResidueField R)) :=
  LinearMap.range ((C.initial k m).comp
    (Submodule.inclusion (show W ⊓ level k R m ≤ level k R m from inf_le_right)))

lemma layer_iff {W : Submodule k R} {m : ℕ} {f : Poly d (ResidueField R)} :
    f ∈ layer C W m ↔ ∃ z : level k R m, z.val ∈ W ∧ C.initial k m z = f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x.val,x.property.2⟩,x.property.1,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨⟨z.val,hz,z.property⟩,rfl⟩

lemma layer_rank (W : Submodule k R) [Module.Finite k W] (n : ℕ) :
    (layer C W n).FG ∧ finrank k (layer C W n) +
        finrank k (W ⊓ level k R (n+1) : Submodule k R) =
        finrank k (W ⊓ level k R n : Submodule k R) := by
  let U := W ⊓ level k R n
  let U' := W ⊓ level k R (n+1)
  have hle : U' ≤ U :=
    inf_le_inf_left _ (show level k R (n+1) ≤ level k R n from
      fun _ h => Ideal.pow_le_pow_right (Nat.le_succ _) h)
  let φ := (C.initial k n).comp (Submodule.inclusion (show U ≤ level k R n from inf_le_right))
  have hk : LinearMap.ker φ = U'.comap U.subtype := by
    ext a
    have h : φ a = 0 ↔ a.val ∈ level k R (n+1) := C.zero _ _
    exact ⟨fun ha => ⟨a.property.1,h.mp ha⟩,fun ha => h.mpr ha.2⟩
  have : Module.Finite k U := Module.Finite.of_injective
      (Submodule.inclusion (show U ≤ W from inf_le_left)) (Submodule.inclusion_injective _)
  have h := φ.finrank_range_add_finrank_ker
  rw [hk,(Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  exact ⟨Module.Finite.iff_fg.mp (inferInstance : Module.Finite k (LinearMap.range φ)), h⟩

def extended (W : Submodule k R) (n : ℕ) : Submodule (ResidueField R) (Poly d (ResidueField R)) :=
  Submodule.span (ResidueField R) (layer C W n : Set _)

lemma homogeneous {W : Submodule k R} {m : ℕ} {f : Poly d (ResidueField R)}
    (hf : f ∈ extended C W m) : f.IsHomogeneous m := by
  apply (show extended C W m ≤ MvPolynomial.homogeneousSubmodule (Fin d) (ResidueField R) m
    from Submodule.span_le.mpr ?_) hf
  intro z hz
  obtain ⟨a,_,rfl⟩ := (layer_iff C).mp hz
  exact C.homogeneous m a

def Surjects (k R : Type u) [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    (H : Submodule k R) : Prop := ∀ c : ResidueField R, ∃ t ∈ H, residue R t = c

lemma lifts [Module.Finite k (ResidueField R)] :
    ∃ H : Submodule k R, H.FG ∧ Surjects k R H := by
  let π : R →ₐ[k] ResidueField R := { residue R with commutes' := fun c => rfl }
  obtain ⟨f,hf⟩ := π.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr residue_surjective)
  refine ⟨f.range,Module.Finite.iff_fg.mp inferInstance,fun c => ⟨f c,⟨c,rfl⟩,?_⟩⟩
  exact LinearMap.congr_fun hf c

lemma lift_smul {m : ℕ} (z : level k R m) (t : R) (h : z.val * t ∈ level k R m) :
    C.initial k m ⟨z.val*t,h⟩ = residue R t • C.initial k m z := by
  change C.equiv.symm (classOfPow _ _ _) = residue R t • C.equiv.symm _
  apply C.equiv.injective
  erw [RingEquiv.apply_symm_apply,MvPolynomial.smul_eq_C_mul,map_mul,C.constants,
    RingEquiv.apply_symm_apply,degreeZeroRingHom_apply _ _ (by simp),← classOfPow_mul]
  exact classOfPow_congr _ (by simp) (mul_comm z.val t)

lemma saturated {H W : Submodule k R} (hh : Surjects k R H) (m : ℕ) :
    (extended C W m).restrictScalars k ≤ layer C (W * H) m := by
  intro f hf
  change f ∈ extended C W m at hf
  suffices h : ∀ c : ResidueField R, c • f ∈ layer C (W * H) m by simpa using h 1
  induction hf using Submodule.span_induction with
  | zero => intro c; simp
  | add f g _ _ hf hg =>
    intro c
    rw [smul_add]
    exact add_mem (hf c) (hg c)
  | smul c f _ hf =>
    intro b
    rw [smul_smul]
    exact hf _
  | mem f hf =>
    intro c
    obtain ⟨t,ht,rfl⟩ := hh c
    obtain ⟨z,hz,rfl⟩ := (layer_iff C).mp hf
    have h : z.val * t ∈ level k R m := Ideal.mul_mem_right t _ z.property
    exact (layer_iff C).mpr ⟨⟨_,h⟩,Submodule.mul_mem_mul hz ht,lift_smul C z t h⟩

lemma sandwich [Module.Finite k (ResidueField R)] {H W : Submodule k R}
    (hh : Surjects k R H) (hH : H.FG) (hW : W.FG) (m : ℕ) :
    finrank k (layer C W m) ≤ finrank k (ResidueField R) * finrank (ResidueField R) (extended C W m) ∧
    finrank k (ResidueField R) * finrank (ResidueField R) (extended C W m) ≤
      finrank k (layer C (W*H) m) := by
  have := Module.Finite.of_fg hW
  have := Module.Finite.of_fg (hW.mul hH)
  have : Module.Finite (ResidueField R) (extended C W m) :=
    Module.Finite.of_fg (layer_rank C W m).1.span
  have := Module.Finite.of_fg (layer_rank C (W*H) m).1
  have : IsScalarTower k (ResidueField R) (extended C W m) :=
    ⟨fun x y z => Subtype.ext (smul_assoc x y z.val)⟩
  have : Module.Finite k ((extended C W m).restrictScalars k) :=
    Module.Finite.of_injective (Submodule.inclusion (saturated C (W := W) hh m))
      (Submodule.inclusion_injective _)
  rw [finrank_mul_finrank]
  have h : layer C W m ≤ (extended C W m).restrictScalars k := fun _ h =>
    Submodule.subset_span h
  exact ⟨Submodule.finrank_mono h,Submodule.finrank_mono (saturated C hh m)⟩

def records (W : Submodule k R) (a : Exponents d) : Prop :=
  ∃ m, a ∈ Pivot.spectrum (extended C W m)

variable [Module.Finite k (ResidueField R)]

lemma record_layer {W : Submodule k R} (hW : W.FG)
    {H : Submodule k R} (hh : Surjects k R H) (hH : H.FG) (m : ℕ) :
    ∃ A : Finset (Exponents d), (∀ a, a ∈ A ↔ records C W a ∧ ∑ i, a i = m) ∧
      finrank k (layer C W m) ≤ finrank k (ResidueField R) * A.card ∧
      finrank k (ResidueField R) * A.card ≤ finrank k (layer C (W*H) m) := by
  obtain ⟨A,hA,hc,hs⟩ := Pivot.count (extended C W m) (r := m)
    (fun _ h => homogeneous C h)
  refine ⟨A,fun a => ?_,by rw [hc];exact sandwich C hh hH hW m⟩
  constructor
  · intro ha
    exact ⟨⟨m,hA ▸ ha⟩,hs a ha⟩
  rintro ⟨⟨l,f,hf,hf',rfl⟩,he⟩
  obtain rfl := (Pivot.sum_leading hf' (homogeneous C hf)).symm.trans he
  change leading f ∈ (A : Set _)
  rw [hA]
  exact ⟨f,hf,hf',rfl⟩

lemma record_truncated {W : Submodule k R} (hW : W.FG)
    {H : Submodule k R} (hh : Surjects k R H) (hH : H.FG) (b : ℕ) :
    ∃ A : Finset (Exponents d), (∀ a, a ∈ A ↔ records C W a ∧ ∑ i, a i < b) ∧
      finrank k W ≤ finrank k (ResidueField R) * A.card +
        finrank k (W ⊓ level k R b : Submodule k R) ∧
      finrank k (ResidueField R) * A.card +
        finrank k (W*H ⊓ level k R b : Submodule k R) ≤ finrank k (W*H : Submodule k R) := by
  have := Module.Finite.of_fg hW
  have := Module.Finite.of_fg (hW.mul hH)
  induction b with
  | zero =>
    have h : level k R 0 = ⊤ := by ext a; simp [level]
    exact ⟨∅,by simp,by rw [h,inf_top_eq,inf_top_eq]; simp⟩
  | succ b ih =>
    obtain ⟨A,hA,hc,hc'⟩ := ih
    obtain ⟨B,hB,hd,hd'⟩ := record_layer C hW hh hH b
    have hdis : Disjoint A B := Finset.disjoint_left.mpr fun a ha hb =>
      ((hA _).mp ha).2.ne ((hB _).mp hb).2
    refine ⟨A ∪ B,fun a => ?_,?_⟩
    · rw [Finset.mem_union,hA,hB,← and_or_left,Nat.lt_succ_iff,le_iff_lt_or_eq]
    rw [Finset.card_union_of_disjoint hdis,mul_add]
    have h₁ := (layer_rank C W b).2
    have h₂ := (layer_rank C (W*H) b).2
    omega

def hits (W : Submodule k R) (a : Exponents d) : Prop :=
  ∃ (n : ℕ) (z : level k R n), z.val ∈ W ∧ C.initial k n z ≠ 0 ∧ leading (C.initial k n z) = a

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


lemma records_hit {W H : Submodule k R} (hh : Surjects k R H) {a : Exponents d}
    (h : records C W a) : hits C (W*H) a := by
  obtain ⟨m,f,hf,hf',rfl⟩ := h
  have hs : f ∈ layer C (W*H) m := saturated C hh m hf
  obtain ⟨z,hz,rfl⟩ := (layer_iff C).mp hs
  exact ⟨m,z,hz,hf',rfl⟩

lemma hit_records {W : Submodule k R} {a : Exponents d} (h : hits C W a) :
    records C W a := by
  obtain ⟨m,z,hz,hz',rfl⟩ := h
  exact ⟨m,_,Submodule.subset_span ((layer_iff C).mpr ⟨z,hz,rfl⟩),hz',rfl⟩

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


lemma counts [IsNoetherianRing R] {W H : Submodule k R} (hW : W.FG)
    (hh : Surjects k R H) (hH : H.FG) :
    ∃ A : Finset (Exponents d), (∀ a, a ∈ A ↔ records C W a) ∧
      finrank k W ≤ finrank k (ResidueField R) * A.card ∧
      finrank k (ResidueField R) * A.card ≤ finrank k (W*H : Submodule k R) := by
  have := Module.Finite.of_fg hW
  have := Module.Finite.of_fg (hW.mul hH)
  obtain ⟨b,hb⟩ := separated W
  obtain ⟨c,hc⟩ := separated (W*H)
  obtain ⟨A,ha,h₁,h₂⟩ := record_truncated C hW hh hH (b+c)
  have hs : W ⊓ level k R (b+c) = ⊥ := bot_unique (le_trans
    (inf_le_inf_left W (show level k R (b+c) ≤ level k R b from
      fun _ h => Ideal.pow_le_pow_right (Nat.le_add_right b c) h)) hb.le)
  rw [hs,finrank_bot,add_zero] at h₁
  refine ⟨A,fun a => ?_,h₁,(Nat.le_add_right _ _).trans h₂⟩
  rw [ha]
  apply and_iff_left_of_imp
  intro h
  obtain ⟨m,z,hz,hz',rfl⟩ := records_hit C hh h
  rw [sum_leading hz' (C.homogeneous m z)]
  by_contra! hle
  have hz0 : z.val ∈ W*H ⊓ level k R c := ⟨hz,Ideal.pow_le_pow_right
    ((Nat.le_add_left c b).trans hle) z.property⟩
  rw [hc,Submodule.mem_bot] at hz0
  exact hz' (by rw [show z = 0 from Subtype.ext hz0,map_zero])

open MvPolynomial hiding C
private lemma lift_component (m : ℕ) (x : gradedRing (maximalIdeal R)) :
    ∃ a : level k R m, C.initial k m a = homogeneousComponent m (C.equiv.symm x) := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,map_add]⟩
  | of i y =>
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    let z : level k R i := ⟨a.val,by simpa only [level,Submodule.restrictScalars_mem,ring_power_eq] using a.property⟩
    change ∃ b : level k R m, C.initial k m b =
      homogeneousComponent m (C.equiv.symm (classOfPow (maximalIdeal R) i z))
    rw [homogeneousComponent_of_mem (C.homogeneous i z)]
    split
    · subst m
      exact ⟨z,rfl⟩
    exact ⟨0,map_zero _⟩

private lemma lift_vector (a : Exponents d) :
    ∃ m : ℕ, ∃ z : level k R m, C.initial k m z ≠ 0 ∧ leading (C.initial k m z) = a := by
  let p : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  let u : Poly d (ResidueField R) := MvPolynomial.monomial p 1
  obtain ⟨z,hz⟩ := lift_component (k := k) C p.degree (C.equiv u)
  rw [RingEquiv.symm_apply_apply,homogeneousComponent_of_mem
    (isHomogeneous_monomial (1 : ResidueField R) (d := p) rfl),ite_eq_left rfl] at hz
  refine ⟨_,z,?_⟩
  rw [hz]
  refine ⟨mt monomial_eq_zero.mp one_ne_zero,?_⟩
  unfold leading
  rw [MonomialOrder.degree_monomial,ite_eq_right one_ne_zero]
  exact Finsupp.equivFunOnFinite.apply_symm_apply a

private lemma lift_box :
    ∃ T : Submodule k R, T.FG ∧ ∀ z : Exponents d, (∀ i, z i ≤ 1) → hits C T z := by
  choose m w hw he using lift_vector (k := k) C
  let f : (Fin d → Fin 2) → R := fun a => (w (fun i => (a i).val)).val
  refine ⟨Submodule.span k (Set.range f),Submodule.fg_span (Set.finite_range f),?_⟩
  intro a ha
  refine ⟨m a,w a,Submodule.subset_span ?_,hw a,he a⟩
  exact ⟨fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩,rfl⟩



include C in
theorem local_product [IsNoetherianRing R] : Session1.Brunn.ProductBound k R d := by
  obtain ⟨T,ht,hT⟩ := lift_box (k := k) C
  obtain ⟨H,hH,hh⟩ := lifts (k := k) (R := R)
  refine ⟨H*H*T*H,((hH.mul hH).mul ht).mul hH,fun A B ha hb => ?_⟩
  obtain ⟨S,hs,hs',_⟩ := counts C ha hh hH
  obtain ⟨V,hv,hv',_⟩ := counts C hb hh hH
  obtain ⟨W,hw,_,hw'⟩ := counts C (((ha.mul hH).mul (hb.mul hH)).mul ht) hh hH
  have h := Session1.Brunn.discrete S V W (fun x hx y hy z hz => (hw _).mpr
    (hit_records C (hits.mul C (hits.mul C (records_hit C hh ((hs x).mp hx))
      (records_hit C hh ((hv y).mp hy))) (hT z hz))))
  let r := finrank k (ResidueField R)
  rw [show A*B*(H*H*T*H) = A*H*(B*H)*T*H by ac_rfl]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs') hv').trans ?_
  change 4^d * (r * S.card) * (r * V.card) ≤ _
  rw [show 4^d * (r*S.card) * (r*V.card) = r^2 * (4^d*S.card*V.card) by ring]
  exact (Nat.mul_le_mul_left _ h).trans (by rw [← mul_pow];exact Nat.pow_le_pow_left hw' _)

end BCHM.Bounded.Index.Orders
end
