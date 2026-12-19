module

public import BCHM.Session3.ValPencilGraph
public import BCHM.Types.Valuations
import all BCHM.Session3.Crossings
import BCHM.Session4.ExDimension
import BCHM.Session1.Restriction
import StacksFrontier.RingTheory.RegularLocalRing.RegularParameterFactorization
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Simple crossings on the torus of the normalized pencil

A primitive completion gives two rational functions upstairs, one
a unit and the other cutting out the exceptional prime. The ample
graph argument identifies the local ring with the regular quotient
of the ambient two-variable polynomial ring. All the other crossing
parameters survive in this quotient. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session3.PencilRing
open Comparison Graphs
variable {k : Type u} [Field k] {X Y : Variety k}

lemma parameterEquation (hx : IsNormal X.S) (x : X.S) [IsRegularLocalRing (X.S.presheaf.stalk x)]
    {xs : List (X.S.presheaf.stalk x)} (hs : Parameters xs)
    (P : Prime X) (hp : P.val ⤳ x) {t : X.S.presheaf.stalk x} (ht : t ∈ xs)
    (ho : ord P (germ X x t) = 1) : LocalEquation P.divisor x (germ X x t) := by
  let R := X.S.presheaf.stalk x
  have hlen : xs.length = (maximalIdeal R).spanFinrank := by
    exact_mod_cast hs.2.symm.trans (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  have hprime := IsRegularLocalRing.prime_of_mem_of_ofList_eq_maximalIdeal hs.1 hlen ht
  have := primeStalkDVR hx P
  let u := X.S.presheaf.stalkSpecializes hp t
  have he : ord P (algebraMap _ X.S.functionField u) = 1 := by
    rw [compatibleGerm P hp]
    exact ho
  have hu : u ≠ 0 := by
    intro h
    rw [h,map_zero,ord,Scheme.ord_zero] at he
    exact zero_ne_one he
  have hm : u ∈ maximalIdeal _ := (Scheme.mem_maximalIdeal_iff_one_le_ord hu).mpr he.ge
  obtain ⟨V,hV,hxV,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.S.affineOpens := ⟨V,hV⟩
  apply equationOfPrimeStalk finiteOrderSupport hx U hxV P t hprime.ne_zero
  rw [closureIdealInStalk U hxV hp]
  let q := (maximalIdeal (X.S.presheaf.stalk P.val)).comap (X.S.presheaf.stalkSpecializes hp).hom
  have hq : q.height = 1 := heightOneIdeal P hp
  exact (Ideal.eq_span_singleton_of_height_eq_one hq hm hprime).symm

lemma sncOfParameters (hx : IsNormal X.S) (x : X.S) [IsRegularLocalRing (X.S.presheaf.stalk x)]
    {xs : List (X.S.presheaf.stalk x)} (hs : Parameters xs)
    (G : Divisor X) (h : ∀ P : Prime X, G P ≠ 0 → P.val ⤳ x →
      ∃ t ∈ xs, ord P (germ X x t) = 1) : SNCAt G x := by
  let ι := {P : Prime X // G P ≠ 0 ∧ x ∈ P.locus}
  have hc (P : ι) : ∃ i : Fin xs.length, LocalEquation P.val.divisor x (germ X x (xs.get i)) := by
    have hp := specializes_iff_mem_closure.mpr P.property.2
    obtain ⟨t,ht,ho⟩ := h P.val P.property.1 hp
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
    exact ⟨i,by rw [hi]; exact parameterEquation hx x hs _ hp ht ho⟩
  choose j hj using hc
  refine ⟨inferInstance,xs.length,xs.get,hs.2,?_,j,?_,hj⟩
  · rw [← hs.1,Ideal.ofList]
    congr 1
    ext t
    exact List.mem_iff_get.symm
  intro P Q hPQ
  obtain ⟨U,hu,_,hP⟩ := hj P
  obtain ⟨V,hv,_,hQ⟩ := hj Q
  have hp := specializes_iff_mem_closure.mpr P.property.2
  have he := hP P.val (hp.mem_open U.isOpen hu)
  rw [hPQ,← hQ P.val (hp.mem_open V.isOpen hv)] at he
  apply Subtype.ext
  by_contra hn
  simp [Prime.divisor,Ne.symm hn] at he

lemma ord_of_equation {P : Prime X} {x : X.S} (hp : P.val ⤳ x) {t : X.F}
    (h : LocalEquation P.divisor x t) : ord P t = 1 := by
  obtain ⟨V,hv,_,he⟩ := h
  apply Int.cast_injective (α := ℝ)
  rw [← he P (hp.mem_open V.isOpen hv)]
  simp [Prime.divisor]

lemma splitParameters {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (v : Fin n → R)
    (hd : ringKrullDim R = n) (hs : Ideal.span (Set.range v) = maximalIdeal R)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ xs : List R, Parameters (v i :: v j :: xs) ∧ ∀ l, l ≠ i → l ≠ j → v l ∈ xs := by
  let I := (Finset.univ.erase i).erase j
  let xs := I.toList.map v
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have he (l) (hi : l ≠ i) (hj : l ≠ j) : v l ∈ xs :=
    List.mem_map.mpr ⟨l,by simp [I,hi,hj],rfl⟩
  refine ⟨xs,⟨?_,?_⟩,he⟩
  · rw [Ideal.ofList,← hs]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq,List.mem_cons,Set.mem_range]
    constructor
    · rintro (rfl|rfl|h)
      · exact ⟨i,rfl⟩
      · exact ⟨j,rfl⟩
      · obtain ⟨l,_,hl⟩ := List.mem_map.mp h
        exact ⟨l,hl⟩
    · rintro ⟨l,rfl⟩
      by_cases h : l = i
      · exact .inl (congrArg v h)
      by_cases h' : l = j
      · exact .inr (.inl (congrArg v h'))
      exact .inr (.inr (he l h h'))
  · have hi := Finset.card_erase_add_one (Finset.mem_univ i)
    have hj' := Finset.card_erase_add_one hj
    have hlen : (v i :: v j :: xs).length = n := by
      simp only [List.length_cons,xs,List.length_map,Finset.length_toList,I,hj',hi,
        Finset.card_univ,Fintype.card_fin]
    rwa [hlen]

end BCHM.Session3.PencilRing

namespace BCHM.Comparison.Pencil
open Graphs Session3.PencilRing
variable {k : Type u} [Field k] {X W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C} {B : Pencil J}

lemma weightedPrincipal (J : PencilWeights C) :
    Principal (J.l • D.A.divisor - J.m • D.S.divisor) J.μ := by
  refine ⟨div_ne_zero (mul_ne_zero (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1))
    (pow_ne_zero _ C.divt.1),fun P => ?_⟩
  rw [Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,nsmul_eq_mul,
    PencilWeights.μ,ord, Scheme.ord_div _
    (mul_ne_zero (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1)) (pow_ne_zero _ C.divt.1),
    Scheme.ord_mul (inv_ne_zero J.rel.1) (pow_ne_zero _ C.divu.1),Scheme.ord_inv,Scheme.ord_pow,
    Scheme.ord_pow]
  push_cast
  change _ = -(ord P J.z : ℝ) + J.l * (ord P C.u : ℝ) - J.m * (ord P C.t : ℝ)
  rw [← J.rel.2,← C.divu.2,← C.divt.2]
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
  ring

private lemma axisImage (B : Pencil J) {P : Prime X} (h : P = D.S ∨ P = D.A) :
    P.val ⤳ B.r.f B.E.val := by
  rw [B.exceptional]
  have hm : C.x ∈ D.S.locus ∩ D.A.locus := by rw [C.cut]; exact subset_closure rfl
  apply specializes_iff_mem_closure.mpr
  rcases h with rfl|rfl
  · exact hm.1
  · exact hm.2

lemma regularOnTorus {y : B.Y.S} (ht : B.f.f y ∈ B.torus) :
    Reg y (B.r.pull J.μ) ∧ Reg y (B.r.pull J.μ)⁻¹ := by
  have he : B.f.pull (B.s.pull (D.f.pull.symm J.μ)) = B.r.pull J.μ := by
    rw [Modification.pull_comp B.s B.f (Session4.composeModification B.r D.f) B.comm,
      ← Modification.pull_comp D.f B.r _ rfl,D.f.pull.apply_symm_apply]
  have h (z : B.V.F) (hz : Reg (B.f.f y) z) : Reg y (B.f.pull z) := by
    obtain ⟨r,rfl⟩ := hz
    exact ⟨_,B.f.pull_stalk y r⟩
  rw [← he,← map_inv₀]
  exact ⟨h _ ht.1,h _ ht.2⟩

lemma axesAbsent (hb : B.Properties) {y : B.Y.S} (ht : B.f.f y ∈ B.torus)
    (P : Prime B.Y) (hp : P.val ⤳ y) :
    B.r.f P.val ≠ D.S.val ∧ B.r.f P.val ≠ D.A.val := by
  obtain ⟨_,_,_,_,_,_,_,S,T,hS,hT,_,_,hμ,_⟩ := hb
  have hst : S ≠ T := fun e => D.distinct (Subtype.ext
    (hS.symm.trans ((congrArg (fun P : Prime B.Y => B.r.f P.val) e).trans hT)))
  obtain ⟨h,h'⟩ := regularOnTorus ht
  have he : (ord P (B.r.pull J.μ) : ℝ) = 0 :=
    le_antisymm (neg_nonneg.mp (by simpa [ord] using regularOrder h' P hp)) (regularOrder h P hp)
  rw [← hμ.2,Finsupp.sub_apply] at he
  constructor
  · intro h
    have hps := (B.r.primeOver D.dlt.1.2.1.1 D.S).unique h hS
    rw [hps] at he
    simp [Prime.divisor,hst.symm,J.pos.1.ne'] at he
  · intro h
    have hpt := (B.r.primeOver D.dlt.1.2.1.1 D.A).unique h hT
    rw [hpt] at he
    simp [Prime.divisor,hst,J.pos.2.ne'] at he

lemma axisOrders (hb : B.Properties) {y : B.Y.S} (ht : B.f.f y ∈ B.torus)
    (P : Prime B.Y) (hp : P.val ⤳ y) :
    (∀ f, LocalEquation D.S.divisor (B.r.f y) f →
      (ord P (B.r.pull f) : ℝ) = J.a * B.E.divisor P) ∧
    (∀ f, LocalEquation D.A.divisor (B.r.f y) f →
      (ord P (B.r.pull f) : ℝ) = J.b * B.E.divisor P) := by
  have h (Q : Prime X) (S : Prime B.Y) (hS : B.r.f S.val = Q.val)
      (hn : B.r.f P.val ≠ Q.val) (m : ℕ) (hQ : PullsTo B.r Q.divisor (S.divisor + m • B.E.divisor))
      (f : X.F) (hf : LocalEquation Q.divisor (B.r.f y) f) :
      (ord P (B.r.pull f) : ℝ) = m * B.E.divisor P := by
    obtain ⟨V,hv,hf,hg⟩ := hf
    have hh : PullbackCoeff B.r Q.divisor P (ord P (B.r.pull f)) :=
      ⟨V,1,fun _ => 1,fun _ => f,(hp.map B.r.f.continuous).mem_open V.isOpen hv,fun _ => hf,
        fun Q hQ => by simp [hg Q hQ],by simp⟩
    have hs : S ≠ P := fun e => hn (e ▸ hS)
    rw [hh.unique (hQ P) D.dlt.1.2.1.1,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
    simp [Prime.divisor,hs]
  obtain ⟨h₁,h₂⟩ := axesAbsent hb ht P hp
  obtain ⟨_,_,_,_,_,_,_,S,T,hS,hT,hs,ht,_⟩ := hb
  exact ⟨h D.S S hS h₁ J.a hs,h D.A T hT h₂ J.b ht⟩

private lemma injectiveAt (B : Pencil J) (y : B.Y.S) :
    Function.Injective (B.r.f.stalkMap y).hom := by
  intro a b h
  apply FaithfulSMul.algebraMap_injective _ X.S.functionField
  apply B.r.pull.injective
  rw [← B.r.pull_stalk,← B.r.pull_stalk]
  exact congrArg _ h

private lemma maximalOfOrder {Y : Variety k} {y : Y.S} {P : Prime Y} (hp : P.val ⤳ y)
    (s : Y.S.presheaf.stalk y) (ho : ord P (germ Y y s) = 1) :
    s ∈ maximalIdeal (Y.S.presheaf.stalk y) := by
  rw [mem_maximalIdeal,mem_nonunits_iff]
  intro h
  have hh := Scheme.ord_algebraMap_eq_zero_of_isUnit
    (h.map (Y.S.presheaf.stalkSpecializes hp).hom)
  change ord P (algebraMap _ Y.S.functionField (Y.S.presheaf.stalkSpecializes hp s)) = 0 at hh
  rw [Session3.compatibleGerm P hp] at hh
  exact one_ne_zero (ho.symm.trans hh)

private lemma baseMultiple {y : B.Y.S} {t u : X.F}
    (ht : LocalEquation D.S.divisor (B.r.f y) t) (hu : LocalEquation D.A.divisor (B.r.f y) u) :
    ∃ d : X.S.presheaf.stalk (B.r.f y),
      J.μ = germ X (B.r.f y) d * (u^J.a / t^J.b)^J.g := by
  obtain ⟨U,hU,ht0,ht⟩ := ht
  obtain ⟨V,hV,hu0,hu⟩ := hu
  have ha : J.a * J.g = J.l := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hb : J.b * J.g = J.m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he : (u^J.a / t^J.b)^J.g = u^J.l / t^J.m := by
    rw [div_pow,← pow_mul,← pow_mul,ha,hb]
  have h0 : u^J.l / t^J.m ≠ 0 := div_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ ht0)
  have hr : Reg (B.r.f y) (J.μ / (u^J.l / t^J.m)) := by
    apply regOfLocal D.dlt.1.2.1.1
    refine .inr fun P hp => ?_
    rw [Finsupp.zero_apply,add_zero,ord,Scheme.ord_div _ (weightedPrincipal J).1 h0,
      Scheme.ord_div _ (pow_ne_zero _ hu0) (pow_ne_zero _ ht0),Scheme.ord_pow,Scheme.ord_pow]
    push_cast
    change 0 ≤ (ord P J.μ : ℝ) - (J.l * (ord P u : ℝ) - J.m * (ord P t : ℝ))
    rw [← (weightedPrincipal J).2,← hu _ (hp.mem_open V.isOpen hV),← ht _ (hp.mem_open U.isOpen hU)]
    simp [nsmul_eq_mul]
  obtain ⟨d,hd⟩ := hr
  refine ⟨d,?_⟩
  rw [he,germ,hd,div_mul_cancel₀ _ h0]

/-- Relative polarization supplied by the graph property. -/
def Polarized (B : Pencil J) : Prop :=
  ∃ H : Divisor B.Y, (∀ P, H P = max (-(ord P (B.r.pull J.μ) : ℝ)) 0) ∧ AmpleCartier B.r.f H

private lemma minimalAt (hpol : B.Polarized) {y : B.Y.S} (ht : B.f.f y ∈ B.torus)
    (d : X.S.presheaf.stalk (B.r.f y)) (q : B.Y.S.presheaf.stalk y) (m : ℕ)
    (he : B.r.pull J.μ = B.r.pull (germ X (B.r.f y) d) * germ B.Y y q^m) :
    ChartMinimal (B.r.f.stalkMap y).hom q := by
  obtain ⟨H,hH,ha⟩ := hpol
  intro A _ _ j hj hi hh hq
  apply graphStalk B.r B.gx.1 ((map_ne_zero B.r.pull).mpr (weightedPrincipal J).1) hH ha B.gx.2.1
    (regularOnTorus ht).1 j hj hi hh
  obtain ⟨r,hr⟩ := hh d
  obtain ⟨s,hs⟩ := hq
  refine ⟨r * s^m,?_⟩
  rw [RingHom.comp_apply,map_mul,map_pow,hr,hs,map_mul,map_pow]
  exact (congrArg (· * germ B.Y y q ^ m) (B.r.pull_stalk y d)).trans he.symm

private lemma primitiveCoordinates (hb : B.Properties) (hpol : B.Polarized)
    {y : B.Y.S} (ht : B.f.f y ∈ B.torus) (hy : B.E.val ⤳ y)
    (t u : X.S.presheaf.stalk (B.r.f y))
    (ht' : LocalEquation D.S.divisor (B.r.f y) (germ X _ t))
    (hu' : LocalEquation D.A.divisor (B.r.f y) (germ X _ u))
    {c d : ℕ} (he : J.a*c = J.b*d+1) :
    ∃ q s : B.Y.S.presheaf.stalk y, ord B.E (germ B.Y y s) = 1 ∧
      B.r.f.stalkMap y t = s^J.a * q^d ∧ B.r.f.stalkMap y u = s^J.b * q^c ∧
      ChartMinimal (B.r.f.stalkMap y).hom q := by
  let f := germ X (B.r.f y) t
  let g := germ X (B.r.f y) u
  let v := B.r.pull f
  let w := B.r.pull g
  have hf : f ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht'; exact h
  have hg : g ≠ 0 := by obtain ⟨_,_,h,_⟩ := hu'; exact h
  have hv : v ≠ 0 := (map_ne_zero _).mpr hf
  have hw : w ≠ 0 := (map_ne_zero _).mpr hg
  have hq (P : Prime B.Y) (hp : P.val ⤳ y) :
      (ord P (w^J.a / v^J.b) : ℝ) = 0 := by
    rw [ord,Scheme.ord_div _ (pow_ne_zero _ hw) (pow_ne_zero _ hv),Scheme.ord_pow,Scheme.ord_pow]
    push_cast
    change J.a * (ord P (B.r.pull g) : ℝ) - J.b * (ord P (B.r.pull f) : ℝ) = 0
    rw [(axisOrders hb ht P hp).2 g hu',(axisOrders hb ht P hp).1 f ht']
    ring
  have hs (P : Prime B.Y) (hp : P.val ⤳ y) :
      (ord P (v^c / w^d) : ℝ) = B.E.divisor P := by
    rw [ord,Scheme.ord_div _ (pow_ne_zero _ hv) (pow_ne_zero _ hw),Scheme.ord_pow,Scheme.ord_pow]
    push_cast
    change c * (ord P (B.r.pull f) : ℝ) - d * (ord P (B.r.pull g) : ℝ) = _
    rw [(axisOrders hb ht P hp).1 f ht',(axisOrders hb ht P hp).2 g hu']
    have he' : (J.a : ℝ) * c = J.b * (d : ℝ) + 1 := by exact_mod_cast he
    linear_combination (B.E.divisor P) * he'
  obtain ⟨q,hq'⟩ := regOfLocal B.gx.1 (f := w^J.a / v^J.b) (x := y)
    (.inr fun P hp => by simp [hq P hp])
  obtain ⟨s,hs'⟩ := regOfLocal B.gx.1 (f := v^c / w^d) (x := y)
    (.inr fun P hp => by rw [hs P hp]; simp [Prime.divisor,Finsupp.single_apply]; split <;> simp)
  have ho : ord B.E (germ B.Y y s) = 1 := by
    apply Int.cast_injective (α := ℝ)
    rw [germ,hs',hs B.E hy]
    simp [Prime.divisor]
  obtain ⟨h1,h2⟩ := original he v w (w^J.a / v^J.b) (v^c / w^d)
    (div_mul_cancel₀ _ (pow_ne_zero _ hv)) (div_mul_cancel₀ _ (pow_ne_zero _ hw)) hv hw
  refine ⟨q,s,ho,?_,?_,?_⟩
  · apply FaithfulSMul.algebraMap_injective _ B.Y.S.functionField
    rw [B.r.pull_stalk,map_mul,map_pow,map_pow,hs',hq']
    exact h1
  · apply FaithfulSMul.algebraMap_injective _ B.Y.S.functionField
    rw [B.r.pull_stalk,map_mul,map_pow,map_pow,hs',hq']
    exact h2
  · obtain ⟨r,hr⟩ := baseMultiple (B := B) ht' hu'
    apply minimalAt hpol ht r q J.g
    rw [hr,map_mul,map_pow,map_div₀,map_pow,map_pow]
    change _ = _ * algebraMap _ B.Y.S.functionField q ^ J.g
    rw [hq']

private lemma offExceptional (hb : B.Properties) (hpol : B.Polarized)
    {y : B.Y.S} (ht : B.f.f y ∈ B.torus) (hy : ¬ B.E.val ⤳ y)
    [IsRegularLocalRing (X.S.presheaf.stalk (B.r.f y))]
    (hS : B.r.f y ∈ D.S.locus → ∃ t : X.S.presheaf.stalk (B.r.f y),
      LocalEquation D.S.divisor (B.r.f y) (germ X _ t)) :
    Function.Bijective (B.r.f.stalkMap y).hom := by
  have hnot : B.r.f y ∉ D.S.locus := by
    intro h
    obtain ⟨t,ht'⟩ := hS h
    have hreg : Reg y (B.r.pull (germ X _ t))⁻¹ := by
      apply regOfLocal B.gx.1
      refine .inr fun P hp => ?_
      have hne : B.E ≠ P := fun he => hy (he.symm ▸ hp)
      rw [ord,Scheme.ord_inv,Int.cast_neg]
      change 0 ≤ -(ord P (B.r.pull (germ X _ t)) : ℝ) + _
      rw [(axisOrders hb ht P hp).1 _ ht']
      simp [Prime.divisor,hne]
    obtain ⟨s,hs⟩ := hreg
    have ht0 : germ X (B.r.f y) t ≠ 0 := by obtain ⟨_,_,h,_⟩ := ht'; exact h
    have hu : IsUnit ((B.r.f.stalkMap y).hom t) := by
      refine isUnit_iff_exists_inv.mpr ⟨s,?_⟩
      apply FaithfulSMul.algebraMap_injective _ B.Y.S.functionField
      rw [map_mul,show (B.r.f.stalkMap y).hom t = B.r.f.stalkMap y t from rfl,B.r.pull_stalk,hs,map_one]
      exact mul_inv_cancel₀ ((map_ne_zero _).mpr ht0)
    have hp := specializes_iff_mem_closure.mpr h
    exact (show ¬ IsUnit t from maximalOfOrder hp t (ord_of_equation hp ht'))
      ((isUnit_map_iff (B.r.f.stalkMap y).hom t).mp hu)
  have hreg : Reg (B.r.f y) J.μ := by
    apply regOfLocal D.dlt.1.2.1.1
    refine .inr fun P hp => ?_
    have hp' : D.S ≠ P := fun he => hnot (specializes_iff_mem_closure.mp (he.symm ▸ hp))
    rw [← (weightedPrincipal J).2]
    simp [Prime.divisor,hp',Finsupp.single_apply,nsmul_eq_mul]; split <;> simp
  obtain ⟨r,hr⟩ := hreg
  have hmin := minimalAt hpol ht r 1 0 (by rw [germ,hr,pow_zero,mul_one])
  exact ⟨injectiveAt B y,hmin _ _ inferInstance (injectiveAt B y)
    (fun r => ⟨r,rfl⟩) ((B.r.f.stalkMap y).hom.range.one_mem)⟩

private lemma liftedParameters {L : Divisor X} {G : Divisor B.Y}
    (hb : B.Properties) (hg : ∀ P, G P ≠ 0 → P = B.E ∨ ∃ Q : Prime X, L Q ≠ 0 ∧ B.r.f P.val = Q.val)
    (y : B.Y.S) (ht : B.f.f y ∈ B.torus)
    [IsRegularLocalRing (B.Y.S.presheaf.stalk y)]
    {ys : List (B.Y.S.presheaf.stalk y)} (hy : Parameters ys)
    (he : B.E.val ⤳ y → ∃ s ∈ ys, ord B.E (germ B.Y y s) = 1)
    (h : ∀ Q : Prime X, L Q ≠ 0 → B.r.f y ∈ Q.locus → Q ≠ D.S → Q ≠ D.A →
      ∃ t : X.S.presheaf.stalk (B.r.f y), B.r.f.stalkMap y t ∈ ys ∧
        LocalEquation Q.divisor (B.r.f y) (germ X _ t)) : SNCAt G y := by
  apply sncOfParameters B.gx.1 y hy
  intro P hP hp
  rcases hg P hP with rfl|⟨Q,hQ,hpq⟩
  · exact he hp
  obtain ⟨hS,hA⟩ := axesAbsent hb ht P hp
  have hq := hp.map B.r.f.continuous
  rw [hpq] at hq
  obtain ⟨t,ht',he⟩ := h Q hQ (specializes_iff_mem_closure.mp hq)
    (fun e => hS (hpq.trans (congrArg Subtype.val e)))
    (fun e => hA (hpq.trans (congrArg Subtype.val e)))
  refine ⟨B.r.f.stalkMap y t,ht',?_⟩
  change ord P (algebraMap _ B.Y.S.functionField (B.r.f.stalkMap y t)) = 1
  rw [B.r.pull_stalk,B.r.ord_pull D.dlt.1.2.1.1 B.gx.1 P Q hpq]
  exact ord_of_equation hq he

set_option maxHeartbeats 1200000 in
theorem sncAt_torus_of_polarized (B : Pencil J) (hb : B.Properties) (hpol : B.Polarized)
    {L : Divisor X} (hs : L D.S ≠ 0) (ha : L D.A ≠ 0) {G : Divisor B.Y}
    (hg : ∀ P, G P ≠ 0 → P = B.E ∨ ∃ Q : Prime X, L Q ≠ 0 ∧ B.r.f P.val = Q.val)
    (y : B.Y.S) (ht : B.f.f y ∈ B.torus) (hx : SNCAt L (B.r.f y)) :
    SNCAt G y := by
  obtain ⟨hr,n,v,hd,hspan,j,hj,he⟩ := hx
  let i := (B.r.f.stalkMap y).hom
  let ι := {P : Prime X // L P ≠ 0 ∧ B.r.f y ∈ P.locus}
  by_cases hy : B.E.val ⤳ y
  · let S : ι := ⟨D.S,hs,specializes_iff_mem_closure.mp
      ((axisImage B (.inl rfl)).trans (hy.map B.r.f.continuous))⟩
    let A : ι := ⟨D.A,ha,specializes_iff_mem_closure.mp
      ((axisImage B (.inr rfl)).trans (hy.map B.r.f.continuous))⟩
    have hsa : j S ≠ j A := fun h => D.distinct (congrArg Subtype.val (hj h))
    obtain ⟨xs,hxs,hrest⟩ := splitParameters v hd hspan hsa
    have hpos : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
    have hpa : 0 < J.a := Nat.pos_of_ne_zero fun h => J.pos.2.ne'
      ((Nat.div_mul_cancel (Nat.gcd_dvd_right J.m J.l)).symm.trans
        ((congrArg (· * J.g) h).trans (zero_mul _)))
    have hpb : 0 < J.b := Nat.pos_of_ne_zero fun h => J.pos.1.ne'
      ((Nat.div_mul_cancel (Nat.gcd_dvd_left J.m J.l)).symm.trans
        ((congrArg (· * J.g) h).trans (zero_mul _)))
    have hcop : Nat.Coprime J.a J.b := (Nat.coprime_div_gcd_div_gcd hpos).symm
    obtain ⟨c,d,hcd⟩ := complement hpa hpb hcop
    obtain ⟨q,s,ho,ht',hu',hmin⟩ := primitiveCoordinates hb hpol ht hy _ _ (he S) (he A) hcd
    have hneq (P : ι) : v (j P) ≠ 0 := by
      obtain ⟨_,_,h,_⟩ := he P
      exact fun e => h (by rw [e,map_zero])
    obtain ⟨hr',ys,hys⟩ := primitive i (injectiveAt B y) hxs (hneq S) (hneq A)
      hpa hpb hcd q s (maximalOfOrder hy s ho) ht' hu' hmin
    apply liftedParameters hb hg y ht hys (fun _ => ⟨s,by simp,ho⟩)
    intro Q hQ hq hS hA
    let P : ι := ⟨Q,hQ,hq⟩
    have hS' : j P ≠ j S := fun h => hS (congrArg Subtype.val (hj h))
    have hA' : j P ≠ j A := fun h => hA (congrArg Subtype.val (hj h))
    exact ⟨_,List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨v (j P),hrest _ hS' hA',rfl⟩)),he P⟩
  · have hi : Function.Bijective i := offExceptional hb hpol ht hy (fun h =>
      ⟨_,he ⟨D.S,hs,h⟩⟩)
    have := IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective i hi)
    have hxs : Parameters (List.ofFn v) := by
      refine ⟨?_,by rwa [List.length_ofFn]⟩
      rw [Ideal.ofList,← hspan]
      congr 1
      ext t
      simp [List.mem_ofFn]
    apply liftedParameters hb hg y ht (hxs.map i hi) (fun h => (hy h).elim)
    intro Q hQ hq _ _
    let P : ι := ⟨Q,hQ,hq⟩
    exact ⟨v (j P),List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨j P,rfl⟩,rfl⟩,he P⟩

end BCHM.Comparison.Pencil
end
