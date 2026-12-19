module

public import BCHM.Session1.BBDirection
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import StacksFrontier.RingTheory.RegularLocalRing.Criteria

/-! A curve with a birational parameter which is regular or reciprocal
regular at every point is normal. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing Polynomial
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}

theorem parameter_inverse {t : X.F} (ht : Parameter X t) (hn : t ≠ 0) :
    Parameter X t⁻¹ := by
  intro x
  apply ht.induction (fun u => ∃ p q : Polynomial k,
    aeval t⁻¹ q ≠ 0 ∧ u = aeval t⁻¹ p / aeval t⁻¹ q) _ _ _ _ x
  · intro c
    exact ⟨C c,1,by simp,by simp⟩
  · intro c
    exact ⟨1 + C c * Polynomial.X,Polynomial.X,by simp [hn],by
      simp only [map_add,map_mul,map_one,aeval_C,aeval_X]
      rw [div_inv_eq_mul,add_mul,one_mul,mul_assoc,inv_mul_cancel₀ hn,mul_one]⟩
  · rintro x y ⟨p,q,hq,rfl⟩ ⟨a,b,hb,rfl⟩
    exact ⟨p*a,q*b,by rw [map_mul];exact mul_ne_zero hq hb,by rw [map_mul,map_mul,div_mul_div_comm]⟩
  rintro x hx ⟨p,q,hq,rfl⟩
  exact ⟨q,p,fun h => hx (by rw [h,zero_div]),inv_div ..⟩

theorem valuationOfParameter {t : X.F} (ht : Parameter X t)
    (x : X.S) (h : ∃ a : X.S.presheaf.stalk x,
      algebraMap _ X.S.functionField a = t) :
    ValuationRing (X.S.presheaf.stalk x) := by
  let R := X.S.presheaf.stalk x
  let ρ := algebraMap R X.S.functionField
  let f := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
  letI : Algebra k R := (f ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra
  obtain ⟨a,ha⟩ := h
  let g := (aeval (R := k) a).toRingHom
  have he : ρ.comp g = (aeval (R := k) t).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,g,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C]
      exact X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) (f c)
    simp [g,ρ,ha]
    exact ha
  have hρ : Function.Injective ρ := IsFractionRing.injective _ _
  refine {cond' := fun b c => ?_}
  by_cases hc : c = 0
  · exact ⟨0,Or.inl (by simp [hc])⟩
  obtain ⟨p,q,hq,hpq⟩ := ht (ρ b / ρ c)
  have hq0 : q ≠ 0 := fun e => hq (by rw [e,map_zero])
  let d := GCDMonoid.gcd p q
  let u := p/d
  let v := q/d
  have hcop : IsCoprime (g u) (g v) := (isCoprime_div_gcd_div_gcd (p := p) hq0).map g
  have hu : d*u = p := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq0)
    (gcd_dvd_left _ _)
  have hv : d*v = q := EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_right hq0)
    (gcd_dvd_right _ _)
  have eq (r : Polynomial k) : aeval t r = ρ (g r) := DFunLike.congr_fun he.symm r
  rw [eq,← hv,map_mul,map_mul] at hq
  rw [eq,eq,← hu,← hv,map_mul,map_mul,map_mul,map_mul,
    mul_div_mul_left _ _ (mul_ne_zero_iff.mp hq).1] at hpq
  have hbc : b * g v = c * g u := by
    apply hρ
    rw [map_mul,map_mul,mul_comm (ρ c)]
    exact (div_eq_div_iff ((map_ne_zero_iff _ hρ).mpr hc) (mul_ne_zero_iff.mp hq).2).mp hpq
  obtain ⟨a,b',hc'⟩ := hcop
  have hh : IsUnit (g u) ∨ IsUnit (g v) :=
    (IsLocalRing.isUnit_or_isUnit_of_add_one hc').imp
      isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right
  rcases hh with hu|hv
  · obtain ⟨w,hw⟩ := hu
    rw [← hw] at hbc
    exact ⟨g v * (↑(w⁻¹) : R),Or.inl (by rw [← mul_assoc,hbc,mul_assoc,Units.mul_inv,mul_one])⟩
  obtain ⟨w,hw⟩ := hv
  rw [← hw] at hbc
  exact ⟨g u * (↑(w⁻¹) : R),Or.inr (by rw [← mul_assoc,← hbc,mul_assoc,Units.mul_inv,mul_one])⟩

theorem normalOfPair {t : X.F} (ht : Parameter X t) (hn : t ≠ 0)
    (h : ∀ x : X.S, ∃ a b : X.S.presheaf.stalk x,
      algebraMap _ X.S.functionField b = t * algebraMap _ X.S.functionField a ∧
      (IsUnit a ∨ IsUnit b)) : IsNormal X.S := by
  refine (isNormal_iff_stalk_normal _).mpr fun x => ⟨inferInstance,?_⟩
  obtain ⟨a,b,he,hu⟩ := h x
  have hv : ValuationRing (X.S.presheaf.stalk x) := by
    rcases hu with hu|hu
    · obtain ⟨w,rfl⟩ := hu
      apply valuationOfParameter ht
      refine ⟨b * ↑(w⁻¹),?_⟩
      rw [map_mul,he,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
    obtain ⟨w,rfl⟩ := hu
    apply valuationOfParameter (parameter_inverse ht hn)
    have he' := congrArg (fun z : X.F => t⁻¹ * z) he
    rw [inv_mul_cancel_left₀ hn] at he'
    refine ⟨a * ↑(w⁻¹),?_⟩
    rw [map_mul,← he',mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (X.S.presheaf.stalk x)).out 2 4 rfl rfl |>.mp hv).1
end BCHM.BB.Centres
end

/-! The two sections on the exceptional curve arising from parameters
at the centre, with their ratio and all frame changes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
  {a : Modification Y X} {x : X.S} {E : Divisor Y}

structure Ratio (C : TraceCurve Y) (E : Divisor Y) (u : Y.F) (t : C.Z.F) : Prop where
  nonzero : u ≠ 0
  nonzero' : t ≠ 0
  parameter : Parameter C.Z t
  pair : ∀ p : C.Z.S, ∃ (w : Y.F) (r s : C.Z.S.presheaf.stalk p),
    LocalEquation E (C.j p) w ∧
    RestrictsFunction C.j (u/w) (algebraMap _ C.Z.S.functionField r) ∧
    algebraMap _ C.Z.S.functionField s = t * algebraMap _ C.Z.S.functionField r ∧
    (IsUnit r ∨ IsUnit s)

theorem unitPair {B : Type u} [CommRing B] [IsDomain B] [IsLocalRing B]
    {b r s : B} (hb : b ≠ 0) (he : Ideal.span {b*r,b*s} = Ideal.span {b}) :
    IsUnit r ∨ IsUnit s := by
  obtain ⟨a,c,h⟩ := Ideal.mem_span_pair.mp
    (show b ∈ Ideal.span {b*r,b*s} by rw [he];exact Ideal.subset_span (Set.mem_singleton _))
  have eq : a*r+c*s = 1 := by
    apply mul_left_cancel₀ hb
    rw [mul_one]
    exact (show b*(a*r+c*s) = a*(b*r)+c*(b*s) by ring).trans h
  exact (isUnit_or_isUnit_of_isUnit_add (eq.symm ▸ isUnit_one)).imp
    isUnit_of_mul_isUnit_right isUnit_of_mul_isUnit_right

theorem ratioAt (C : TraceCurve Y) (hc : IsClosed ({x} : Set X.S))
    (hr : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hd : ringKrullDim (X.S.presheaf.stalk x) = 2)
    (hF : PointFrames a x E) (hA : PointCharts a x) (h : a.f C.prime.val = x) :
    ∃ u t, Ratio C E u t := by
  have := C.closed
  obtain ⟨u,v,z,hn,hg,hD⟩ := direction C hc hr hd hF hA h
  let ψ := (C.j.stalkMap (genericPoint C.Z.S)).hom
  let t : C.Z.F := ψ z
  let g (w : X.S.presheaf.stalk x) := a.pull (algebraMap _ X.S.functionField w)
  have ht : t ≠ 0 := hD.trans.ne_zero
  have hu : g u ≠ 0 := by
    unfold g
    rw [← atCentre_comm a x C.prime.val h]
    exact Scheme.algebraMap_functionField_ne_zero hn
  have hr : RestrictsFunction C.j (g v/g u) t := by
    refine ⟨z,?_,rfl⟩
    unfold g
    rw [← atCentre_comm a x C.prime.val h,← atCentre_comm a x C.prime.val h,
      hD.ratio,map_mul,mul_div_cancel_left₀ _ (Scheme.algebraMap_functionField_ne_zero hn)]
    rfl
  refine ⟨g u,t,hu,ht,hD.parameter hn (atCentre_fractions a x C.prime.val h)
    (C.j.stalkMap_surjective _) ,fun p => ?_⟩
  have hy := C.above h hc p
  let φ := atCentre a x (C.j p) hy
  obtain ⟨b,hb,hb',he⟩ := generator hy hF
  have hp : Ideal.span {φ u,φ v} = Ideal.span {b} := by
    rw [hD.gen,Ideal.map_span,Set.image_pair] at he
    exact he
  obtain ⟨r,hr'⟩ := Ideal.mem_span_singleton.mp
    (show φ u ∈ Ideal.span {b} by rw [← hp];exact Ideal.subset_span (by simp))
  obtain ⟨s,hs'⟩ := Ideal.mem_span_singleton.mp
    (show φ v ∈ Ideal.span {b} by rw [← hp];exact Ideal.subset_span (by simp))
  rw [hr',hs'] at hp
  let w := algebraMap _ Y.S.functionField b
  let q := (C.j.stalkMap p).hom
  have hq {m n} (he : φ m = b*n) :
      RestrictsFunction C.j (g m / w) (algebraMap _ C.Z.S.functionField (q n)) := by
    have hd : algebraMap _ Y.S.functionField n = g m / w := by
      unfold g w
      rw [← atCentre_comm a x _ hy,show atCentre a x _ hy m = _ from he,map_mul,
        mul_div_cancel_left₀ _ (Scheme.algebraMap_functionField_ne_zero hb)]
    rw [← hd]
    exact restrict_germ _ _ _
  refine ⟨w,q r,q s,hb',hq hr',?_,(unitPair hb hp).imp (fun h => h.map q) (fun h => h.map q)⟩
  apply restrict_unique (hq hs')
  have H := restrict_mul hr (hq hr')
  rw [div_mul_div_cancel₀ hu] at H
  exact H
end BCHM.BB.Centres
end

/-! The exceptional divisor restricts to minus a single point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Variety k}
  {E : Divisor Y} {C : TraceCurve Y} {u : Y.F} {t : C.Z.F}

namespace Ratio
variable (h : Ratio C E u t)
include h

theorem normal : IsNormal C.Z.S := by
  apply normalOfPair h.parameter h.nonzero'
  intro p
  obtain ⟨w,r,s,_,_,he,hu⟩ := h.pair p
  exact ⟨r,s,he,hu⟩

theorem component (p : C.Z.S) : ∃ (w : Y.F) (r : C.Z.F),
    LocalEquation E (C.j p) w ∧ RestrictsFunction C.j (u/w) r ∧ r ≠ 0 ∧
    ∀ P : Prime C.Z, P.val = p → ord P r = max 0 (-ord P t) := by
  obtain ⟨w,r,s,hw,hr,he,hu⟩ := h.pair p
  have hn : r ≠ 0 := by
    intro hz
    rcases hu with hu|hu
    · exact hu.ne_zero hz
    rw [hz,map_zero,mul_zero] at he
    exact Scheme.algebraMap_functionField_ne_zero hu.ne_zero he
  have hr' := Scheme.algebraMap_functionField_ne_zero hn
  have hs : s ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact (mul_ne_zero h.nonzero' hr') he.symm
  refine ⟨w,_,hw,hr,hr',fun P hP => ?_⟩
  subst p
  have := primeStalkDVR h.normal P
  have h1 := Scheme.ord_algebraMap_nonneg hn
  have h2 := Scheme.ord_algebraMap_nonneg hs
  rw [he,Scheme.ord_mul h.nonzero' hr'] at h2
  unfold ord
  rcases hu with hu|hu
  · rw [Scheme.ord_algebraMap_eq_zero_of_isUnit hu] at *
    omega
  have h3 := Scheme.ord_algebraMap_eq_zero_of_isUnit hu
  rw [he,Scheme.ord_mul h.nonzero' hr'] at h3
  omega

theorem negative (hE : Cartier E) : ∃ Q : Prime C.Z, RestrictsCartier C.j E (-Q.divisor) := by
  obtain ⟨P⟩ := hasPrime C.dim
  obtain ⟨e,he⟩ := h.parameter.places h.normal C.proj C.dim P
  let Q := e.symm none
  have hQ (R : Prime C.Z) : Q.divisor R = (max 0 (-ord R t) : ℤ) := by
    have hf := he R 0
    rw [map_zero,add_zero] at hf
    by_cases hr : e R = none
    · have hr' : R = Q := e.injective (hr.trans (e.apply_symm_apply none).symm)
      rw [hf,hr]
      simp [signature,Prime.divisor,hr']
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hr
    have hr' : R ≠ Q := fun h => hr (h ▸ e.apply_symm_apply none)
    rw [hf,ha]
    simp only [signature]
    split <;> simp [Prime.divisor,hr',Ne.symm hr']
  obtain ⟨a,r,ha,hr,hr',_⟩ := h.component (genericPoint C.Z.S)
  have ha' : a ≠ 0 := ha.choose_spec.2.1
  refine ⟨Q,hE,cartier_neg (Dimension.CurveTheory.primeCartier C.dim h.normal Q),
    a,r⁻¹,ha,inv_ne_zero hr',fun R => ?_⟩
  obtain ⟨b,s,hb,hs,hs',hR⟩ := h.component R.val
  have hb' : b ≠ 0 := hb.choose_spec.2.1
  refine ⟨b,r*s⁻¹,hb,?_,mul_ne_zero hr' (inv_ne_zero hs'),?_⟩
  · have v := restrict_mul hr (restrict_inv hs hs')
    rw [inv_div,mul_comm (u/a),div_mul_div_cancel₀ h.nonzero] at v
    exact v
  rw [← mul_assoc,inv_mul_cancel₀ hr',one_mul,Finsupp.neg_apply,hQ,
    show ord R s⁻¹ = -ord R s from Scheme.ord_inv _ _,Int.cast_neg,hR R rfl]

theorem curve (hy : IsNormal Y.S) (hE : Cartier E) :
    ∃ D : Curve Y, D.Rational ∧ IsClosedImmersion D.f ∧
      degree D E = -1 ∧ ∀ y, D.f y ∈ Set.range C.j := by
  have := C.closed
  let D : Curve Y := ⟨C.Z,h.normal,C.dim,C.proj,C.j,C.kmap,by
    obtain ⟨a,b,hab⟩ := Dimension.CurveTheory.nonconstantIdentity C.dim
    exact ⟨a,b,fun e => hab (C.j.isClosedEmbedding.injective e)⟩⟩
  obtain ⟨Q,hQ⟩ := h.negative hE
  refine ⟨D,⟨t,h.parameter⟩,C.closed,?_,fun y => ⟨y,rfl⟩⟩
  rw [(degreeRestriction D E (realCartier hE) hy).2 (-Q.divisor)
    ⟨1,fun _ => 1,fun _ => E,fun _ => -Q.divisor,fun _ => hQ,by simp,by simp⟩]
  change total C.Z (-Q.divisor) = -1
  rw [map_neg]
  exact congrArg Neg.neg (Dimension.CurveTheory.primeTotal Q)
end Ratio
end BCHM.BB.Centres
end

/-! A smooth reduced exceptional prime which is Cartier of multiplicity
one forces regularity of the surface along it. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
  {a : Modification Y X} {x : X.S} {E : Divisor Y}

theorem TraceCurve.vanish (C : TraceCurve Y) (hy : IsNormal Y.S)
    (z : C.Z.S) (r : Y.S.presheaf.stalk (C.j z)) (hr : r ≠ 0) :
    C.j.stalkMap z r = 0 ↔
    1 ≤ ord C.prime (algebraMap _ Y.S.functionField r) := by
  have : IsDiscreteValuationRing (Y.S.presheaf.stalk (C.j (genericPoint C.Z.S))) := primeStalkDVR hy C.prime
  obtain ⟨u,hu,he⟩ := restrict_germ C.j z r
  have hn : u ≠ 0 := by
    intro hz
    apply Scheme.algebraMap_functionField_ne_zero hr
    rw [← hu,hz,map_zero]
  erw [← hu,ord,← Scheme.mem_maximalIdeal_iff_one_le_ord hn]
  have hc : ¬ IsUnit u ↔ C.j.stalkMap (genericPoint C.Z.S) u = 0 := by
    erw [C.kernel,not_not]
  change C.j.stalkMap z r = 0 ↔ ¬ IsUnit u
  rw [hc,he]
  exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm

theorem TraceCurve.principal (C : TraceCurve Y) (hy : IsNormal Y.S)
    (z : C.Z.S) (b : Y.S.presheaf.stalk (C.j z))
    (hb : LocalEquation C.prime.divisor (C.j z) (algebraMap _ Y.S.functionField b)) :
    RingHom.ker (C.j.stalkMap z).hom = Ideal.span {b} := by
  let R := Y.S.presheaf.stalk (C.j z)
  let g := algebraMap R Y.S.functionField
  obtain ⟨U,hu,hb',hU⟩ := hb
  have hQ : C.prime.val ∈ U :=
    ((genericPoint_specializes z).map C.j.continuous).mem_open U.isOpen hu
  have h1 : ord C.prime (g b) = 1 := by
    have hm := hU _ hQ
    rw [show C.prime.divisor C.prime = 1 by simp [Prime.divisor]] at hm
    exact_mod_cast hm.symm
  apply le_antisymm
  · intro r hr
    by_cases hz : r = 0
    · exact hz.symm ▸ Ideal.zero_mem _
    obtain ⟨V,hv,s,hs⟩ := Y.S.presheaf.exists_germ_eq r
    have : Nonempty V := ⟨⟨_,hv⟩⟩
    have hsec (P : Prime Y) (hp : P.val ∈ V) : 0 ≤ ord P (g r) := by
      have hm : algebraMap _ Y.S.functionField (Y.S.presheaf.germ V P.val hp s) = g r := by
        rw [Y.S.algebraMap_germ_eq_germToFunctionField hp,
          ← Y.S.algebraMap_germ_eq_germToFunctionField hv,hs]
      have hn := Scheme.algebraMap_functionField_ne_zero hz
      rw [← hm]
      apply Scheme.ord_algebraMap_nonneg
      exact fun he => hn (by rw [← hm,he,map_zero])
    obtain ⟨w,hw⟩ := germ_of_order_nonneg hy (V := U ⊓ V) ⟨hu,hv⟩ (g r / g b)
      (fun P hp => by
        rw [ord,Scheme.ord_div _ (Scheme.algebraMap_functionField_ne_zero hz) hb',sub_nonneg]
        by_cases hq : P = C.prime
        · subst P
          rw [show Scheme.ord (g b) C.prime.val = 1 from h1]
          exact (C.vanish hy z r hz).mp hr
        have h0 : ord P (g b) = 0 := by
          have hm := hU P hp.1
          rw [show C.prime.divisor P = 0 by simp [Prime.divisor,hq,Ne.symm hq]] at hm
          exact_mod_cast hm.symm
        rw [show Scheme.ord (g b) P.val = 0 from h0]
        exact hsec P hp.2)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨w,IsFractionRing.injective _ Y.S.functionField ?_⟩
    change g r = g (b*w)
    rw [map_mul,show g w = _ from hw,mul_div_cancel₀ _ hb']
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  exact (C.vanish hy z b (fun h => hb' (by rw [h,map_zero]))).mpr h1.ge

theorem TraceCurve.ambient (C : TraceCurve Y) (hy : IsNormal Y.S)
    (hn : IsNormal C.Z.S) (hc : Cartier C.prime.divisor) (z : C.Z.S)
    (hF : PointFrames a x C.prime.divisor) :
    IsRegularLocalRing (Y.S.presheaf.stalk (C.j z)) := by
  obtain ⟨b,hb,he,_⟩ := hF (C.j z)
  have h := C.principal hy z b he
  have := C.closed
  have hr := Products.regularCurve hn C.dim
  have := (((isRegular_tfae C.Z.S).out 1 2 rfl rfl).mp hr).2 z
  refine isRegularLocalRing_of_nonZeroDivisor _ b (mem_nonZeroDivisors_of_ne_zero hb) ?_
  rw [← h]
  exact IsRegularLocalRing.of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (f := (C.j.stalkMap z).hom)
      (C.j.stalkMap_surjective z)).symm

theorem TraceCurve.fibre (C : TraceCurve Y) (hy : IsNormal Y.S)
    (hF : PointFrames a x C.prime.divisor) (y : Y.S) (he : a.f y = x) :
    y ∈ Set.range C.j := by
  have := C.closed
  by_contra h
  let U : Y.S.Opens := ⟨(Set.range C.j)ᶜ,C.j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨b,hb,⟨V,hv,hb',hV⟩,hg⟩ := generator he hF
  obtain ⟨t,ht,ht'⟩ := germ_unit_of_order_zero hy (V := U ⊓ V) ⟨h,hv⟩ _ hb' (by
    intro P hP
    have hp : P ≠ C.prime := by
      rintro rfl
      exact hP.1 ⟨_,rfl⟩
    have hh := hV P hP.2
    simpa [Prime.divisor,hp,Ne.symm hp] using hh.symm)
  have hu' : IsUnit b := IsFractionRing.injective _ Y.S.functionField ht' ▸ ht
  have := atCentre_local a x y he
  have hle : (maximalIdeal _).map (atCentre a x y he) ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.mpr (fun r hr => map_nonunit _ r hr)
  rw [hg] at hle
  exact (hle (Ideal.subset_span (Set.mem_singleton b))) hu'

theorem offIso {U : X.S.Opens} (hi : IsIso (a.f ∣_ U)) (y : Y.S)
    (hy : a.f y ∈ U) : IsIso (a.f.stalkMap y) := by
  let z : (a.f ⁻¹ᵁ U).toScheme := ⟨y,hy⟩
  let j := (a.f ⁻¹ᵁ U).ι
  have hq : IsOpenImmersion (j ≫ a.f) := by
    rw [show j ≫ a.f = (a.f ∣_ U) ≫ U.ι from (morphismRestrict_ι _ _).symm]
    infer_instance
  have hjq : IsIso ((j ≫ a.f).stalkMap z) := inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hjq
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (a.f.stalkMap (j z)) (j.stalkMap z) inferInstance hjq

theorem TraceCurve.surface (C : TraceCurve Y) (hy : IsNormal Y.S)
    (hn : IsNormal C.Z.S) (hc : Cartier C.prime.divisor)
    (hF : PointFrames a x C.prime.divisor) (hX : IsRegular X.S)
    (hx : IsClosed ({x} : Set X.S))
    (hi : IsIso (a.f ∣_ (⟨{x}ᶜ,hx.isOpen_compl⟩ : X.S.Opens))) : IsRegular Y.S := by
  refine ((isRegular_tfae Y.S).out 2 1 rfl rfl).mp ⟨inferInstance,fun y => ?_⟩
  by_cases he : a.f y = x
  · obtain ⟨z,rfl⟩ := C.fibre hy hF y he
    exact C.ambient hy hn hc z hF
  have h := offIso hi y he
  have := (((isRegular_tfae X.S).out 1 2 rfl rfl).mp hX).2 (a.f y)
  exact IsRegularLocalRing.of_ringEquiv (asIso (a.f.stalkMap y)).commRingCatIsoToRingEquiv

end BCHM.BB.Centres
end
