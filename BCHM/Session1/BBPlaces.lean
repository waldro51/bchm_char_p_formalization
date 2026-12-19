module

public import BCHM.Session1.BBParameter
public import BCHM.Session1.BBSections
public import BCHM.Session1.PrincipalDegree
public import BCHM.Session2.ResolutionGraph
public import BCHM.Session3.Weil
public import BCHM.Session5.DimCurve
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE

/-! The places of a rational function field on a normal proper curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

theorem separated (X : Variety k) : X.S.IsSeparated := by
  have := X.quasiProjective.isSeparated
  rw [Scheme.isSeparated_iff, ← CategoryTheory.Limits.terminal.comp_from X.toSpec]
  infer_instance

theorem dominantStalk (X : Variety k) (x : X.S) :
    IsDominant (Spec.map (X.S.presheaf.stalkSpecializes (genericPoint_specializes x))) := by
  let i := algebraMap (X.S.presheaf.stalk x) X.F
  have hi : Function.Injective i := IsFractionRing.injective _ _
  constructor
  change DenseRange (PrimeSpectrum.comap i)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot _).mp hi]
  exact bot_le

theorem sameCentre (hx : IsNormal X.S) (P Q : Prime X) (h : ∀ t, ord P t = ord Q t) : P = Q := by
  have := primeStalkDVR hx P
  have := primeStalkDVR hx Q
  let A := X.S.presheaf.stalk P.val
  let B := X.S.presheaf.stalk Q.val
  let j := algebraMap A X.F
  let i := algebraMap B X.F
  have lift (s : A) : ∃ t : B, i t = j s := by
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := Q.val) _).mpr
    change 0 ≤ ord Q (j s)
    rw [← h]
    by_cases hs : s = 0
    · simp [j, hs, ord]
    exact Scheme.ord_algebraMap_nonneg hs
  choose f hf using lift
  have hi : Function.Injective i := IsFractionRing.injective _ _
  let φ : A →+* B :=
    { toFun := f
      map_zero' := hi (by simp [hf])
      map_one' := hi (by simp [hf])
      map_add' := fun a b => hi (by simp [hf])
      map_mul' := fun a b => hi (by simp [hf]) }
  have hlocal : IsLocalHom φ := by
    constructor
    intro s hu
    by_contra hs
    have hs' : s ≠ 0 := fun e => hu.ne_zero (by rw [e,map_zero])
    have hpos : 1 ≤ ord P (j s) :=
      (Scheme.mem_maximalIdeal_iff_one_le_ord hs').mp hs
    rw [h,← hf,ord,Scheme.ord_algebraMap_eq_zero_of_isUnit (show IsUnit (f s) from hu)] at hpos
    omega
  let m : A ⟶ B := CommRingCat.ofHom φ
  let b := X.S.presheaf.stalkSpecializes (genericPoint_specializes Q.val)
  have e : m ≫ b = X.S.presheaf.stalkSpecializes (genericPoint_specializes P.val) :=
    CommRingCat.hom_ext (RingHom.ext hf)
  have := separated X
  have := dominantStalk X Q.val
  have heq : Spec.map m ≫ X.S.fromSpecStalk P.val = X.S.fromSpecStalk Q.val := by
    apply ext_of_isDominant (Spec.map b)
    rw [← Spec.map_comp_assoc,e,Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _).symm
  have he' := congrArg (fun q : Spec B ⟶ X.S => q (IsLocalRing.closedPoint B)) heq
  have hm : IsLocalHom m.hom := hlocal
  change X.S.fromSpecStalk P.val (Spec.map m (IsLocalRing.closedPoint B)) =
    X.S.fromSpecStalk Q.val (IsLocalRing.closedPoint B) at he'
  erw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint, Scheme.fromSpecStalk_closedPoint] at he'
  exact Subtype.ext he'

theorem constantOrder (Q : Prime X) (c : k) : ord Q (algebraMap k X.F c) = 0 := by
  by_cases hc : c = 0
  · simp [hc,ord]
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
  exact Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr hc).map f.hom) (Opens.mem_top _)

theorem simpleOrder (hx : IsNormal X.S) (P : Prime X) : ∃ t, ord P t = 1 := by
  have := primeStalkDVR hx P
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
  exact ⟨_,Scheme.ord_algebraMap_irreducible ha⟩

def Parameter (X : Variety k) (t : X.F) : Prop :=
  ∀ u : X.F, ∃ p q : Polynomial k,
    Polynomial.aeval t q ≠ 0 ∧ u = Polynomial.aeval t p / Polynomial.aeval t q

variable [IsAlgClosed k]

theorem Parameter.induction {t : X.F} (ht : Parameter X t) (P : X.F → Prop)
    (hc : ∀ c, P (algebraMap k X.F c)) (hs : ∀ c, P (t + algebraMap k X.F c))
    (hm : ∀ x y, P x → P y → P (x*y))
    (hi : ∀ x, x ≠ 0 → P x → P x⁻¹) (u : X.F) : P u := by
  have hp (p : Polynomial k) : P (Polynomial.aeval t p) := by
    have h := IsAlgClosed.splits p
    unfold Polynomial.Splits at h
    induction h using Submonoid.closure_induction with
    | mem z hz =>
      rcases hz with ⟨a,rfl⟩|⟨a,rfl⟩
      · simpa using hc a
      · simpa using hs a
    | one => simpa using hc 1
    | mul p q _ _ a b => rw [map_mul];exact hm _ _ a b
  obtain ⟨p,q,hq,rfl⟩ := ht u
  rw [div_eq_mul_inv]
  exact hm _ _ (hp p) (hi _ hq (hp q))

theorem Parameter.nonscalar {t : X.F} (ht : Parameter X t) (hx : IsNormal X.S)
    (P : Prime X) : t ∉ Set.range (algebraMap k X.F) := by
  rintro ⟨a,rfl⟩
  obtain ⟨z,hz⟩ := simpleOrder hx P
  have h : z ∈ Set.range (algebraMap k X.F) := by
    apply ht.induction (fun z => z ∈ Set.range (algebraMap k X.F))
    · exact fun c => ⟨c,rfl⟩
    · exact fun c => ⟨_,map_add _ _ _⟩
    · rintro _ _ ⟨c,rfl⟩ ⟨d,rfl⟩;exact ⟨_,map_mul _ c d⟩
    · rintro _ _ ⟨c,rfl⟩;exact ⟨_,map_inv₀ _ c⟩
  obtain ⟨c,rfl⟩ := h
  rw [constantOrder] at hz
  exact zero_ne_one hz

theorem Parameter.shift {t : X.F} (ht : Parameter X t) (hx : IsNormal X.S)
    (P : Prime X) (a : k) : t + algebraMap k X.F a ≠ 0 :=
  fun h => ht.nonscalar hx P ⟨-a,by rw [map_neg,← eq_neg_of_add_eq_zero_left h]⟩

private theorem zeroIfAllZero {t : X.F} (ht : Parameter X t) (hx : IsNormal X.S)
    (P : Prime X) (m : ℤ) (h : ∀ a : k, m ∣ ord P (t + algebraMap k X.F a)) : m ∣ 1 := by
  obtain ⟨z,hz⟩ := simpleOrder hx P
  rw [← hz]
  apply ht.induction (fun a => m ∣ ord P a)
  · intro c; rw [constantOrder];exact dvd_zero _
  · exact h
  · intro x y ha hb
    by_cases he : x*y = 0
    · simp [he,ord]
    rw [ord,Scheme.ord_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)]
    exact dvd_add ha hb
  · intro x _ ha
    rw [ord,Scheme.ord_inv]
    exact dvd_neg.mpr ha

private theorem compareOrder (hx : IsNormal X.S) (P : Prime X) (x : X.F) (a : k)
    (h : x + algebraMap k X.F a ≠ 0) :
    min (ord P x) 0 ≤ ord P (x + algebraMap k X.F a) := by
  have := primeStalkDVR hx P
  have hv := Scheme.ord_add (x := P.val) h
  change min (ord P x) (ord P (algebraMap k X.F a)) ≤ _ at hv
  rwa [constantOrder] at hv

def signature (z : Option k) (a : k) : ℤ :=
  match z with
  | none => -1
  | some b => if a = b then 1 else 0

theorem Parameter.place {t : X.F} (ht : Parameter X t) (hx : IsNormal X.S)
    (P : Prime X) : ∃ z : Option k, ∀ a, ord P (t + algebraMap k X.F a) = signature z a := by
  have hn := ht.shift hx P
  by_cases h : ord P t < 0
  · have he (a : k) : ord P (t + algebraMap k X.F a) = ord P t := by
      have ht0 : t ≠ 0 := fun hz => by simpa [hz] using hn 0
      have hg := compareOrder hx P t a (hn a)
      have hv := compareOrder hx P (t + algebraMap k X.F a) (-a)
        (by simpa using ht0)
      rw [map_neg,add_neg_cancel_right] at hv
      omega
    have hm := zeroIfAllZero ht hx P (ord P t) (fun a => dvd_of_eq (he a).symm)
    have h' : ord P t = -1 := by
      obtain hm|hm := Int.isUnit_eq_one_or (isUnit_of_dvd_one hm) <;> omega
    exact ⟨none,fun a => (he a).trans h'⟩
  have hg (a) := (show (0:ℤ) ≤ min (ord P t) 0 from by omega).trans
    (compareOrder hx P t a (hn a))
  have he : ∃ a, 0 < ord P (t + algebraMap k X.F a) := by
    by_contra! hv
    have h0 := zeroIfAllZero ht hx P 0 (fun a => by rw [le_antisymm (hv a) (hg a)])
    exact zero_ne_one (zero_dvd_iff.mp h0).symm
  obtain ⟨b,hb⟩ := he
  have he' (a) (ha : a ≠ b) : ord P (t + algebraMap k X.F a) = 0 := by
    have := primeStalkDVR hx P
    have hdiff : t + algebraMap k X.F a + -(t + algebraMap k X.F b) = algebraMap k X.F (a-b) :=
      by rw [← sub_eq_add_neg,add_sub_add_left_eq_sub,map_sub]
    have hd := Scheme.ord_add (x := P.val) (show t + algebraMap k X.F a +
        -(t + algebraMap k X.F b) ≠ 0 from by rw [hdiff];exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (sub_ne_zero.mpr ha))
    rw [hdiff,Scheme.ord_neg] at hd
    change min (ord P _) (ord P _) ≤ ord P _ at hd
    rw [constantOrder] at hd
    have := hg a
    omega
  have hm := zeroIfAllZero ht hx P (ord P (t + algebraMap k X.F b)) (fun a => by
    by_cases h : a = b
    · rw [h]
    · rw [he' a h];exact dvd_zero _)
  refine ⟨some b,fun a => ?_⟩
  simp only [signature]
  split
  · subst a
    obtain hm|hm := Int.isUnit_eq_one_or (isUnit_of_dvd_one hm) <;> omega
  · exact he' _ ‹_›

theorem Parameter.placeInjective {t : X.F} (ht : Parameter X t) (hx : IsNormal X.S)
    (P Q : Prime X)
    (h : ∀ a, ord P (t + algebraMap k X.F a) = ord Q (t + algebraMap k X.F a)) : P = Q := by
  apply sameCentre hx
  refine ht.induction (fun x => ord P x = ord Q x) (fun c => by rw [constantOrder,constantOrder])
    h ?_ ?_
  · intro x y a b
    by_cases he : x*y = 0
    · simp [he,ord]
    have hx' := left_ne_zero_of_mul he
    have hy := right_ne_zero_of_mul he
    unfold ord at *
    rw [Scheme.ord_mul hx' hy,Scheme.ord_mul hx' hy,a,b]
  · intro x _ a
    unfold ord at *
    rw [Scheme.ord_inv,Scheme.ord_inv,a]

theorem signature_inj {z w : Option k} (h : ∀ a, signature z a = signature w a) : z = w := by
  cases z with
  | none =>
    cases w with
    | none => rfl
    | some a => specialize h a; simp [signature] at h
  | some b =>
    specialize h b
    cases w with
    | none => simp [signature] at h
    | some a => by_cases he : b = a <;> simp [signature,he] at *

theorem Parameter.places {t : X.F} (ht : Parameter X t) (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = 1) (P₀ : Prime X) :
    ∃ e : Prime X ≃ Option k, ∀ P a,
      ord P (t + algebraMap k X.F a) = signature (e P) a := by
  choose f hf using ht.place hx
  refine ⟨Equiv.ofBijective f ⟨fun P Q h => ht.placeInjective hx P Q fun a =>
    by rw [hf,hf,h], ?_⟩, hf⟩
  intro z
  by_contra h
  have he (P) : f P ≠ z := fun he => h ⟨P,he⟩
  apply ht.nonscalar hx P₀
  cases z with
  | none =>
    refine Dimension.CurveTheory.constantOfRegular hp hx t fun P => ?_
    have h0 := hf P 0
    rw [map_zero,add_zero] at h0
    rw [h0]
    cases hz : f P with
    | none => exact False.elim (he P hz)
    | some a => simp [signature];split <;> simp
  | some a =>
    obtain ⟨c,hc⟩ := Dimension.CurveTheory.constantOfRegular hp hx (t+algebraMap k X.F a)⁻¹
      (fun P => by
        rw [ord,Scheme.ord_inv,neg_nonneg]
        change ord P _ ≤ _
        rw [hf]
        cases hz : f P with
        | none => simp [signature]
        | some b => simp [signature,show a ≠ b from fun h => he P (by rw [hz,h])])
    exact ⟨c⁻¹-a,by rw [map_sub,map_inv₀,hc,inv_inv,add_sub_cancel_right]⟩

end BCHM.BB.Line
end

/-! Evaluating rational functions after specialization of finitely many constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line

section
variable {k F G R : Type u} [Field k] [Field F] [Field G] [CommRing R]
    [Algebra k R] [Algebra k F] [Algebra k G]

structure Partial (k F G : Type u) [Field k] [Field F] [Field G] [Algebra k F] [Algebra k G] where
  B : Subalgebra k F
  φ : B →ₐ[k] G
  place : ∀ x : B, φ x ≠ 0 → x.val⁻¹ ∈ B

def Partial.Rel (h : Partial k F G) (x : F) (y : G) : Prop :=
  ∃ p : h.B, p.val = x ∧ h.φ p = y

variable (h : Partial k F G)

theorem Partial.single {x y z} (hy : h.Rel x y) (hz : h.Rel x z) : y = z := by
  obtain ⟨p,hp,rfl⟩ := hy
  obtain ⟨q,hq,rfl⟩ := hz
  exact congrArg h.φ (Subtype.ext (hp.trans hq.symm))

theorem Partial.scalar (x : k) : h.Rel (algebraMap k F x) (algebraMap k G x) :=
  ⟨algebraMap k h.B x,rfl,h.φ.commutes x⟩

theorem Partial.plus {x y x' y'} (a : h.Rel x y) (b : h.Rel x' y') : h.Rel (x+x') (y+y') := by
  obtain ⟨p,rfl,rfl⟩ := a
  obtain ⟨q,rfl,rfl⟩ := b
  exact ⟨p+q,rfl,map_add _ _ _⟩

theorem Partial.times {x y x' y'} (a : h.Rel x y) (b : h.Rel x' y') :
    h.Rel (x*x') (y*y') := by
  obtain ⟨p,rfl,rfl⟩ := a
  obtain ⟨q,rfl,rfl⟩ := b
  exact ⟨p*q,rfl,map_mul _ _ _⟩

theorem Partial.inverse {x y} (a : h.Rel x y) (hy : y ≠ 0) : h.Rel x⁻¹ y⁻¹ := by
  obtain ⟨p,rfl,rfl⟩ := a
  let q : h.B := ⟨p.val⁻¹,h.place p hy⟩
  have hp : p.val ≠ 0 := fun hz => hy (by rw [show p = 0 from Subtype.ext hz,map_zero])
  refine ⟨q,rfl,?_⟩
  apply mul_left_cancel₀ hy
  rw [← map_mul,show p*q = 1 from Subtype.ext (mul_inv_cancel₀ hp),map_one,mul_inv_cancel₀ hy]

theorem partialFractions (f : R →ₐ[k] F) (g : R →ₐ[k] G) (hf : Function.Injective f) :
    ∃ h : Partial k F G, ∀ r, h.Rel (f r) (g r) := by
  let rel := fun x y => ∃ a b : R, g b ≠ 0 ∧ x * f b = f a ∧ y * g b = g a
  have hr (a) : rel (f a) (g a) := ⟨a,1,by simp,by simp,by simp⟩
  have hs {b} (hb : g b ≠ 0) : f b ≠ 0 :=
    (map_ne_zero_iff f hf).mpr (fun h => hb (by rw [h,map_zero]))
  have hsingle {x y z} (a : rel x y) (b : rel x z) : y = z := by
    obtain ⟨p,q,hq,hpq,hp⟩ := a
    obtain ⟨r,s,hu,hrs,hr⟩ := b
    have he : p*s = r*q := hf (by rw [map_mul,map_mul,← hpq,← hrs];ring)
    apply mul_right_cancel₀ (mul_ne_zero hq hu)
    rw [← mul_assoc,hp,mul_comm (g q),← mul_assoc,hr,← map_mul,← map_mul,he]
  have hadd {x y u v} (a : rel x y) (b : rel u v) : rel (x+u) (y+v) := by
    obtain ⟨p,q,hq,hpq,hp⟩ := a
    obtain ⟨r,s,hu,hrs,hr⟩ := b
    exact ⟨p*s+r*q,q*s,by rw [map_mul];exact mul_ne_zero hq hu,
      by rw [map_add,map_mul,map_mul,map_mul,← hpq,← hrs];ring,
      by rw [map_add,map_mul,map_mul,map_mul,← hp,← hr];ring⟩
  have hmul {x y u v} (a : rel x y) (b : rel u v) : rel (x*u) (y*v) := by
    obtain ⟨p,q,hq,hpq,hp⟩ := a
    obtain ⟨r,s,hu,hrs,hr⟩ := b
    exact ⟨p*r,q*s,by rw [map_mul];exact mul_ne_zero hq hu,
      by rw [map_mul,map_mul,← hpq,← hrs];ring,by rw [map_mul,map_mul,← hp,← hr];ring⟩
  have hconst (c : k) : rel (algebraMap k F c) (algebraMap k G c) := by
    simpa using hr (algebraMap k R c)
  have hz : rel 0 0 := by simpa using hconst 0
  have ho : rel 1 1 := by simpa using hconst 1
  let B : Subalgebra k F :=
    { carrier := {x | ∃ y, rel x y}
      zero_mem' := ⟨0,hz⟩
      one_mem' := ⟨1,ho⟩
      add_mem' := by rintro _ _ ⟨_,ha⟩ ⟨_,hb⟩;exact ⟨_,hadd ha hb⟩
      mul_mem' := by rintro _ _ ⟨_,ha⟩ ⟨_,hb⟩;exact ⟨_,hmul ha hb⟩
      algebraMap_mem' := fun c => ⟨_,hconst c⟩ }
  choose t ht using fun x : B => show ∃ y, rel x.val y from x.property
  let φ : B →ₐ[k] G :=
    { toFun := t
      map_zero' := hsingle (ht _) hz
      map_one' := hsingle (ht _) ho
      map_add' := fun x y => hsingle (ht _) (hadd (ht x) (ht y))
      map_mul' := fun x y => hsingle (ht _) (hmul (ht x) (ht y))
      commutes' := fun c => hsingle (ht _) (hconst c) }
  have hin (x : B) (hx : φ x ≠ 0) : x.val⁻¹ ∈ B := by
    obtain ⟨p,q,hq,he,hg⟩ := ht x
    have hp : g p ≠ 0 := hg ▸ mul_ne_zero hx hq
    have hv : x.val ≠ 0 := left_ne_zero_of_mul (he.symm ▸ hs hp)
    exact ⟨(t x)⁻¹,q,p,hp,by rw [← he,inv_mul_cancel_left₀ hv],
      by rw [← hg,inv_mul_cancel_left₀ (show t x ≠ 0 from hx)]⟩
  exact ⟨⟨B,φ,hin⟩,fun r => ⟨⟨_,_,hr r⟩,rfl,hsingle (ht _) (hr r)⟩⟩

end
section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k]

private theorem specializeRing (A : Finset Ω) :
    ∃ (B : Subalgebra k Ω) (ρ : B →ₐ[k] k), (∀ a ∈ A, a ∈ B) ∧
      ∀ a b : B, a.val ∈ A → b.val ∈ A → ρ a = ρ b → a = b := by
  let T := A ∪ (A ×ˢ A).image (fun p => (p.1 - p.2)⁻¹)
  let B := Algebra.adjoin k (T : Set Ω)
  have ht (a) (ha : a ∈ T) : a ∈ B := Algebra.subset_adjoin ha
  let s : T → B := fun a => ⟨a.val,ht _ a.property⟩
  let f := MvPolynomial.aeval (R := k) s
  have hf : Function.Surjective f := by
    intro b
    have h : b.val ∈ Algebra.adjoin k (Set.range (fun i : T => i.val)) := by
      rw [Subtype.range_coe_subtype]; exact b.property
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨p,hp⟩ := h
    refine ⟨p,Subtype.ext ?_⟩
    have e : B.val.comp f = MvPolynomial.aeval (R := k) (fun i : T => i.val) := by
      ext i; simp [f,s]
    exact (DFunLike.congr_fun e p).trans hp
  obtain ⟨I,hI,hfI⟩ := Ideal.exists_le_maximal (RingHom.ker f.toRingHom)
    (RingHom.ker_ne_top _)
  obtain ⟨x,hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal k hI
  let g := MvPolynomial.aeval (R := k) x
  have hg : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro p hp
    have h := hfI hp
    rw [hx] at h
    exact RingHom.mem_ker.mpr (h x rfl)
  let ρ := AlgHom.liftOfSurjective f hf g hg
  refine ⟨B,ρ,fun a ha => ht _ (Finset.mem_union_left _ ha),fun a b ha hb he => ?_⟩
  by_contra hne
  have hne' : a.val - b.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  let z : B := ⟨(a.val - b.val)⁻¹,ht _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(a.val,b.val),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))⟩
  have hv : (a-b)*z = 1 := Subtype.ext (mul_inv_cancel₀ hne')
  have h := congrArg ρ hv
  rw [map_mul,map_sub,he,sub_self,zero_mul,map_one] at h
  exact zero_ne_one h

variable {X : Variety k} {Y : Variety Ω}
attribute [local instance] Variety.scalars

theorem Parameter.transcendental {s : X.F} (hs : Parameter X s)
    (hx : IsNormal X.S) (P : Prime X) : Transcendental k s := by
  intro ha
  have hi := ha.isIntegral
  have hq := minpoly.aeval k s
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd,(minpoly.monic hi).leadingCoeff,
    Polynomial.C_1,one_mul,Polynomial.aeval_add,Polynomial.aeval_X,Polynomial.aeval_C] at hq
  exact hs.nonscalar hx P ⟨-(minpoly k s).coeff 0,by rw [map_neg,← eq_neg_of_add_eq_zero_left hq]⟩

variable [Algebra k Y.F] [IsScalarTower k Ω Y.F]

theorem specializeParameter [IsAlgClosed Ω] {t : Y.F}
    (ht : Parameter Y t) (hy : IsNormal Y.S) (P : Prime Y) (s : X.F) (A : Finset Ω) :
    ∃ (h : Partial k Y.F X.F) (ρ : Ω → k),
      ρ 0 = 0 ∧ Set.InjOn ρ A ∧ h.Rel t s ∧
      ∀ c ∈ A, h.Rel (algebraMap Ω Y.F c) (algebraMap k X.F (ρ c)) := by
  obtain ⟨B,g,hB,hg⟩ := specializeRing (k := k) (insert 0 A)
  let ρ : Ω → k := fun c => if h : c ∈ B then g ⟨c,h⟩ else 0
  have hρ (c) (hc : c ∈ B) : ρ c = g ⟨c,hc⟩ := dif_pos hc
  let u := (Polynomial.aeval (R := Ω) t).restrictScalars k
  let v := Polynomial.aeval (R := k) s
  let f : Polynomial B →ₐ[k] Y.F := u.comp (Polynomial.mapAlgHom B.val)
  let q : Polynomial B →ₐ[k] X.F := v.comp (Polynomial.mapAlgHom g)
  have hf : Function.Injective f :=
    (transcendental_iff_injective.mp (ht.transcendental hy P)).comp
      (Polynomial.map_injective _ Subtype.val_injective)
  obtain ⟨h,hh⟩ := partialFractions f q hf
  refine ⟨h,ρ,?_,?_,?_,fun c hc => ?_⟩
  · rw [hρ 0 B.zero_mem]
    exact map_zero g
  · intro a ha b hb he
    have ha' : a ∈ insert 0 A := Finset.mem_insert_of_mem ha
    have hb' : b ∈ insert 0 A := Finset.mem_insert_of_mem hb
    rw [hρ _ (hB _ ha'),hρ _ (hB _ hb')] at he
    exact congrArg Subtype.val (hg _ _ ha' hb' he)
  · simpa [f,q,u,v] using hh Polynomial.X
  · have hm := hB c (Finset.mem_insert_of_mem hc)
    rw [hρ _ hm]
    simpa [f,q,u,v] using hh (Polynomial.C (⟨c,hm⟩ : B))

end
end BCHM.BB.Line
end

/-! Matching the orders of finitely many functions on a rational curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {X : Variety k} {Y : Variety Ω}
attribute [local instance] Variety.scalars
variable [Algebra k Y.F] [IsScalarTower k Ω Y.F]

private def matchAt (A : Finset Ω) (ρ : Ω → k) (P : Option Ω) (Q : Option k) : Prop :=
  ∀ c ∈ A, signature P c = signature Q (ρ c)

private theorem matchAt.map (A : Finset Ω) (ρ : Ω → k) (hin : Set.InjOn ρ A)
    (P : Option Ω) (hp : ∀ a, P = some a → a ∈ A) : matchAt A ρ P (P.map ρ) := by
  intro c hc
  cases P with
  | none => rfl
  | some a =>
    have he : ρ c = ρ a ↔ c = a := ⟨hin hc (hp a rfl),congrArg ρ⟩
    simp [signature,he]

private theorem matchAt.outside [Infinite Ω] {A : Finset Ω} {ρ : Ω → k}
    (hin : Set.InjOn ρ A) (Q : Option k) :
    ∃ P, matchAt A ρ P Q ∧ ((∀ a, P = some a → a ∈ A) → P.map ρ = Q) := by
  cases Q with
  | none => exact ⟨none,fun _ _ => rfl,fun _ => rfl⟩
  | some b =>
    by_cases hb : b ∈ A.image ρ
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
      exact ⟨some a,matchAt.map _ _ hin _ (by simpa using ha),fun _ => rfl⟩
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset A
    refine ⟨some a,fun c hc => ?_,fun h => (ha (h a rfl)).elim⟩
    have hca : c ≠ a := fun h => ha (h ▸ hc)
    have hcb : ρ c ≠ b := fun h => hb (Finset.mem_image.mpr ⟨c,hc,h⟩)
    simp [signature,hca,hcb]

private def Transfers (t : Y.F) (s : X.F) (e : Prime Y ≃ Option Ω) (d : Prime X ≃ Option k)
    (A : Finset Ω) (x : Y.F) : Prop :=
  ∀ (h : Partial k Y.F X.F) (ρ : Ω → k), ρ 0 = 0 → 0 ∈ A → Set.InjOn ρ A → h.Rel t s →
    (∀ c ∈ A, h.Rel (algebraMap Ω Y.F c) (algebraMap k X.F (ρ c))) →
    ∃ y, h.Rel x y ∧ (x ≠ 0 → y ≠ 0) ∧
      ∀ P Q, matchAt A ρ (e P) (d Q) → ord P x = ord Q y

private theorem Transfers.mono {t : Y.F} {s : X.F} {e : Prime Y ≃ Option Ω} {d : Prime X ≃ Option k}
    {A B : Finset Ω} {x : Y.F} (hx : Transfers t s e d A x) (ha : 0 ∈ A) (hab : A ⊆ B) :
    Transfers t s e d B x := by
  intro h ρ hρ _ hi hr hg
  obtain ⟨y,hy,hne,he⟩ := hx h ρ hρ ha (hi.mono hab) hr (fun _ hc => hg _ (hab hc))
  exact ⟨y,hy,hne,fun P Q hm => he P Q (fun c hc => hm c (hab hc))⟩

variable [IsAlgClosed k] [IsAlgClosed Ω]

private theorem factors {t : Y.F} {s : X.F} (ht : Parameter Y t) (hs : Parameter X s)
    (hx : IsNormal X.S) (P₀ : Prime X) (e : Prime Y ≃ Option Ω) (d : Prime X ≃ Option k)
    (he : ∀ P a, ord P (t + algebraMap Ω Y.F a) = signature (e P) a)
    (hd : ∀ Q b, ord Q (s + algebraMap k X.F b) = signature (d Q) b) (x : Y.F) :
    ∃ A, 0 ∈ A ∧ Transfers t s e d A x := by
  apply ht.induction (fun z => ∃ A, 0 ∈ A ∧ Transfers t s e d A z)
  · intro c
    refine ⟨{0,c},by simp,fun h ρ hρ h0 hin _ hh =>
      ⟨_,hh c (by simp),?_,fun _ _ _ => by rw [constantOrder,constantOrder]⟩⟩
    intro hn hz
    have h : ρ c = 0 := (map_eq_zero_iff _ (RingHom.injective _)).mp hz
    exact hn (by rw [show c = 0 from hin (by simp) h0 (h.trans hρ.symm),map_zero])
  · intro c
    refine ⟨{0,c},by simp,fun h ρ _ _ _ hts hh =>
      ⟨_,h.plus hts (hh c (by simp)),fun _ => hs.shift hx P₀ _,fun P Q hm => ?_⟩⟩
    rw [he,hd]
    exact hm c (by simp)
  · rintro a b ⟨A,ha,ha'⟩ ⟨B,hb,hb'⟩
    refine ⟨A ∪ B,Finset.mem_union_left _ ha,fun h ρ hρ h0 hin hts hh => ?_⟩
    obtain ⟨u,hu,hu',hu''⟩ := ha'.mono ha Finset.subset_union_left h ρ hρ h0 hin hts hh
    obtain ⟨v,hv,hv',hv''⟩ := hb'.mono hb Finset.subset_union_right h ρ hρ h0 hin hts hh
    have heq := h.times hu hv
    by_cases hz : a*b = 0
    · rw [hz]
      exact ⟨0,by simpa using h.scalar 0,by simp,fun _ _ _ => by simp [ord]⟩
    have h1 := left_ne_zero_of_mul hz
    have h2 := right_ne_zero_of_mul hz
    refine ⟨u*v,heq,fun _ => mul_ne_zero (hu' h1) (hv' h2),fun P Q hm => ?_⟩
    rw [ord,ord,Scheme.ord_mul h1 h2,Scheme.ord_mul (hu' h1) (hv' h2)]
    exact congrArg₂ (· + ·) (hu'' _ _ hm) (hv'' _ _ hm)
  · rintro a hn ⟨A,hA,h⟩
    refine ⟨A,hA,fun g ρ hρ h0 hin hts hh => ?_⟩
    obtain ⟨u,hu,hu',hu''⟩ := h g ρ hρ h0 hin hts hh
    refine ⟨u⁻¹,g.inverse hu (hu' hn),fun _ => inv_ne_zero (hu' hn),fun P Q hm => ?_⟩
    rw [ord,ord,Scheme.ord_inv,Scheme.ord_inv]
    exact congrArg Neg.neg (hu'' P Q hm)

/-- Simultaneous specialization of a finite collection of rational functions.
Orders are preserved at all marked places. No new poles of a function
regular off the marked places are introduced. -/
theorem specializeFunctions {t : Y.F} {s : X.F} (ht : Parameter Y t) (hs : Parameter X s)
    (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = 1)
    (hy : IsNormal Y.S) (hp' : IsHProjective Y.toSpec) (hd' : topologicalKrullDim Y.S = 1)
    (P₀ : Prime X) (Q₀ : Prime Y) (S : Finset (Prime Y)) (V : Finset Y.F) :
    ∃ (h : Partial k Y.F X.F) (ι : S ↪ Prime X), (∀ x ∈ V, x ∈ h.B) ∧
      ∀ x : h.B, x.val ∈ V →
        (x.val ≠ 0 → h.φ x ≠ 0) ∧
        (x.val ∈ Set.range (algebraMap Ω Y.F) → h.φ x ∈ Set.range (algebraMap k X.F)) ∧
        (∀ P : S, ord P.val x.val = ord (ι P) (h.φ x)) ∧
        ((∀ P ∉ S, 0 ≤ ord P x.val) → ∀ Q ∉ Set.range ι, 0 ≤ ord Q (h.φ x)) := by
  obtain ⟨e,he⟩ := ht.places hy hp' hd' Q₀
  obtain ⟨d,hd⟩ := hs.places hx hp hd P₀
  choose T hT hg using factors ht hs hx P₀ e d he hd
  let u := fun P => (e P).getD 0
  let c := fun x : Y.F =>
    if h : x ∈ Set.range (algebraMap Ω Y.F) then h.choose else 0
  let A := insert 0 (S.image u ∪ V.image c ∪ V.biUnion T)
  have hA0 : 0 ∈ A := Finset.mem_insert_self _ _
  have hS (P : S) (a) (ha : e P.val = some a) : a ∈ A := by
    have h : u P.val = a := by simp [u,ha]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_,P.property,h⟩)))
  have hc (x) (hx : x ∈ V) : c x ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have hv (x) (hx : x ∈ V) : T x ⊆ A := fun _ hz => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,hz⟩))
  obtain ⟨h,ρ,hρ,hin,hs',hh⟩ := specializeParameter ht hy Q₀ s A
  let i := fun P : S => d.symm ((e P.val).map ρ)
  have hi : Function.Injective i := by
    intro P Q heq
    have h1 := d.symm.injective heq
    apply Subtype.ext
    apply e.injective
    cases hP : e P.val <;> cases hQ : e Q.val <;> simp [hP,hQ] at h1 ⊢
    exact hin (hS P _ hP) (hS Q _ hQ) h1
  let ι : S ↪ Prime X := ⟨i,hi⟩
  have ht' (x) (hx : x ∈ V) :=
    (hg x).mono (hT _) (hv x hx) h ρ hρ hA0 hin hs' hh
  refine ⟨h,ι,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨_,⟨p,rfl,_⟩,_⟩ := ht' x hx
    exact p.property
  obtain ⟨y,hy,hne,ho⟩ := ht' x.val hx
  have hit : h.Rel x.val (h.φ x) := ⟨x,rfl,rfl⟩
  rw [h.single hit hy]
  refine ⟨hne,?_,?_,?_⟩
  · intro hu
    have heq : algebraMap Ω Y.F (c x.val) = x.val := by
      unfold c
      rw [dif_pos hu]
      exact hu.choose_spec
    have hb := hh _ (hc _ hx)
    rw [heq] at hb
    exact ⟨_,h.single hb hy⟩
  · intro P
    apply ho
    change matchAt A ρ (e P.val) (d (d.symm ((e P.val).map ρ)))
    rw [d.apply_symm_apply]
    exact matchAt.map _ _ hin _ (hS P)
  intro hr Q hQ
  obtain ⟨p,hp,hp'⟩ := matchAt.outside hin (d Q)
  let P := e.symm p
  have hp0 : e P = p := e.apply_symm_apply p
  have hpn : P ∉ S := by
    intro hn
    apply hQ
    refine ⟨⟨P,hn⟩,d.injective ?_⟩
    change d (d.symm ((e P).map ρ)) = _
    rw [d.apply_symm_apply,hp0]
    exact hp' (fun a h => hS ⟨P,hn⟩ _ (hp0.trans h))
  rw [← ho P Q (hp0.symm ▸ hp)]
  exact hr P hpn

end BCHM.BB.Line
end

/-! The smooth proper model of a purely transcendental field in one variable. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

theorem hasPrime (hd : topologicalKrullDim X.S = 1) : Nonempty (Prime X) := by
  have he : ∃ p : X.S, p ≠ genericPoint X.S := by
    by_contra! h
    have : Subsingleton X.S := ⟨fun y z => (h y).trans (h z).symm⟩
    rw [topologicalKrullDim,Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
      Order.krullDim_eq_zero] at hd
    exact zero_ne_one hd
  obtain ⟨p,hp⟩ := he
  have hlt : p < genericPoint X.S := by
    have h := genericPoint_specializes p
    exact ⟨Scheme.le_iff_specializes.mpr h,fun g =>
      hp (h.antisymm (Scheme.le_iff_specializes.mp g)).eq.symm⟩
  have hle : (Order.coheight p : WithBot ℕ∞) ≤ 1 := by
    rw [← hd, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  exact ⟨p,le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩

theorem genericScalars (X : Variety k) :
    X.S.fromSpecStalk (genericPoint X.S) ≫ X.toSpec =
      Spec.map (CommRingCat.ofHom (algebraMap k X.F)) := by
  conv_lhs =>
    rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem rationalModel (k : Type u) [Field k] :
    ∃ (T : Variety k) (t : T.F), IsNormal T.S ∧ IsHProjective T.toSpec ∧
      topologicalKrullDim T.S = 1 ∧ Parameter T t := by
  let R := Polynomial k
  let A := Spec (CommRingCat.of R)
  let p := RingHom.ker (Polynomial.evalRingHom (0 : k))
  have hmax : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun a => ⟨Polynomial.C a,Polynomial.eval_C⟩)
  have hne : p ≠ ⊥ := by
    intro he
    have h : Polynomial.X ∈ p := RingHom.mem_ker.mpr Polynomial.eval_X
    rw [he,Ideal.mem_bot] at h
    exact Polynomial.X_ne_zero h
  obtain ⟨X,j,_,hp,hj,hk,_⟩ := twoPoints (k := k) (B := R) ⟨p,hmax.isPrime⟩ hmax hne
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have hdom : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  have hd : topologicalKrullDim X.S = 1 := by
    rw [topologicalKrullDim_eq_of_isOpen k X.S X.toSpec (Set.range j)
      j.isOpenEmbedding.isOpen_range (Set.range_nonempty j),
      ← j.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum (Polynomial k)) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,zero_add]
  obtain ⟨T,a,hn,_⟩ := Resolution.normalization X
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have ht : topologicalKrullDim T.S = 1 := by
    rw [a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap,hd]
  have hpt : IsHProjective T.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 hp
  have he : Function.Bijective (functionFieldMap j) := by
    unfold functionFieldMap
    exact ConcreteCategory.bijective_of_isIso _
  let e : X.F ≃+* A.functionField := RingEquiv.ofBijective (functionFieldMap j) he
  let v : T.F ≃+* A.functionField := a.pull.symm.trans e
  letI : Algebra R A.functionField := (StructureSheaf.toStalk R (genericPoint A)).hom.toAlgebra
  have : IsFractionRing R A.functionField := functionField_isFractionRing_of_affine (.of R)
  let ι := algebraMap R A.functionField
  have heq (c : k) : v (algebraMap k T.F c) = ι (algebraMap k R c) := by
    have h1 : Spec.map (CommRingCat.ofHom a.pull.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k X.F)) =
        Spec.map (CommRingCat.ofHom (algebraMap k T.F)) := by
      rw [← genericScalars,← genericScalars,← Category.assoc,← a.generic,Category.assoc,a.projective.2]
    rw [← Spec.map_comp] at h1
    have h2 : Spec.map (CommRingCat.ofHom (functionFieldMap j)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k X.F)) =
        Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
      rw [← genericScalars,← Category.assoc,functionFieldMap_fromSpecStalk,Category.assoc,hk,
        Spec.fromSpecStalk_eq']
      rfl
    rw [← Spec.map_comp,← Spec.map_comp] at h2
    have h3 : a.pull (algebraMap k X.F c) = algebraMap k T.F c :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h1)) c
    rw [← h3,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h2)) c
  let t : T.F := v.symm (ι Polynomial.X)
  have hv (p : Polynomial k) : v (Polynomial.aeval t p) = ι p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,
        Polynomial.aeval_X,map_mul,map_pow,heq,show v t = _ from v.apply_symm_apply _,
        map_mul,map_pow]
      rfl
  refine ⟨T,t,hn,hpt,ht,fun z => ?_⟩
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective R (v z)
  exact ⟨p,q,fun hz => (IsFractionRing.injective R A.functionField).ne (mem_nonZeroDivisors_iff_ne_zero.mp hq)
    (by rw [← hv,hz,map_zero,map_zero]),v.injective (by rw [map_div₀,hv,hv]; exact h.symm)⟩

theorem pullbackNormal [IsAlgClosed k] (hx : IsNormal X.S) (Ω : Type u) [Field Ω] [Algebra k Ω] :
    IsNormal (CategoryTheory.Limits.pullback X.toSpec
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) := by
    have hb := geometricallyNormal_tfae k X.S X.toSpec
    dsimp only at hb
    have hb' := hb.out 4 2
    refine hb'.mp ?_ Ω
    intro L _ _ _ _
    have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
    have : IsIso (CommRingCat.ofHom (algebraMap k L)) :=
      (RingEquiv.ofBijective (algebraMap k L)
        ⟨FaithfulSMul.algebraMap_injective k L,
          IsPurelyInseparable.surjective_algebraMap_of_isSeparable k L⟩).toCommRingCatIso.isIso_hom
    exact isNormal_of_iso (asIso (CategoryTheory.Limits.pullback.fst X.toSpec
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))))

theorem normalExtension [IsAlgClosed k] (hx : IsNormal X.S)
    {Ω : Type u} [Field Ω] [Algebra k Ω] {Y : Variety Ω}
    (f : Y.S ⟶ X.S) (hf : IsPullback f Y.toSpec X.toSpec
      (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) : IsNormal Y.S := by
  have h := pullbackNormal hx Ω
  exact isNormal_of_iso hf.isoPullback

end BCHM.BB.Line
end
