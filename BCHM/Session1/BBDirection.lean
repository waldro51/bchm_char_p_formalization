module

public import BCHM.Session1.BBAdvance
public import BCHM.Session1.BBMarks
public import BCHM.Session1.BBPointModel
import BCHM.Session2.ResolutionPlace
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.Ring
public import StacksFrontier.AlgebraicGeometry.HProjective.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! Initial forms at a smooth point, read on the exceptional curve. -/
@[expose] public noncomputable section
open IsLocalRing Polynomial
open scoped Classical Pointwise
universe u
namespace BCHM.BB.Centres
variable {k R B K : Type u} [Field k] [CommRing R] [CommRing B] [Field K]
  [IsLocalRing R] [IsLocalRing B] [Algebra k K]

def monomial2 (u v : R) (n : ℕ) (i : Fin (n+1)) : R := u^(n-i.val) * v^i.val

theorem powers {u v : R} (h : maximalIdeal R = Ideal.span {u,v}) (n : ℕ) :
    maximalIdeal R ^ n = Ideal.span (Set.range (monomial2 u v n)) := by
  induction n with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,eq_comm,Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0,by simp [monomial2]⟩
  | succ n ih =>
    apply le_antisymm
    · rw [pow_succ,ih,h,Ideal.span_mul_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨_,⟨i,rfl⟩,_,(rfl|rfl),rfl⟩
      · refine Ideal.subset_span ⟨i.castSucc,?_⟩
        have h₁ : n+1-i.val = n-i.val+1 := by omega
        simp only [monomial2,Fin.val_castSucc,h₁,pow_succ]
        ring
      refine Ideal.subset_span ⟨i.succ,?_⟩
      simp only [monomial2,Fin.val_succ,Nat.add_sub_add_right,pow_succ]
      ring
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hu : u ∈ maximalIdeal R := h.symm ▸ Ideal.subset_span (by simp)
    have hv : v ∈ maximalIdeal R := h.symm ▸ Ideal.subset_span (by simp)
    have h₁ := Ideal.mul_mem_mul (Ideal.pow_mem_pow hu (n+1-i.val)) (Ideal.pow_mem_pow hv i.val)
    rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] at h₁
    exact h₁

theorem orderExists [IsNoetherianRing R] {x : R} (hx : x ≠ 0) :
    ∃ n : ℕ, x ∈ maximalIdeal R ^ n ∧ x ∉ maximalIdeal R ^ (n+1) := by
  by_contra! h
  have hg (n : ℕ) : x ∈ maximalIdeal R ^ n := by
    induction n with
    | zero => simp
    | succ n ih => exact h n ih
  have he := (Submodule.mem_iInf _).mpr hg
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at he
  exact hx he

theorem coeff_zero (t : K) (ht : Transcendental k t) {n : ℕ} (c : Fin (n+1) → k)
    (he : ∑ i, algebraMap k K (c i) * t ^ i.val = 0) :
    ∀ i, c i = 0 := by
  let p : Polynomial k := ∑ i, C (c i) * Polynomial.X ^ i.val
  have hp : p = 0 := transcendental_iff.mp ht _ (by
    simpa only [p,map_sum,map_mul,aeval_C,map_pow,aeval_X] using he)
  intro i
  have h := congrArg (fun p : Polynomial k => p.coeff i.val) hp
  simpa [p,Polynomial.coeff_sum,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,← Fin.ext_iff] using h

structure Direction (k : Type u) [Field k] (φ : R →+* B) (ψ : B →+* K)
    [Algebra k K] (u v : R) (z : B) : Prop where
  gen : maximalIdeal R = Ideal.span {u,v}
  ratio : φ v = φ u * z
  closed : ∀ r, ∃ c : k, ψ (φ r) = algebraMap k K c
  kernel : ∀ r, ψ (φ r) = 0 ↔ r ∈ maximalIdeal R
  unit : ∀ b, IsUnit b ↔ ψ b ≠ 0
  trans : Transcendental k (ψ z)

namespace Direction
variable {u v : R} {φ : R →+* B} {ψ : B →+* K} {z : B}
  (h : Direction k φ ψ u v z)
include h

theorem lead {n : ℕ} {x : R} (hx : x ∈ maximalIdeal R ^ n)
    (hx' : x ∉ maximalIdeal R ^ (n+1)) :
    ∃ b : B, IsUnit b ∧ φ x = φ u ^ n * b ∧
      ∃ p : Polynomial k, ψ b = aeval (ψ z) p := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp (powers h.gen n ▸ hx)
  let b := ∑ i, φ (a i) * z ^ i.val
  choose c hc using fun i => h.closed (a i)
  have hb : ψ b = ∑ i, algebraMap k K (c i) * ψ z ^ i.val := by
    simp only [b,map_sum,map_mul,map_pow,hc]
  refine ⟨b,(h.unit _).mpr ?_,?_,∑ i, C (c i) * Polynomial.X ^ i.val,?_⟩
  · intro he
    have hn := coeff_zero _ h.trans c (hb.symm.trans he)
    apply hx'
    rw [← ha,pow_succ']
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_mul
    · rw [← h.kernel,hc,hn,map_zero]
    rw [powers h.gen n]
    exact Ideal.subset_span (Set.mem_range_self i)
  · rw [← ha,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : φ u ^ (n-i.val) * φ u ^ i.val = φ u ^ n := by
      rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
    simp only [monomial2,map_mul,map_pow,h.ratio,mul_pow]
    change _ = φ u ^ n * (φ (a i) * z ^ i.val)
    rw [← h₁]
    ring
  simp only [hb,map_sum,map_mul,aeval_C,map_pow,aeval_X]

end Direction
end BCHM.BB.Centres
end

/-! The exceptional valuation and exceptional residue parameter. -/
@[expose] public noncomputable section
open IsLocalRing Polynomial
open scoped Classical
universe u
namespace BCHM.BB.Centres.Direction
variable {k R B K : Type u} [Field k] [CommRing R] [CommRing B] [Field K]
  [IsLocalRing R] [IsLocalRing B] [Algebra k K] [IsNoetherianRing R] [IsDomain B]
  {u v : R} {φ : R →+* B} {ψ : B →+* K} {z : B}
  (h : Direction k φ ψ u v z)
include h

theorem nonunit : ¬ IsUnit (φ u) := by
  rw [h.unit,not_not,h.kernel,h.gen]
  exact Ideal.subset_span (by simp)

theorem fraction (hu : φ u ≠ 0) (b : B) (hb : b ≠ 0)
    (hf : ∃ x y, φ y ≠ 0 ∧ φ x = b * φ y) :
    ∃ n : ℕ, ∃ w w' : B, IsUnit w ∧ IsUnit w' ∧ φ u ^ n * w = b * w' ∧
      (∃ p : Polynomial k, ψ w = aeval (ψ z) p) ∧
      (∃ q : Polynomial k, ψ w' = aeval (ψ z) q) := by
  obtain ⟨x,y,hy,he⟩ := hf
  have hx : φ x ≠ 0 := he.symm ▸ mul_ne_zero hb hy
  obtain ⟨n,hx,hx'⟩ := orderExists (show x ≠ 0 from fun e => hx (by rw [e,map_zero]))
  obtain ⟨m,hy,hy'⟩ := orderExists (show y ≠ 0 from fun e => hy (by rw [e,map_zero]))
  obtain ⟨w,hw,hw',hp⟩ := h.lead hx hx'
  obtain ⟨w',hw₁,hw'₁,hq⟩ := h.lead hy hy'
  rw [hw',hw'₁] at he
  have hle : m ≤ n := by
    by_contra! hn
    obtain ⟨r,hr⟩ : ∃ r, m = n+1+r := Nat.exists_eq_add_of_le hn
    rw [hr,pow_add,pow_succ] at he
    have he' : w = φ u * (b * (φ u ^ r * w')) :=
      mul_left_cancel₀ (pow_ne_zero n hu) (he.trans (by ring))
    rw [he'] at hw
    exact h.nonunit (isUnit_of_mul_isUnit_left hw)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hle
  rw [hr,pow_add] at he
  exact ⟨r,w,w',hw,hw₁,mul_left_cancel₀ (pow_ne_zero m hu)
    ((mul_assoc _ _ _).symm.trans (he.trans (by ring))),hp,hq⟩

theorem uniformizer (hu : φ u ≠ 0)
    (hf : ∀ b, ∃ x y, φ y ≠ 0 ∧ φ x = b * φ y)
    {b : B} (hb : Irreducible b) : Irreducible (φ u) := by
  obtain ⟨n,w,w',hw,hw',he,_,_⟩ := h.fraction hu b hb.ne_zero (hf b)
  have hd : φ u ∣ b := by
    rw [← IsUnit.dvd_mul_right hw',← he]
    cases n with
    | zero =>
      rw [pow_zero,one_mul] at he
      rw [he] at hw
      exact False.elim (hb.not_isUnit (isUnit_of_mul_isUnit_left hw))
    | succ n => exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨t,ht⟩ := hd
  have ht' := (hb.isUnit_or_isUnit ht).resolve_left h.nonunit
  rw [ht] at hb
  exact (irreducible_mul_isUnit ht').mp hb

theorem parameter (hu : φ u ≠ 0)
    (hf : ∀ b, ∃ x y, φ y ≠ 0 ∧ φ x = b * φ y)
    (hs : Function.Surjective ψ) (t : K) :
    ∃ p q : Polynomial k, aeval (ψ z) q ≠ 0 ∧
      t = aeval (ψ z) p / aeval (ψ z) q := by
  by_cases ht : t = 0
  · exact ⟨0,1,by simp,by simp [ht]⟩
  obtain ⟨b,rfl⟩ := hs t
  obtain ⟨n,w,w',hw,hw',he,⟨p,hp⟩,⟨q,hq⟩⟩ :=
    h.fraction hu b ((h.unit _).mpr ht).ne_zero (hf b)
  have hn : n = 0 := by
    by_contra hn
    have hv := ((h.unit _).mpr ht).mul hw'
    rw [← he] at hv
    exact h.nonunit ((isUnit_pow_iff hn).mp (isUnit_of_mul_isUnit_left hv))
  rw [hn,pow_zero,one_mul] at he
  refine ⟨p,q,by rw [← hq];exact (h.unit _).mp hw',?_⟩
  rw [← hp,← hq,eq_div_iff ((h.unit _).mp hw'),he,map_mul]

end BCHM.BB.Centres.Direction
end

/-! Completing a local generator of the exceptional divisor to a system of
parameters at the centre. -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical Pointwise
universe u
namespace BCHM.BB.Centres
variable {R B : Type u} [CommRing R] [CommRing B] [IsLocalRing R] [IsLocalRing B]

theorem twoParameters [IsRegularLocalRing R] (hd : ringKrullDim R = 2) :
    ∃ u v : R, maximalIdeal R = Ideal.span {u,v} := by
  obtain ⟨S,hc,hS⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (maximalIdeal R).fg_of_isNoetherianRing
  have hh : (S.card : WithBot ℕ∞) = 2 := by
    rw [hc,IsRegularLocalRing.spanFinrank_maximalIdeal,hd]
  obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp (show S.card = 2 by exact_mod_cast hh)
  exact ⟨u,v,by simpa [Ideal.span] using hS.symm⟩

theorem span_swap {u p q a b : R} (hm : u ∈ maximalIdeal R)
    (hp : maximalIdeal R = Ideal.span {p,q})
    (h : a*p+b*q = u) (ha : IsUnit a) : maximalIdeal R = Ideal.span {u,q} := by
  have hq : q ∈ maximalIdeal R := hp.symm ▸ Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [hp]
    apply Ideal.span_le.mpr
    rintro _ (rfl|rfl)
    · obtain ⟨a,rfl⟩ := ha
      refine Ideal.mem_span_pair.mpr ⟨↑(a⁻¹),-↑(a⁻¹)*b,?_⟩
      rw [← h,mul_add,← mul_assoc,Units.inv_mul,one_mul]
      ring
    exact Ideal.subset_span (by simp)
  apply Ideal.span_le.mpr
  rintro _ (rfl|rfl)
  · exact hm
  exact hq

theorem complement [IsDomain B] [IsRegularLocalRing R] (hd : ringKrullDim R = 2)
    (φ : R →+* B) (hφ : IsLocalHom φ) {u : R} (hu : u ∈ maximalIdeal R)
    (hn : φ u ≠ 0) (hg : (maximalIdeal R).map φ = Ideal.span {φ u}) :
    ∃ v, maximalIdeal R = Ideal.span {u,v} := by
  obtain ⟨p,q,hp⟩ := twoParameters hd
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (hp ▸ hu)
  have hdv (r : R) (hr : r ∈ maximalIdeal R) : φ u ∣ φ r :=
    Ideal.mem_span_singleton.mp (hg ▸ Ideal.mem_map_of_mem φ hr)
  obtain ⟨c,hc⟩ := hdv p (hp.symm ▸ Ideal.subset_span (by simp))
  obtain ⟨d,hD⟩ := hdv q (hp.symm ▸ Ideal.subset_span (by simp))
  have he : φ a*c + φ b*d = 1 := by
    apply mul_left_cancel₀ hn
    rw [mul_one]
    have h := congrArg φ hab
    rw [map_add,map_mul,map_mul,hc,hD] at h
    exact (show φ u * (φ a * c + φ b * d) = _ by ring).trans h
  by_cases ha : IsUnit a
  · exact ⟨q,span_swap hu hp hab ha⟩
  have hb : IsUnit b := by
    by_contra hb
    have h₁ : φ a ∈ maximalIdeal B := map_nonunit φ a ha
    have h₂ : φ b ∈ maximalIdeal B := map_nonunit φ b hb
    have hh := (maximalIdeal B).add_mem ((maximalIdeal B).mul_mem_right c h₁)
      ((maximalIdeal B).mul_mem_right d h₂)
    rw [he] at hh
    exact hh isUnit_one
  exact ⟨p,span_swap hu (by rw [hp,Set.pair_comm]) ((add_comm _ _).trans hab) hb⟩
end BCHM.BB.Centres
end

/-! The integral curve carried by a prime and the local generators of
the inverse image of the point ideal along it. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line IsLocalRing
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z : Variety k}
  {a : Modification Y X} {x : X.S} {E : Divisor Y}

structure TraceCurve (Y : Variety k) where
  Z : Variety k
  j : Z.S ⟶ Y.S
  closed : IsClosedImmersion j
  proj : IsHProjective Z.toSpec
  kmap : j ≫ Y.toSpec = Z.toSpec
  dim : topologicalKrullDim Z.S = 1
  height : Order.coheight (j (genericPoint Z.S)) = 1

def TraceCurve.prime (C : TraceCurve Y) : Prime Y := ⟨_,C.height⟩

theorem traceCurve (hd : topologicalKrullDim Y.S = 2) (hp : IsHProjective Y.toSpec)
    (Q : Prime Y) : ∃ C : TraceCurve Y, C.prime = Q := by
  have := Y.locallyFiniteType
  let V := Closeds.closure ({Q.val} : Set Y.S)
  let I := Scheme.IdealSheafData.vanishingIdeal V
  let j := I.subschemeι
  have he : Set.range j = closure ({Q.val} : Set Y.S) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
      (he.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  have hi := Resolution.finiteProjective (X := Y) j
  let Z : Variety k := ⟨I.subscheme,j ≫ Y.toSpec,Resolution.quasiProjective_comp (X := Y) j hi⟩
  have hdim : topologicalKrullDim Z.S = 1 := by
    refine (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq.trans ?_
    rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y.S Y.toSpec Q.val,
      topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y.S Y.toSpec Q.val,
      ← topologicalKrullDim_closure_singleton_eq_trdeg k Y.S Y.toSpec Q.val,
      ringKrullDim_stalk_eq_coheight,Q.property] at hd
    norm_num at hd
    have aux (d : WithBot ℕ∞) (h : d+1 = 2) : d = 1 := by
      obtain _ | d := d
      · change (⊥ : WithBot ℕ∞) + 1 = 2 at h
        simp at h
      have h' : d + 1 = 1 + (1 : ℕ∞) := by
        apply WithBot.coe_eq_coe.mp
        rw [WithBot.coe_add,WithBot.coe_one,one_add_one_eq_two]
        exact h
      have : d = 1 := le_antisymm ((ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp h'.le)
        ((ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp h'.ge)
      rw [this]
      exact WithBot.coe_one
    exact aux _ hd
  have hη : j (genericPoint Z.S) = Q.val := by
    obtain ⟨z,hz⟩ := he.ge (subset_closure (Set.mem_singleton Q.val))
    have h₁ : Q.val ⤳ j (genericPoint Z.S) :=
      specializes_iff_mem_closure.mpr (he.le ⟨_,rfl⟩)
    have h₂ := (genericPoint_specializes z).map j.continuous
    rw [hz] at h₂
    exact (h₂.antisymm h₁).eq
  exact ⟨⟨Z,j,inferInstance,IsProjectiveMorphism.comp hi hp,rfl,hdim,
    by rw [hη];exact Q.property⟩,Subtype.ext hη⟩

theorem TraceCurve.outside (C : TraceCurve Y)
    (U : Y.S.Opens) (hu : IsAffineOpen U) : ∃ y, C.j y ∉ U := by
  by_contra! hm
  have hf : Set.range C.j ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hm x
  let g := IsOpenImmersion.lift U.ι C.j hf
  have hg : g ≫ U.ι = C.j := IsOpenImmersion.lift_fac _ _ _
  let f := (Scheme.ΓSpecIso (.of k)).inv ≫ C.Z.toSpec.appTop
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective _).mpr
    (Dimension.CurveTheory.properScalars C.proj)
  obtain ⟨x,y,he⟩ := Dimension.CurveTheory.nonconstantIdentity C.dim
  have := C.closed
  apply he
  apply C.j.isClosedEmbedding.injective
  rw [← hg,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
  apply congrArg U.ι
  have hh : C.Z.S.toSpecΓ x = C.Z.S.toSpecΓ y :=
    (Spec.map f).homeomorph.injective (Subsingleton.elim _ _)
  have : IsAffine U.toScheme := hu
  apply U.toScheme.toSpecΓ.homeomorph.injective
  change U.toScheme.toSpecΓ (g x) = U.toScheme.toSpecΓ (g y)
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,Scheme.toSpecΓ_naturality,
    Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hh]

theorem atCentre_injective (a : Modification Y X) (x : X.S) (y : Y.S) (he : a.f y = x) :
    Function.Injective (atCentre a x y he) := by
  intro b c h
  apply IsFractionRing.injective _ X.S.functionField
  apply a.pull.injective
  rw [← atCentre_comm a x y he,← atCentre_comm a x y he,h]

theorem atCentre_fractions (a : Modification Y X) (x : X.S) (y : Y.S) (he : a.f y = x)
    (b : Y.S.presheaf.stalk y) :
    ∃ r s, atCentre a x y he s ≠ 0 ∧ atCentre a x y he r = b * atCentre a x y he s := by
  subst x
  obtain ⟨r,s,hs,he⟩ := Resolution.stalk_fractions a y b
  exact ⟨r,s,hs,he.trans (mul_comm _ _)⟩

theorem generizes {y z : Y.S} (hy : a.f y = x) (hz : a.f z = x) (h : z ⤳ y)
    (t : X.S.presheaf.stalk x)
    (hg : (IsLocalRing.maximalIdeal _).map (atCentre a x y hy) =
      Ideal.span {atCentre a x y hy t}) :
    (IsLocalRing.maximalIdeal _).map (atCentre a x z hz) =
      Ideal.span {atCentre a x z hz t} := by
  let ρ := (Y.S.presheaf.stalkSpecializes h).hom
  have he : atCentre a x z hz = ρ.comp (atCentre a x y hy) := by
    ext u
    apply IsFractionRing.injective _ Y.S.functionField
    have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes z) h)) (atCentre a x y hy u)
    exact ((atCentre_comm a x z hz u).trans (atCentre_comm a x y hy u).symm).trans h'.symm
  rw [he,← Ideal.map_map,hg,Ideal.map_span,Set.image_singleton]
  rfl

theorem generator {y : Y.S} (hy : a.f y = x) (h : PointFrames a x E) :
    ∃ b, b ≠ 0 ∧ LocalEquation E y (algebraMap _ Y.S.functionField b) ∧
      (IsLocalRing.maximalIdeal _).map (atCentre a x y hy) = Ideal.span {b} := by
  subst x
  obtain ⟨b,hb,hb',he,_⟩ := h y
  exact ⟨b,hb,hb',he rfl⟩

theorem TraceCurve.kernel (C : TraceCurve Y) (w : Y.S.presheaf.stalk C.prime.val) :
    IsUnit w ↔ C.j.stalkMap (genericPoint C.Z.S) w ≠ 0 := by
  have aux (y : C.Z.S) (u : Y.S.presheaf.stalk (C.j y)) :
      IsUnit u ↔ IsUnit (C.j.stalkMap y u) := (isUnit_map_iff (C.j.stalkMap y).hom u).symm
  exact (aux (genericPoint C.Z.S) w).trans (isUnit_iff_ne_zero (G₀ := C.Z.F))

theorem TraceCurve.above (C : TraceCurve Y) (h : a.f C.prime.val = x)
    (hc : IsClosed ({x} : Set X.S)) (p : C.Z.S) : a.f (C.j p) = x :=
  ((genericPoint_specializes p).map (C.j ≫ a.f).continuous).mem_closed hc h

theorem TraceCurve.scalars (C : TraceCurve Y) (h : a.f C.prime.val = x)
    (hc : IsClosed ({x} : Set X.S)) :
    (∀ r, ∃ c : k, C.j.stalkMap (genericPoint C.Z.S) (atCentre a x C.prime.val h r) =
      algebraMap k C.Z.F c) ∧
    ∃ (α : k →+* X.S.presheaf.stalk x) (β : X.S.presheaf.stalk x →+* k),
      (∀ c, algebraMap _ X.S.functionField (α c) = algebraMap k X.F c) ∧
      (∀ c, β (α c) = c) ∧ (∀ r, β r = 0 ↔ r ∈ maximalIdeal _) ∧
      ∀ c : k, C.j.stalkMap (genericPoint C.Z.S) (atCentre a x C.prime.val h (α c)) =
        algebraMap k C.Z.F c := by
  have := X.locallyFiniteType
  obtain ⟨α,β,hα,hβ,hker⟩ := evaluationAtClosed (X := X) x hc
  let y := genericPoint C.Z.S
  let φ := atCentre a x C.prime.val h
  let ψ := (C.j.stalkMap y).hom
  have := atCentre_local a x C.prime.val h
  have hh (c : k) : ψ (φ (α c)) = algebraMap k C.Z.F c := by
    let z := (Scheme.ΓSpecIso (.of k)).inv c
    let t := Y.toSpec.appTop z
    have e : φ (α c) = Products.coeff Y C.prime.val c := by
      apply IsFractionRing.injective _ Y.S.functionField
      unfold φ
      rw [atCentre_comm,hα,Products.coeff_eq]
      exact Degree.Compatible.scalars (e := a.pull.toRingHom) a.generic a.projective.2 c
    rw [e]
    have hco : ψ (Products.coeff Y C.prime.val c) = Products.coeff C.Z y c := by
      refine (C.j.germ_stalkMap_apply ⊤ y trivial t).trans ?_
      unfold Products.coeff
      rw [← C.kmap]
      rfl
    refine hco.trans ?_
    exact ((show C.Z.S.presheaf.stalkSpecializes (specializes_refl _) (Products.coeff C.Z y c) =
      Products.coeff C.Z y c by rw [TopCat.Presheaf.stalkSpecializes_refl];rfl).symm.trans
        (Products.coeff_eq C.Z y c))
  refine ⟨?_,α,β,hα,hβ,hker,hh⟩
  intro r
  refine ⟨β r,?_⟩
  have hu : ¬ IsUnit (φ (r-α (β r))) :=
    map_nonunit φ _ ((hker _).mp (by rw [map_sub,hβ,sub_self]))
  have hzero : ψ (φ (r-α (β r))) = 0 := not_not.mp (fun hn => hu ((C.kernel _).mpr hn))
  erw [map_sub,map_sub,hh] at hzero
  exact sub_eq_zero.mp hzero
end BCHM.BB.Centres
end

/-! A nonconstant residual ratio obtained by looking at an affine chart
and a point outside that chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
  {a : Modification Y X} {x : X.S} {E : Divisor Y}

theorem direction (C : TraceCurve Y) (hc : IsClosed ({x} : Set X.S))
    (hr : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hd : ringKrullDim (X.S.presheaf.stalk x) = 2)
    (hF : PointFrames a x E) (hA : PointCharts a x) (h : a.f C.prime.val = x) :
    ∃ u v z, atCentre a x C.prime.val h u ≠ 0 ∧
      (maximalIdeal _).map (atCentre a x C.prime.val h) =
        Ideal.span {atCentre a x C.prime.val h u} ∧
      Direction k (atCentre a x C.prime.val h) (C.j.stalkMap (genericPoint C.Z.S)).hom
        u v z := by
  let φ := atCentre a x C.prime.val h
  let ψ := (C.j.stalkMap (genericPoint C.Z.S)).hom
  have hφ := atCentre_local a x C.prime.val h
  obtain ⟨u,hu,A,hQ,hA',hA⟩ := hA _ h
  have hg : (maximalIdeal _).map φ = Ideal.span {φ u} := (hA _ h).mp hQ
  have hn : φ u ≠ 0 := by
    intro he
    obtain ⟨b,hb,_,hB⟩ := generator h hF
    rw [he,show Ideal.span ({0} : Set (Y.S.presheaf.stalk C.prime.val)) = ⊥ from Ideal.span_singleton_eq_bot.mpr rfl] at hg
    exact hb (Ideal.span_singleton_eq_bot.mp (hB.symm.trans hg))
  obtain ⟨v,huv⟩ := complement hd φ hφ hu hn hg
  have hv : v ∈ maximalIdeal _ := huv.symm ▸ Ideal.subset_span (by simp)
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (hg ▸ Ideal.mem_map_of_mem φ hv)
  obtain ⟨hs,α,_,_,_,_,hs'⟩ := C.scalars h hc
  refine ⟨u,v,z,hn,hg,huv,hz,hs,fun r => ?_,C.kernel,?_⟩
  · change ψ (φ r) = 0 ↔ ¬ IsUnit r
    rw [← isUnit_map_iff φ]
    exact not_not.symm.trans (not_iff_not.mpr (C.kernel (φ r))).symm
  obtain ⟨y,hy⟩ := C.outside A hA'
  have hy' := C.above h hc y
  let ρ := atCentre a x (C.j y) hy'
  have hρ : (maximalIdeal _).map ρ ≠ Ideal.span {ρ u} :=
    fun he => hy ((hA _ hy').mpr he)
  obtain ⟨b,hb,_,hb'⟩ := generator hy' hF
  change Transcendental k (ψ z)
  intro halg
  obtain ⟨c,hc⟩ : ∃ c : k, ψ z = algebraMap k C.Z.F c := by
    have hi := halg.isIntegral
    have hq := minpoly.aeval k (ψ z)
    have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
    rw [Polynomial.eq_X_add_C_of_degree_eq_one hd,(minpoly.monic hi).leadingCoeff,
      Polynomial.C_1,one_mul,Polynomial.aeval_add,Polynomial.aeval_X,Polynomial.aeval_C] at hq
    exact ⟨-(minpoly k (ψ z)).coeff 0,by rw [map_neg,← eq_neg_of_add_eq_zero_left hq]⟩
  let r := α c
  have hr := hs' c
  let w := v-r*u
  have hwu : maximalIdeal _ = Ideal.span {u,w} := by simp [w,huv]
  have hw : (maximalIdeal _).map ρ = Ideal.span {ρ w} :=
    choosePair ρ ⟨b,hb,hb'⟩ hwu hρ
  have hw' : (maximalIdeal _).map φ = Ideal.span {φ w} :=
    generizes hy' h ((genericPoint_specializes y).map C.j.continuous) w hw
  obtain ⟨e,he⟩ := Ideal.mem_span_singleton.mp (hw' ▸ Ideal.mem_map_of_mem φ hu)
  have he' : 1 = (z-φ r)*e := by
    apply mul_left_cancel₀ hn
    rw [mul_one,← mul_assoc,mul_sub,← hz,mul_comm (φ u) (φ r)]
    exact he.trans (by rw [show w = v-r*u from rfl,map_sub,map_mul])
  have hunit : IsUnit (z-φ r) := isUnit_of_mul_isUnit_left (show IsUnit ((z-φ r)*e) from he' ▸ isUnit_one)
  apply (C.kernel _).mp hunit
  change ψ (z-φ r) = 0
  erw [map_sub,hc,show ψ (φ r) = _ from hr,sub_self]
end BCHM.BB.Centres
end

/-! The exceptional valuation is precisely the order at the centre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective IsLocalRing
open scoped Classical
universe u
namespace BCHM.BB.Centres
open Session1 Line
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Variety k}
  {a : Modification Y X} {x : X.S} {E : Divisor Y}

def Adic (a : Modification Y X) (x : X.S) (Q : Prime Y) : Prop :=
  ∀ (r : X.S.presheaf.stalk x) (n : ℕ),
    r ∈ maximalIdeal _ ^ n → r ∉ maximalIdeal _ ^ (n+1) →
    ord Q (a.pull (algebraMap _ X.S.functionField r)) = n

theorem Adic.unique (hy : IsNormal Y.S) {P Q : Prime Y}
    (hP : Adic a x P) (hQ : Adic a x Q) : P = Q := by
  let A := X.S.presheaf.stalk x
  let g := algebraMap A X.S.functionField
  have same (r : A) (hr : r ≠ 0) : ord P (a.pull (g r)) = ord Q (a.pull (g r)) := by
    obtain ⟨n,h,h'⟩ := orderExists hr
    exact (hP r n h h').trans (hQ r n h h').symm
  apply sameCentre hy
  intro t
  by_cases ht : t = 0
  · simp [ht,ord]
  obtain ⟨z,rfl⟩ := a.pull.surjective t
  obtain ⟨u,v,hv,rfl⟩ := IsFractionRing.div_surjective A z
  have hu : u ≠ 0 := fun e => ht (by rw [e,map_zero,zero_div,map_zero])
  have ne (r : A) (h : r ≠ 0) : a.pull (g r) ≠ 0 :=
    (map_ne_zero_iff _ a.pull.injective).mpr (Scheme.algebraMap_functionField_ne_zero h)
  rw [map_div₀,ord,ord,Scheme.ord_div _ (ne u hu) (ne v (nonZeroDivisors.ne_zero hv)),
    Scheme.ord_div _ (ne u hu) (ne v (nonZeroDivisors.ne_zero hv))]
  exact congrArg₂ (· - ·) (same u hu) (same v (nonZeroDivisors.ne_zero hv))

theorem orderPrime (hy : IsNormal Y.S) (hF : PointFrames a x E)
    (C : TraceCurve Y) (h : a.f C.prime.val = x)
    {u v z} (hn : atCentre a x C.prime.val h u ≠ 0)
    (hg : (maximalIdeal _).map (atCentre a x C.prime.val h) =
      Ideal.span {atCentre a x C.prime.val h u})
    (hd : Direction k (atCentre a x C.prime.val h) (C.j.stalkMap (genericPoint C.Z.S)).hom
      u v z) : E C.prime = 1 ∧ Adic a x C.prime := by
  have := primeStalkDVR hy C.prime
  let φ := atCentre a x C.prime.val h
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible
    (Y.S.presheaf.stalk C.prime.val)
  have hi := hd.uniformizer hn (atCentre_fractions a x C.prime.val h) ht
  constructor
  · obtain ⟨b,hb,⟨U,hu,_,hU⟩,he⟩ := generator h hF
    have hi' := (IsDiscreteValuationRing.irreducible_iff_uniformizer b).mpr
      (((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hi).trans
        (hg.symm.trans he))
    rw [hU C.prime hu,ord,Scheme.ord_algebraMap_irreducible hi',Int.cast_one]
  intro r n hr hr'
  obtain ⟨b,hb,he,_⟩ := hd.lead hr hr'
  rw [← atCentre_comm a x C.prime.val h r,he,map_mul,map_pow,ord,
    Scheme.ord_mul (pow_ne_zero _ (Scheme.algebraMap_functionField_ne_zero hi.ne_zero))
      (Scheme.algebraMap_functionField_ne_zero hb.ne_zero),Scheme.ord_pow,
    Scheme.ord_algebraMap_irreducible hi,Scheme.ord_algebraMap_eq_zero_of_isUnit hb]
  simp

theorem orderAt (hy : IsNormal Y.S) (hp : IsHProjective Y.toSpec)
    (hY : topologicalKrullDim Y.S = 2) (hc : IsClosed ({x} : Set X.S))
    (hr : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hd : ringKrullDim (X.S.presheaf.stalk x) = 2)
    (hF : PointFrames a x E) (hA : PointCharts a x) (Q : Prime Y) (h : a.f Q.val = x) :
    E Q = 1 ∧ Adic a x Q := by
  obtain ⟨C,rfl⟩ := traceCurve hY hp Q
  obtain ⟨u,v,z,hn,hg,hd⟩ := direction C hc hr hd hF hA h
  exact orderPrime hy hF C h hn hg hd

theorem overPoint (a : Modification Y X) (hy : IsNormal Y.S)
    (hc : IsClosed ({x} : Set X.S)) (hF : PointFrames a x E) :
    ∃ Q : Prime Y, a.f Q.val = x := by
  by_contra! he
  obtain ⟨y,hy'⟩ := Resolution.surjective a x
  obtain ⟨b,hb,⟨U,hu,hb',hU⟩,h⟩ := generator hy' hF
  obtain ⟨t,ht,ht'⟩ := germ_unit_of_order_zero hy hu _ hb' (by
    intro Q hQ
    obtain ⟨V,hv,_,hV⟩ := trivial_away hF hc (he Q)
    have hm := (hU Q hQ).symm.trans (hV Q hv)
    simpa [ord] using hm)
  have hu' : IsUnit b :=
    IsFractionRing.injective _ Y.S.functionField ht' ▸ ht
  have := atCentre_local a x y hy'
  have hle : (maximalIdeal _).map (atCentre a x y hy') ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.mpr (fun r hr => map_nonunit _ r hr)
  rw [h] at hle
  exact (hle (Ideal.subset_span (Set.mem_singleton b))) hu'
end BCHM.BB.Centres
end
