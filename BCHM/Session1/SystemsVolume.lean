module

public import BCHM.Session1.SystemsTwists
public import BCHM.Session1.SystemsOrders
public import BCHM.Session1.JetLength
public import BCHM.Applications
public import BCHM.Intersection
public import BCHM.Bounded
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.SpecificLimits.Basic
import BCHM.Session2.ResolutionTransport
import BCHM.Session2.ResolutionLocus
import BCHM.Session2.ResolutionStalk
import BCHM.Session2.ResolutionPlace
import BCHM.Session3.ParameterForms
import BCHM.Session3.Frames
import BCHM.Session3.ValRegular
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bounding anticanonical volume by the lc margin

At a smooth closed point we construct parameters on a chart of the blowup
by its universal property. The wedge of their differentials gives the
discrepancy, so the lc bound gives injectivity of evaluation into jets.
Finally we interpolate the Cartier Hilbert asymptotic to all multiples.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded
open Session1
variable {k : Type u} [Field k] {X Y Z : Variety k} {d n : ℕ}
section LocalAlgebra
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-- On a blowup, any local subring of the stalk that already makes the centre
ideal principal contains the whole stalk. -/
private def InitialLocal (f : R →+* S) : Prop :=
  ∀ (A : Subring S) [IsLocalRing A] [IsLocalHom A.subtype] (g : R →+* A),
    A.subtype.comp g = f → (∃ c : A, c ≠ 0 ∧ (maximalIdeal R).map g = Ideal.span {c}) →
      Function.Surjective A.subtype

omit [IsLocalRing R] in
/-- The preimage of the image of R modulo a proper ideal J of S is local. -/
private theorem localPreimage (f : R →+* S) [IsLocalHom f]
    (J : Ideal S) (hj : J ≤ maximalIdeal S) :
    let π := Ideal.Quotient.mk J
    let A := (π.comp f).range.comap π
    IsLocalRing A ∧ IsLocalHom A.subtype := by
  intro π A
  have hu (x : S) (hx : x ∈ A) (h : IsUnit x) : IsUnit (⟨x,hx⟩ : A) := by
    obtain ⟨r,hr⟩ := hx
    change π (f r) = π x at hr
    have hur : IsUnit r := by
      rw [← isUnit_map_iff f]
      by_contra hn
      have hxj : f r - x ∈ J := Ideal.Quotient.eq.mp hr
      have hx' := (maximalIdeal S).sub_mem
        (show f r ∈ maximalIdeal S from hn) (hj hxj)
      rw [sub_sub_cancel] at hx'
      exact hx' h
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hur
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    have hmem : b ∈ A := by
      refine ⟨a,?_⟩
      change π (f a) = π b
      apply (h.map π).mul_right_cancel
      rw [← hr,← map_mul,← map_mul,mul_comm a r,ha,map_one,map_one,hr,← map_mul,mul_comm b x,hb,map_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨b,hmem⟩,Subtype.ext hb⟩
  exact ⟨A.isLocalRing_of_unit hu,⟨fun x => hu x.val x.property⟩⟩

private theorem chartSpan (f : R →+* S) [IsLocalHom f]
    (hi : InitialLocal f) (t : Fin (d+1) → R)
    (ht : Ideal.span (Set.range t) = maximalIdeal R)
    (u : Fin (d+1) → S)
    (he : f (t 0) ≠ 0) (hm : ∀ i, u i ∈ maximalIdeal S)
    (hr : ∀ i, i ≠ 0 → f (t i) = f (t 0) * u i) :
    Ideal.span (Set.range (Function.update u 0 (f (t 0)))) = maximalIdeal S := by
  let J := Ideal.span (Set.range (Function.update u 0 (f (t 0))))
  have hj : J ≤ maximalIdeal S := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    by_cases h : i = 0
    · rw [h,Function.update_self]
      have ht' : t 0 ∈ maximalIdeal R := ht ▸ Ideal.mem_span_range_self
      exact fun h => ht' ((isUnit_map_iff f _).mp h)
    rw [Function.update_of_ne h]
    exact hm i
  let π := Ideal.Quotient.mk J
  let A := (π.comp f).range.comap π
  have ⟨ha,hf⟩ := localPreimage f J hj
  let g : R →+* A := f.codRestrict A (fun x => ⟨x,rfl⟩)
  have hg : (maximalIdeal R).map g = Ideal.span {g (t 0)} := by
    rw [← ht,Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.subset_span ⟨_,⟨0,rfl⟩,rfl⟩))
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    by_cases h : i = 0
    · rw [h]; exact Ideal.mem_span_singleton_self _
    have hui : u i ∈ J := Ideal.subset_span ⟨i,Function.update_of_ne h _ _⟩
    have hui' : u i ∈ A := ⟨0, by rw [map_zero]; exact (Ideal.Quotient.eq_zero_iff_mem.mpr hui).symm⟩
    exact Ideal.mem_span_singleton.mpr ⟨⟨u i,hui'⟩,Subtype.ext (hr i h)⟩
  have hsur := hi A g rfl ⟨_,fun h => he (congrArg Subtype.val h),hg⟩
  refine le_antisymm hj ?_
  intro x hx
  obtain ⟨y,rfl⟩ := hsur x
  obtain ⟨z,hz⟩ := y.property
  change π (f z) = π (A.subtype y) at hz
  have hy : A.subtype y - f z ∈ J := Ideal.Quotient.eq.mp hz.symm
  have hz' : f z ∈ maximalIdeal S := by simpa using (maximalIdeal S).sub_mem hx (hj hy)
  have hzm : z ∈ maximalIdeal R := fun h => hz' (h.map f)
  have hzj : f z ∈ J := by
    have hg' := Ideal.mem_map_of_mem g hzm
    rw [hg] at hg'
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hg'
    change A.subtype (g z) ∈ J
    rw [ha,map_mul]
    exact J.mul_mem_right _ (Ideal.subset_span ⟨0,Function.update_self _ _ _⟩)
  simpa using J.add_mem hy hzj

private theorem principalIndex [IsDomain S] (f : R →+* S)
    {t : Fin (d+1) → R} (ht : Ideal.span (Set.range t) = maximalIdeal R)
    (c : S) (hc : c ≠ 0) (h : (maximalIdeal R).map f = Ideal.span {c}) :
    ∃ i, f (t i) ≠ 0 ∧ (maximalIdeal R).map f = Ideal.span {f (t i)} := by
  have hprod : ∃ i, ∃ u : S, IsUnit u ∧ f (t i) = c * u := by
    by_contra hn
    have hle : (maximalIdeal R).map f ≤ Ideal.span {c} * maximalIdeal S := by
      rw [← ht,Ideal.map_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      have hmem : t i ∈ maximalIdeal R := ht ▸ Ideal.mem_span_range_self
      obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (h ▸ Ideal.mem_map_of_mem f hmem)
      exact Ideal.mem_span_singleton_mul.mpr ⟨u,fun hunit => hn ⟨i,u,hunit,hu⟩,hu.symm⟩
    obtain ⟨u,hu,he⟩ := Ideal.mem_span_singleton_mul.mp
      (hle (show c ∈ _ by rw [h]; exact Ideal.mem_span_singleton_self _))
    have : u = 1 := mul_left_cancel₀ hc (he.trans (mul_one c).symm)
    exact (show ¬IsUnit u from hu) (this.symm ▸ isUnit_one)
  obtain ⟨i,u,hu,he⟩ := hprod
  exact ⟨i,by rw [he]; exact mul_ne_zero hc hu.ne_zero,
    by rw [h,he,Ideal.span_singleton_mul_right_unit hu]⟩

private theorem regularOfParameters [IsNoetherianRing R] {n : ℕ}
    (hd : ringKrullDim R = n) {t : Fin n → R} (ht : Ideal.span (Set.range t) = maximalIdeal R) :
    IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← ht,hd]
  exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (R := R)
    (Set.finite_range t)).trans (by simpa [Set.image_univ] using (Set.ncard_image_le (s := Set.univ) (f := t)))

private theorem parameterList {R : Type u} [CommRing R] [IsRegularLocalRing R] (hd : ringKrullDim R = n) :
    ∃ t : Fin n → R, Ideal.span (Set.range t) = maximalIdeal R := by
  obtain ⟨T,hc,hT⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  have he : (maximalIdeal R).spanFinrank = n := by
    exact_mod_cast (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hd
  let e := T.equivFin.trans (finCongr (hc.trans he))
  refine ⟨Subtype.val ∘ e.symm,?_⟩
  rw [e.symm.surjective.range_comp,Subtype.range_val]
  exact hT

set_option maxHeartbeats 700000 in
private theorem blowupParameters [IsDomain S] (f : R →+* S) [IsLocalHom f]
    (hi : InitialLocal f) (hr : ∀ b : S, ∃ a, b - f a ∈ maximalIdeal S)
    {t : Fin (d+1) → R} (ht : Ideal.span (Set.range t) = maximalIdeal R)
    (c : S) (hc : c ≠ 0) (h : (maximalIdeal R).map f = Ideal.span {c}) :
    ∃ (a : Fin (d+1) → R) (b : Fin (d+1) → S),
      Ideal.span (Set.range a) = maximalIdeal R ∧ Ideal.span (Set.range b) = maximalIdeal S ∧
      f (a 0) = b 0 ∧ b 0 ≠ 0 ∧ (maximalIdeal R).map f = Ideal.span {b 0} ∧
      ∀ i, i ≠ 0 → f (a i) = b 0 * b i := by
  obtain ⟨j,hj,hj'⟩ := principalIndex f ht c hc h
  let z := t ∘ Equiv.swap (0 : Fin (d+1)) j
  have hz : Ideal.span (Set.range z) = maximalIdeal R := by
    unfold z
    rw [(Equiv.swap _ _).surjective.range_comp,ht]
  have he : f (z 0) ≠ 0 := by simpa [z] using hj
  have hg : (maximalIdeal R).map f = Ideal.span {f (z 0)} := by simpa [z] using hj'
  have hdv (i) : f (z 0) ∣ f (z i) :=
    Ideal.mem_span_singleton.mp (hg ▸ Ideal.mem_map_of_mem f
      (show z i ∈ maximalIdeal R from hz ▸ Ideal.mem_span_range_self))
  choose v hv using hdv
  choose r hr' using fun i => hr (v i)
  let a := Function.update (fun i => z i - z 0 * r i) 0 (z 0)
  let u := fun i => v i - f (r i)
  have ha : Ideal.span (Set.range a) = maximalIdeal R := by
    rw [← hz]
    have ha0 : a 0 = z 0 := Function.update_self _ _ _
    have ha' (i) (hi : i ≠ 0) : a i = z i - z 0 * r i := Function.update_of_ne hi _ _
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      by_cases hi' : i = 0
      · rw [hi',ha0]; exact Ideal.mem_span_range_self
      rw [ha' i hi']
      exact Ideal.sub_mem _ Ideal.mem_span_range_self (Ideal.mul_mem_right _ _ Ideal.mem_span_range_self)
    · rintro _ ⟨i,rfl⟩
      have h0 : z 0 ∈ Ideal.span (Set.range a) := Ideal.subset_span ⟨0,ha0⟩
      by_cases hi' : i = 0
      · rw [hi']; exact h0
      have ha'' : a i ∈ Ideal.span (Set.range a) := Ideal.mem_span_range_self
      rw [ha' i hi'] at ha''
      simpa using Ideal.add_mem _ ha'' (Ideal.mul_mem_right (r i) _ h0)
  have ha0 : f (a 0) = f (z 0) := by simp [a]
  have he' (i) (hi' : i ≠ 0) : f (a i) = f (a 0) * u i := by
    rw [ha0,show a i = _ from Function.update_of_ne hi' _ _,map_sub,map_mul,hv]
    unfold u
    rw [mul_sub]
  refine ⟨a,Function.update u 0 (f (a 0)),ha,chartSpan f hi a ha u (ha0 ▸ he) hr' he',
    by rw [Function.update_self],?_,?_,fun i hi' => ?_⟩
  · rw [Function.update_self,ha0]; exact he
  · rw [Function.update_self,ha0]; exact hg
  · rw [Function.update_self,Function.update_of_ne hi']; exact he' i hi'
end LocalAlgebra

section PointBlowup
open Scheme.IdealSheafData

private theorem centerIdeal (x : X.S) (U : X.S.affineOpens) (hx : x ∈ U.1) :
    ((vanishingIdeal (Closeds.closure ({x} : Set X.S))).ideal U).map
      (X.S.presheaf.germ _ x hx).hom = maximalIdeal (X.S.presheaf.stalk x) := by
  let p := (U.2.primeIdealOf ⟨x,hx⟩).asIdeal
  let : Algebra Γ(X.S,U.1) (X.S.presheaf.stalk x) := X.S.presheaf.algebra_section_stalk ⟨x,hx⟩
  have : IsLocalization.AtPrime (X.S.presheaf.stalk x) p := U.2.isLocalization_stalk ⟨x,hx⟩
  rw [Stacks.Divisors.ideal_vanishingIdeal_closure_singleton x U U.2 hx]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal p _

set_option maxHeartbeats 600000 in
private theorem simplePull (x : X.S) {A : CommRingCat.{u}} [IsDomain A]
    (g : X.S.presheaf.stalk x ⟶ A) (c : A) (hc : c ≠ 0)
    (h : (maximalIdeal (X.S.presheaf.stalk x)).map g.hom = Ideal.span {c}) :
    ∀ z, InvertibleAt ((vanishingIdeal (Closeds.closure ({x} : Set X.S))).comap
      (Spec.map g ≫ X.S.fromSpecStalk x)) z := by
  let I := vanishingIdeal (Closeds.closure ({x} : Set X.S))
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.S.Opens) by trivial)
  let U : X.S.affineOpens := ⟨V,hV⟩
  let e := X.S.presheaf.germ V x hx
  let b := (Scheme.ΓSpecIso A).inv c
  have he : Spec.map g ≫ X.S.fromSpecStalk x = Spec.map (e ≫ g) ≫ U.2.fromSpec := by
    rw [Spec.map_comp,Category.assoc]
    exact congrArg (Spec.map g ≫ ·) (hV.fromSpecStalk_eq_fromSpecStalk hx).symm
  intro z
  refine ⟨⟨⊤,isAffineOpen_top _⟩,trivial,b,?_,?_⟩
  · let e' := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
    rw [← MulEquivClass.map_nonZeroDivisors e']
    exact ⟨_,mem_nonZeroDivisors_of_ne_zero hc,rfl⟩
  rw [he,comap_comp]
  have e' := Stacks.IdealSheaf.ideal_comap_of_isAffineHom (I.comap U.2.fromSpec)
    (Spec.map (e ≫ g)) ⟨⊤,isAffineOpen_top _⟩
  have he' : (I.ideal U).map e.hom = maximalIdeal _ := centerIdeal x U hx
  refine e'.trans ?_
  have H := Stacks.Blowup.ideal_comap_fromSpec_top I U
  change (I.comap U.2.fromSpec).ideal _ = _ at H
  rw [H]
  refine (Stacks.Blowup.map_appTop_map_ΓSpecIso_inv _ _).trans ?_
  rw [CommRingCat.hom_comp,← Ideal.map_map,he',h,Ideal.map_span,Set.image_singleton]

private theorem surjOfLift {T : Scheme.{u}} {y : T} {A : CommRingCat.{u}} [IsLocalRing A]
    (i : A ⟶ T.presheaf.stalk y) [IsLocalHom i.hom]
    (g : Spec A ⟶ T) (he : Spec.map i ≫ g = T.fromSpecStalk y) :
    Function.Surjective i.hom := by
  have he' : g (closedPoint A) = y := by
    erw [← Spec_closedPoint (f := i), ← Scheme.Hom.comp_apply, he,
      Scheme.fromSpecStalk_closedPoint]
  let p := Scheme.stalkClosedPointTo g
  have e : Spec.map (p ≫ i) ≫ T.fromSpecStalk (g (closedPoint A)) = T.fromSpecStalk y := by
    rw [Spec.map_comp,Category.assoc,Scheme.Spec_stalkClosedPointTo_fromSpecStalk,he]
  have aux (x : T) (hx : x = y) (f : T.presheaf.stalk x ⟶ A)
      (hf : Spec.map (f ≫ i) ≫ T.fromSpecStalk x = T.fromSpecStalk y) :
      Function.Surjective i.hom := by
    subst x
    have hf' : f ≫ i = 𝟙 _ := by
      apply Spec.map_injective
      rw [← cancel_mono (T.fromSpecStalk y),hf]
      simp
    exact fun t => ⟨f t,DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hf') t⟩
  exact aux _ he' p e

private theorem blowupStalk (a : Modification Y X) (y : Y.S)
    (h : BlowupOf (vanishingIdeal (Closeds.closure ({a.f y} : Set X.S))) a.f) :
    InitialLocal (a.f.stalkMap y).hom ∧ ∃ c : Y.S.presheaf.stalk y, c ≠ 0 ∧
      (maximalIdeal _).map (a.f.stalkMap y).hom = Ideal.span {c} := by
  let I := vanishingIdeal (Closeds.closure ({a.f y} : Set X.S))
  obtain ⟨U,hU,c,hc,he⟩ := h.1 y
  let b := (Y.S.presheaf.germ _ y hU).hom c
  have hb : b ≠ 0 := by
    have : Nonempty U.1 := ⟨⟨y,hU⟩⟩
    intro hb
    have h0 : Y.S.germToFunctionField U.1 c = 0 := by
      rw [← Y.S.algebraMap_germ_eq_germToFunctionField hU]
      change algebraMap _ _ b = 0
      rw [hb,map_zero]
    exact nonZeroDivisors.ne_zero hc (Y.S.germToFunctionField_injective _ (h0.trans (map_zero _).symm))
  have hm : (maximalIdeal _).map (a.f.stalkMap y).hom = Ideal.span {b} := by
    obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show a.f y ∈ (⊤ : X.S.Opens) by trivial)
    obtain ⟨W,hW,hy,hsub⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ a.f ⁻¹ᵁ V from hx)
    have hh : W ≤ a.f ⁻¹ᵁ V := hsub
    have eq := Resolution.ideal_germ (I.comap a.f) y ⟨W,hW⟩ U hy hU
    rw [he,Ideal.map_span,Set.image_singleton,
      Stacks.IdealSheaf.ideal_comap_appLE I a.f ⟨V,hV⟩ ⟨W,hW⟩ hh,
      Ideal.map_map,← CommRingCat.hom_comp] at eq
    rw [← centerIdeal (a.f y) ⟨V,hV⟩ hx,Ideal.map_map,← CommRingCat.hom_comp,
      a.f.germ_stalkMap]
    have eq' : a.f.appLE V W hh ≫ Y.S.presheaf.germ W y hy =
        a.f.app V ≫ Y.S.presheaf.germ _ y hx := by
      rw [Scheme.Hom.appLE,Category.assoc,Y.S.presheaf.germ_res]
    rw [eq'] at eq
    exact eq
  refine ⟨?_,b,hb,hm⟩
  rintro A hA hloc g hg ⟨d,hd,hd'⟩
  let ι : CommRingCat.of A ⟶ Y.S.presheaf.stalk y := CommRingCat.ofHom A.subtype
  let q : X.S.presheaf.stalk (a.f y) ⟶ CommRingCat.of A := CommRingCat.ofHom g
  obtain ⟨u,hu,_⟩ := h.2 _ _ (simplePull (X := X) (a.f y) q d hd hd')
  obtain ⟨_,_,eq⟩ := h.2 _ _ (simplePull (X := X) (a.f y) (a.f.stalkMap y) b hb hm)
  have heq : (Spec.map ι ≫ u) ≫ a.f = Spec.map (a.f.stalkMap y) ≫ X.S.fromSpecStalk (a.f y) := by
    rw [Category.assoc,hu,← Spec.map_comp_assoc,show q ≫ ι = a.f.stalkMap y from
      CommRingCat.hom_ext hg]
  refine surjOfLift ι u ((eq _ heq).trans (eq _ ?_).symm)
  exact (Scheme.SpecMap_stalkMap_fromSpecStalk a.f).symm

private theorem localDimension (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (hd : topologicalKrullDim X.S = n) : ringKrullDim (X.S.presheaf.stalk x) = n := by
  have := X.locallyFiniteType
  rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X.S X.toSpec x hx,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec,hd]

attribute [local instance] Variety.scalars
private theorem modificationDim [PerfectField k] (a : Modification Y X) :
    topologicalKrullDim Y.S = topologicalKrullDim X.S := by
  let e : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull a.pull_constants
  rw [Y.genericDimension.2, ← e.trdeg_eq, ← X.genericDimension.2]

private theorem residueLift [IsAlgClosed k] (a : Modification Y X) (y : Y.S)
    (hy : IsClosed ({y} : Set Y.S)) (b : Y.S.presheaf.stalk y) :
    ∃ u, b - (a.f.stalkMap y).hom u ∈ maximalIdeal _ := by
  have := Y.locallyFiniteType
  let S := Y.S.presheaf.stalk y
  let := Y.stalkScalars y
  let := X.stalkScalars (a.f y)
  have : Module.Finite k (ResidueField S) := residueFinite Y y hy
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := ResidueField S)).2 (residue S b)
  have he : a.f.stalkMap y (algebraMap k (X.S.presheaf.stalk (a.f y)) c) =
      algebraMap k S c := by
    let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv c
    change a.f.stalkMap y (X.S.presheaf.germ ⊤ (a.f y) trivial (X.toSpec.appTop t)) = _
    erw [a.f.germ_stalkMap_apply]
    change Y.S.presheaf.germ ⊤ y trivial ((a.f ≫ X.toSpec).appTop t) = _
    rw [a.projective.2]
    rfl
  refine ⟨algebraMap k (X.S.presheaf.stalk (a.f y)) c,?_⟩
  change b - a.f.stalkMap y _ ∈ _
  rw [he]
  exact Ideal.Quotient.eq.mp hc.symm

private theorem localParameters [IsAlgClosed k] (a : Modification Y X) {y : Y.S}
    (hy : IsClosed ({y} : Set Y.S))
    (h : BlowupOf (vanishingIdeal (Closeds.closure ({a.f y} : Set X.S))) a.f)
    (hr : IsRegularLocalRing (X.S.presheaf.stalk (a.f y)))
    (hx : IsClosed ({a.f y} : Set X.S)) (hd : topologicalKrullDim X.S = ↑(d+1 : ℕ)) :
    ∃ (t : Fin (d+1) → X.S.presheaf.stalk (a.f y)) (s : Fin (d+1) → Y.S.presheaf.stalk y),
      Ideal.span (Set.range t) = maximalIdeal _ ∧ Ideal.span (Set.range s) = maximalIdeal _ ∧
      a.f.stalkMap y (t 0) = s 0 ∧ s 0 ≠ 0 ∧
      (maximalIdeal _).map (a.f.stalkMap y).hom = Ideal.span {s 0} ∧
      ∀ i, i ≠ 0 → a.f.stalkMap y (t i) = s 0 * s i := by
  obtain ⟨hi,c,hc,hg⟩ := blowupStalk a y h
  obtain ⟨t,ht⟩ := parameterList (localDimension _ hx hd)
  exact blowupParameters _ hi (residueLift a y hy) ht c hc hg

private theorem closedUnder (y : Y.S) : ∃ z : Y.S, y ⤳ z ∧ IsClosed ({z} : Set Y.S) := by
  have := Y.compact
  obtain ⟨z,hz,hcl⟩ := isClosed_closure.exists_closed_singleton
    (show (closure {y}).Nonempty from ⟨y,subset_closure (Set.mem_singleton _)⟩)
  exact ⟨z,specializes_iff_mem_closure.mpr hz,hcl⟩

private theorem pointBlowup [IsAlgClosed k] (hn : IsNormal X.S)
    (x : X.S) (hx : IsClosed ({x} : Set X.S)) (hr : IsRegularLocalRing (X.S.presheaf.stalk x))
    (hd : topologicalKrullDim X.S = ↑(d+1 : ℕ)) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧
      BlowupOf (vanishingIdeal (Closeds.closure ({x} : Set X.S))) a.f ∧
      ∃ y, a.f y = x ∧ IsClosed ({y} : Set Y.S) := by
  let I := vanishingIdeal (Closeds.closure ({x} : Set X.S))
  have he : (I.support : Set X.S) = {x} := hx.closure_eq
  have hxg : genericPoint X.S ∉ I.support := by
    change genericPoint X.S ∉ (I.support : Set X.S)
    rw [he]
    intro hmem
    have hx' : genericPoint X.S = x := hmem
    have hdim := localDimension x hx hd
    rw [← hx', ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr
      (show IsMax (genericPoint X.S) from fun y _ => Scheme.le_iff_specializes.mpr
        (genericPoint_specializes y))] at hdim
    have heq : 0 = d+1 := by exact_mod_cast hdim
    omega
  obtain ⟨Y,a,ha,hopen⟩ := Applications.blowupModification I hxg
  have hs {y z : Y.S} (hy : a.f y = x) (h : y ⤳ z) : a.f z = x := by
    have hz := specializes_iff_mem_closure.mp (h.map a.f.continuous)
    rw [hy,hx.closure_eq] at hz
    exact hz
  obtain ⟨y,hy⟩ := Resolution.surjective a x
  obtain ⟨z,hz,hz'⟩ := closedUnder (Y := Y) y
  refine ⟨Y,a,?_,ha,z,hs hy hz,hz'⟩
  refine (isNormal_iff_stalk_normal _).mpr fun y => ?_
  by_cases hy : a.f y = x
  · obtain ⟨z,hz,hz'⟩ := closedUnder (Y := Y) y
    have he' := hs hy hz
    obtain ⟨t,s,ht,hs',_⟩ := localParameters a hz' (by rw [he']; exact ha)
      (by rw [he']; exact hr) (by rw [he']; exact hx) hd
    have hreg := regularOfParameters (localDimension z hz' ((modificationDim a).trans hd)) hs'
    obtain ⟨V,_,hv⟩ := Applications.regularLocus Y
    have := (hv y).mp (hz.mem_open V.isOpen ((hv z).mpr hreg))
    exact ⟨inferInstance,isIntegrallyClosed_of_isRegularLocalRing _⟩
  obtain ⟨V,hv,hi⟩ := hopen (a.f y) (by change a.f y ∉ (I.support : Set X.S); rw [he]; exact hy)
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (show a.f y ∈ V from hv)
  obtain ⟨W,hW,hw,_⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ a.f ⁻¹ᵁ V from hv)
  have hiso := (Resolution.restrict_germ ⊤ ⊤ a.f V hi (fun _ _ => Iff.rfl)
    y hv ⟨U,hU⟩ ⟨W,hW⟩ hu hw).1
  let e := (asIso (a.f.stalkMap y)).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (X.S.presheaf.stalk (a.f y)) := hn.stalk_normal _
  exact ⟨inferInstance,IsIntegrallyClosed.of_equiv e⟩

private theorem primeThroughNonunit (hn : IsNormal Y.S) {y : Y.S}
    (c : Y.S.presheaf.stalk y) (hc : c ≠ 0) (hm : c ∈ maximalIdeal _) :
    ∃ E : Prime Y, E.val ⤳ y ∧
      0 < ord E (algebraMap (Y.S.presheaf.stalk y) Y.S.functionField c) := by
  let b := algebraMap (Y.S.presheaf.stalk y) Y.S.functionField c
  have hb : b ≠ 0 := Scheme.algebraMap_functionField_ne_zero hc
  by_contra! h
  have he : LocalEquation 0 y b := by
    apply equation_of_generization _ _ hb
    intro P hp
    have he : algebraMap _ Y.S.functionField (Y.S.presheaf.stalkSpecializes hp c) = b :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes P.val) hp)) c
    have hne : Y.S.presheaf.stalkSpecializes hp c ≠ 0 := fun h => hb (by rw [← he,h,map_zero])
    have hge : 0 ≤ ord P b := by rw [← he]; exact Scheme.ord_algebraMap_nonneg hne
    rw [show ord P b = 0 from le_antisymm (h P hp) hge,Int.cast_zero,Finsupp.zero_apply]
  obtain ⟨U,hu,_,hord⟩ := he
  obtain ⟨a,ha,heq⟩ := germ_unit_of_order_zero hn hu b hb (fun P hp => by
    have he := hord P hp
    rw [Finsupp.zero_apply] at he
    exact_mod_cast he.symm)
  have hca : a = c := (IsFractionRing.injective _ Y.S.functionField) heq
  exact hm (hca ▸ ha)
end PointBlowup

section Jacobian
open KaehlerDifferential
attribute [local instance] Variety.scalars

private theorem triangularWedge {K M : Type u} [Field K] [AddCommGroup M] [Module K M]
    (v : Fin (d+1) → M) (a : Fin (d+1) → K) (ha : a 0 = 0) :
    exteriorPower.ιMulti K _ (fun i => a i • v 0 + v i) = exteriorPower.ιMulti K _ v := by
  let w := exteriorPower.ιMulti K (d+1) (M := M)
  let t := fun i => a i • v 0
  change w (t+v) = w v
  rw [AlternatingMap.map_add_univ,Finset.sum_eq_single ∅]
  · simp
  · intro S _ hs
    obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
    let b := S.piecewise a (fun _ => 1)
    let u := S.piecewise (fun _ => v 0) v
    have h : S.piecewise t v = fun j => b j • u j := by
      funext j
      by_cases h : j ∈ S <;> simp [b,u,t,h]
    rw [h,AlternatingMap.map_smul_univ]
    by_cases h0 : 0 ∈ S
    · rw [Finset.prod_eq_zero (Finset.mem_univ 0) (show b 0 = 0 by
        simp [b,h0,ha]),zero_smul]
    have hi' : i ≠ 0 := fun h => h0 (h ▸ hi)
    rw [w.map_eq_zero_of_eq u (show u i = u 0 by simp [u,hi,h0]) hi',
      smul_zero]
  · simp

private theorem jacobianWedge {K : Type u} [Field K] [Algebra k K]
    (x y : Fin (d+1) → K) (h0 : x 0 = y 0)
    (h : ∀ i, i ≠ 0 → x i = y 0 * y i) :
    exteriorPower.ιMulti K (d+1) (fun i => D k K (x i)) =
    y 0 ^ d • exteriorPower.ιMulti K (d+1) (fun i => D k K (y i)) := by
  let a := Function.update y 0 0
  let b := fun i : Fin (d+1) => if i = 0 then (1 : K) else y 0
  let v := fun i => b i • D k K (y i)
  have he : (fun i => D k K (x i)) = fun i => a i • v 0 + v i := by
    funext i
    by_cases hi : i = 0
    · simp [hi,h0,a,b,v]
    rw [h i hi,Derivation.leibniz]
    simp [a,b,v,hi,add_comm]
  rw [he,triangularWedge v a (Function.update_self _ _ _)]
  unfold v
  rw [AlternatingMap.map_smul_univ,Fin.prod_univ_succ]
  simp [b]

private theorem closedDifferentials [PerfectField k] {x : X.S}
    (h : topologicalKrullDim X.S = n) (hx : IsClosed ({x} : Set X.S))
    (s : Fin n → X.S.presheaf.stalk x)
    (hs : Ideal.span (Set.range s) = maximalIdeal _) :
    letI := X.stalkScalars x
    Submodule.span (X.S.presheaf.stalk x) (Set.range fun i =>
      D k (X.S.presheaf.stalk x) (s i)) = ⊤ := by
  let := X.stalkScalars x
  obtain ⟨u,j,hj,hu⟩ := X.parameters x h s (localDimension x hx h) hs
  have hsur : Function.Surjective j := Finite.surjective_of_injective j.injective
  have hset : Set.range (fun i => D k (X.S.presheaf.stalk x) (s i)) =
      Set.range (fun i => D k (X.S.presheaf.stalk x) (u i)) := by
    rw [← hsur.range_comp (fun i => D k (X.S.presheaf.stalk x) (u i))]
    simp [Function.comp_def,hj]
  rwa [hset]

set_option maxHeartbeats 1500000 in
private theorem pointDiscrepancy [IsAlgClosed k] (a : Modification Y X)
    (hn : IsNormal X.S) (hy : IsNormal Y.S) (hd : topologicalKrullDim X.S = ↑(d+1 : ℕ))
    {y : Y.S} (hx : IsClosed ({a.f y} : Set X.S)) (hcl : IsClosed ({y} : Set Y.S))
    (t : Fin (d+1) → X.S.presheaf.stalk (a.f y)) (s : Fin (d+1) → Y.S.presheaf.stalk y)
    (ht : Ideal.span (Set.range t) = maximalIdeal _) (hs : Ideal.span (Set.range s) = maximalIdeal _)
    (h0 : a.f.stalkMap y (t 0) = s 0)
    (he : ∀ i, i ≠ 0 → a.f.stalkMap y (t i) = s 0 * s i)
    (E : Prime Y) (hE : E.val ⤳ y)
    (K : Divisor X) (hk : IsCanonical K) (L : Divisor Y)
    (hl : IsCanonical L) (hp : PushesTo a L K) :
    ∃ c, PullbackCoeff a K E c ∧
      1 + L E - c = 1 + (d : ℝ) * (ord E (Graphs.germ Y y (s 0)) : ℝ) := by
  obtain ⟨n,hn',ω,hω,hmin⟩ := hk
  have hde : n = d+1 := by exact_mod_cast hn'.symm.trans hd
  subst n
  obtain ⟨hdY,ν,hν,hform,hcomp⟩ := a.liftFrame hn hy hd ω hω
  obtain ⟨A,hA⟩ := canonicalFromFrame hy hdY ν hν
  have hpush : PushesTo a A K := by
    intro P F he
    obtain ⟨m,hm,hs⟩ := hA F
    obtain ⟨z,hz,hz'⟩ := hmin P
    rw [hcomp F P he] at hs
    rw [hm,hz,neg_inj.mp (hs.unique hz')]
  have heq : A = L := (canonicalLift a hn hy K ⟨_,hd,ω,hω,hmin⟩).unique
    ⟨⟨_,hdY,ν,hν,hA⟩,hpush⟩ ⟨hl,hp⟩
  subst A
  obtain ⟨m,hm,hM⟩ := hA E
  let x := a.f y
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : IsScalarTower k R X.S.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ =>
      (X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) _).symm
  have htt := closedDifferentials (X := X) hd hx t ht
  have hss := closedDifferentials (X := Y) hdY hcl s hs
  let g (i) := Graphs.germ X x (t i)
  let v (i) := Graphs.germ Y y (s i)
  let w := exteriorPower.ιMulti X.F (d+1) (fun i => D k X.F (g i))
  obtain ⟨f,hf⟩ := exists_smul_eq_of_finrank_eq_one (X.topLine _ hd) hω w
  have hf0 : f ≠ 0 := by
    intro hz
    have hw : w ≠ 0 := generator_nonzero t htt (X.topLine _ hd)
    exact hw (by rw [← hf,hz,zero_smul])
  obtain ⟨V,hv,heq⟩ := canonicalParameterEquation hn x t htt ω hω hmin hf0 hf.symm
  have hv' : a.f E.val ∈ V := (hE.map a.f.continuous).mem_open V.isOpen hv
  have hpull := heq.pullCoeff a E hv'
  refine ⟨_,hpull,?_⟩
  let W := exteriorPower.ιMulti Y.F (d+1) (fun i => D k Y.F (v i))
  obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one (Y.topLine _ hdY) hν W
  have hf' := hform g f hf.symm
  have hj := jacobianWedge (k := k) (a.pull ∘ g) v
    (by simp only [Function.comp_apply,g,v,Graphs.germ,x,← a.pull_stalk,h0])
    (fun i hi => by simp only [Function.comp_apply,g,v,Graphs.germ,x,← a.pull_stalk,he i hi,map_mul])
  have he' : a.pull f = v 0 ^ d * b := by
    apply smul_left_injective Y.F hν
    dsimp only
    rw [← hf',mul_smul,hb]
    exact hj
  have hf' : a.pull f ≠ 0 := (map_ne_zero_iff _ a.pull.injective).mpr hf0
  rw [he'] at hf'
  have hb' := right_ne_zero_of_mul hf'
  have hmin' := parameter_frame_order hy y s hss ν hν hb' hb.symm E hE
  have hbe : -m = ord E b := hM.unique hmin'
  rw [hm,map_inv₀,he',ord,Scheme.ord_inv,Scheme.ord_mul (left_ne_zero_of_mul hf') hb',
    Scheme.ord_pow,show Scheme.ord b E.val = -m from hbe.symm]
  push_cast
  change _ = 1 + (d : ℝ) * (Scheme.ord (v 0) E.val : ℝ)
  ring
end Jacobian

section JetInequality
variable {m q : ℕ}

private theorem orderFromPower (a : Modification Y X) {y : Y.S} {E : Prime Y}
    (hs : E.val ⤳ y)
    (t : Y.S.presheaf.stalk y)
    (hm : (maximalIdeal _).map (a.f.stalkMap y).hom = Ideal.span {t})
    {z : X.S.presheaf.stalk (a.f y)} (hz : z ≠ 0) (h : z ∈ maximalIdeal _ ^ q) :
    (q : ℝ) * ord E (Graphs.germ Y y t) ≤ ord E (a.pull (Graphs.germ X (a.f y) z)) := by
  have hg := Ideal.mem_map_of_mem (a.f.stalkMap y).hom h
  rw [Ideal.map_pow,hm,Ideal.span_singleton_pow] at hg
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hg
  have he : a.pull (Graphs.germ X (a.f y) z) = Graphs.germ Y y t ^ q * Graphs.germ Y y u := by
    unfold Graphs.germ
    rw [← a.pull_stalk,show a.f.stalkMap y z = t^q*u from hu,map_mul,map_pow]
  have hn := (map_ne_zero a.pull).mpr (Scheme.algebraMap_functionField_ne_zero hz)
  change a.pull (Graphs.germ X (a.f y) z) ≠ 0 at hn
  rw [he] at hn ⊢
  have hgu : algebraMap _ Y.S.functionField (Y.S.presheaf.stalkSpecializes hs u) =
      Graphs.germ Y y u := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes E.val) hs)) u
  have hnu : Y.S.presheaf.stalkSpecializes hs u ≠ 0 :=
    fun h => (right_ne_zero_of_mul hn) (by rw [← hgu,h,map_zero])
  have hp : 0 ≤ Scheme.ord (Graphs.germ Y y u) E.val := by
    rw [← hgu]
    exact Scheme.ord_algebraMap_nonneg hnu
  rw [ord,ord,Scheme.ord_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),Scheme.ord_pow]
  push_cast
  exact le_add_of_nonneg_right (by exact_mod_cast hp)

private theorem anticanonicalRepresentative (π : X.S ⟶ Z.S) (K : Divisor X) (hm : 0 < m)
    (hK : IntegralDiv K) {r : X.F} (hr : r ≠ 0) (h : IsSection (m • (-K)) ⊤ 1 r) :
    ∃ D : Divisor X, 0 ≤ D ∧ RationalDiv D ∧ QRel π D (-K) ∧
      Principal (m • D - m • (-K)) r := by
  obtain ⟨H,hH,_⟩ := principalExists r hr
  let A := m • (-K) + H
  let D := (m : ℝ)⁻¹ • A
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have he : m • D = A := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hm']
  have he' : m • D - m • (-K) = H := by rw [he]; exact add_sub_cancel_left _ _
  refine ⟨D,?_,?_,⟨m,hm,?_⟩,by rw [he']; exact hH⟩
  · refine smul_nonneg (by positivity) (show 0 ≤ A from fun P => ?_)
    have hh := (unroundedSectionTest _ ⊤ _ _ hr).mp h P trivial
    rw [Nat.cast_one,one_mul,add_comm] at hh
    change 0 ≤ (m • (-K) + H) P
    rw [Finsupp.add_apply,hH.2]
    exact hh
  · intro P
    obtain ⟨z,hz⟩ := hK P
    refine ⟨(m : ℚ)⁻¹ * (m * (-z) + ord P r),?_⟩
    simp [D,A,hz,hH.2,nsmul_eq_mul]
    ring
  rw [smul_sub,he']
  refine ⟨fun _ => ⟨⊤,r,trivial,hr,fun P _ => hH.2 P⟩,
    PUnit,fun _ => ⊤,fun _ => r,by simp,fun _ => ⟨hr,fun P _ => hH.2 P⟩,fun _ _ => 1,?_,?_⟩
  · intro i j x h l hl
    simp
  · intro i j _
    simp only [Units.val_one,map_one,div_self hr]

set_option maxHeartbeats 1000000 in
private theorem boundPointOrder [IsAlgClosed k] (π : X.S ⟶ Z.S)
    (hn : IsNormal X.S) (K : Divisor X) (hK : IsCanonical K)
    (hd : topologicalKrullDim X.S = ↑(d+1 : ℕ)) {α : ℝ} (ha : 0 < α)
    (hc : ∀ D, 0 ≤ D → RationalDiv D → QRel π D (-K) → LC K (α • D))
    {y : Y.S} (a : Modification Y X) (hy : IsNormal Y.S)
    (h : BlowupOf (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({a.f y} : Set X.S))) a.f)
    (hx : IsClosed ({a.f y} : Set X.S)) (hreg : IsRegularLocalRing (X.S.presheaf.stalk (a.f y)))
    (hcl : IsClosed ({y} : Set Y.S)) (hm : 0 < m)
    (r : X.F) (hr : r ≠ 0) (hsec : IsSection (m • (-K)) ⊤ 1 r)
    (f : X.F) (hf : LocalEquation (m • (-K)) (a.f y) f)
    (z : X.S.presheaf.stalk (a.f y)) (hz : z ∈ maximalIdeal _ ^ q)
    (hz' : Graphs.germ X (a.f y) z = r*f) :
    α * q ≤ (d+1 : ℕ) * (m : ℝ) := by
  have hint : IntegralDiv K := by
    obtain ⟨_,_,_,_,hK'⟩ := hK
    exact fun P => (hK' P).imp (fun _ h => h.1)
  obtain ⟨D,hD,hD',hrel,hpr⟩ := anticanonicalRepresentative π K hm hint hr hsec
  have hlc := hc D hD hD' hrel
  obtain ⟨t,s,ht,hs,h0,hs0,hm',he⟩ := localParameters a hcl h hreg hx hd
  obtain ⟨E,hE,hE'⟩ := primeThroughNonunit hy (s 0) hs0
    (by rw [← hs]; exact Ideal.mem_span_range_self)
  let v := ord E (Graphs.germ Y y (s 0))
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast (show (1 : ℤ) ≤ v from hE')
  have hv' : (0 : ℝ) < v := lt_of_lt_of_le zero_lt_one hv
  obtain ⟨δ,⟨L,hL,hpush,hδ⟩,hδ'⟩ := hlc.2.2 Y hy a E
  obtain ⟨c,hc',hdisc⟩ := pointDiscrepancy a hn hy hd hx hcl t s ht hs h0 he E hE K hK L hL hpush
  obtain ⟨V,hvV,hfn,hf'⟩ := hf
  have hz0 : z ≠ 0 := by
    intro h
    unfold Graphs.germ at hz'
    exact mul_ne_zero hr hfn (hz'.symm.trans (by rw [h,map_zero]))
  have hjet := orderFromPower a hE (s 0) hm' hz0 hz
  rw [hz'] at hjet
  let b := (ord E (a.pull (r*f)) : ℝ)
  have hpb : PullbackCoeff a (m • D) E b := by
    have heq : EquationOn (m • D) V (r*f) := by
      refine ⟨mul_ne_zero hr hfn,fun P hp => ?_⟩
      have e := hpr.2 P
      rw [Finsupp.sub_apply,hf' P hp] at e
      rw [ord,Scheme.ord_mul hr hfn,Int.cast_add]
      exact sub_eq_iff_eq_add.mp e
    exact heq.pullCoeff a E ((hE.map a.f.continuous).mem_open V.isOpen hvV)
  have hpD : PullbackCoeff a D E ((m : ℝ)⁻¹ * b) := by
    have h' := coeffSmul hpb (m : ℝ)⁻¹
    rwa [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (m : ℝ) ≠ 0)] at h'
  have e := hδ.unique (coeffLinear hc' hpD α) hn
  have hle : α * b ≤ (m : ℝ) * ((d+1 : ℕ) * (v : ℝ)) := by
    have e' : α * ((m : ℝ)⁻¹ * b) ≤ (d+1 : ℕ) * (v : ℝ) := by
      change 1 + L E - c = 1 + (d : ℝ) * (v : ℝ) at hdisc
      push_cast
      linarith
    rwa [← mul_assoc,mul_comm α, mul_assoc,← div_eq_inv_mul,div_le_iff₀' (by positivity : (0:ℝ) < m)] at e'
  refine le_of_mul_le_mul_right ?_ hv'
  rw [mul_assoc,mul_comm ((d+1 : ℕ) : ℝ),mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hjet ha.le) hle
end JetInequality

section JetLength
variable {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]

private def jetWord (t : Fin d → R) (m : ℕ) (a : Sym (Fin (d+1)) m) :=
  (a.val.map (Fin.cons 1 t)).prod

private def jetSpace (k : Type u) [Field k] [Algebra k R] (t : Fin d → R) (m : ℕ) :
    Submodule k R := Submodule.span k (Set.range (jetWord t m))

omit [IsLocalRing R] in
private theorem jetStep (t : Fin d → R) (i : Fin (d+1)) {m : ℕ} {z : R}
    (hz : z ∈ jetSpace k t m) : (Fin.cons 1 t : Fin (d+1) → R) i * z ∈ jetSpace k t (m+1) := by
  induction hz using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,rfl⟩ := h
    let b : Sym (Fin (d+1)) (m+1) := ⟨i ::ₘ a.val,by simp⟩
    exact Submodule.subset_span ⟨b,by simp [b,jetWord]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

omit [IsLocalRing R] in
private theorem jetConstant (t : Fin d → R) (m : ℕ) (a : k) :
    algebraMap k R a ∈ jetSpace k t m := by
  induction m with
  | zero =>
    have h : (1:R) ∈ jetSpace k t 0 :=
      Submodule.subset_span ⟨⟨0,rfl⟩,by simp [jetWord]⟩
    simpa [Algebra.smul_def] using Submodule.smul_mem (jetSpace k t 0) a h
  | succ m ih => simpa using jetStep t 0 ih

private theorem jetApprox [Algebra k (ResidueField R)] [IsScalarTower k R (ResidueField R)]
    (hr : Function.Surjective (algebraMap k (ResidueField R))) (t : Fin d → R)
    (ht : Ideal.span (Set.range t) = maximalIdeal R) (m : ℕ) (x : R) :
    ∃ z ∈ jetSpace k t m, x-z ∈ maximalIdeal R ^ (m+1) := by
  induction m generalizing x with
  | zero =>
    obtain ⟨a,ha⟩ := hr (residue R x)
    rw [IsScalarTower.algebraMap_apply k R (ResidueField R)] at ha
    exact ⟨_,jetConstant t 0 a,by rw [pow_one]; exact Ideal.Quotient.eq.mp ha.symm⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := hr (residue R x)
    rw [IsScalarTower.algebraMap_apply k R (ResidueField R)] at ha
    have he : x-algebraMap k R a ∈ maximalIdeal R := Ideal.Quotient.eq.mp ha.symm
    rw [← ht] at he
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp he
    choose y hy hy' using fun i => ih (c i)
    refine ⟨algebraMap k R a + ∑ i, t i * y i,add_mem (jetConstant t _ a)
      (Submodule.sum_mem _ (fun i _ => by simpa using jetStep t i.succ (hy i))),?_⟩
    rw [← sub_sub,← hc,← Finset.sum_sub_distrib,pow_succ']
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [smul_eq_mul,mul_comm (c i),← mul_sub]
    exact Ideal.mul_mem_mul (show t i ∈ maximalIdeal R from ht ▸ Ideal.mem_span_range_self) (hy' i)

private theorem jetCard [Algebra k (ResidueField R)] [IsScalarTower k R (ResidueField R)]
    (hr : Function.Surjective (algebraMap k (ResidueField R))) (t : Fin d → R)
    (ht : Ideal.span (Set.range t) = maximalIdeal R) (m : ℕ) :
    let S := R ⧸ maximalIdeal R ^ (m+1)
    Module.Finite k S ∧ Module.finrank k S ≤ (m+d).choose d := by
  let J := maximalIdeal R ^ (m+1)
  let q := (Ideal.Quotient.mkₐ k J).toLinearMap
  let W := jetSpace k t m
  let f := q.comp W.subtype
  have hsur : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,hz,he⟩ := jetApprox hr t ht m y
    exact ⟨⟨z,hz⟩,(Ideal.Quotient.eq.mpr he).symm⟩
  have : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range _)
  refine ⟨Module.Finite.of_surjective f hsur,(LinearMap.finrank_le_finrank_of_surjective hsur).trans ?_⟩
  refine (finrank_range_le_card (jetWord t m) (R := k)).trans ?_
  rw [Sym.card_sym_eq_choose,Fintype.card_fin,show d+1+m-1 = m+d by omega,
    Nat.choose_symm_add]

attribute [local instance] Variety.scalars

private theorem dimensionByJets [IsAlgClosed k] (hx : IsNormal X.S) (x : X.S)
    (hcl : IsClosed ({x} : Set X.S)) (hd : topologicalKrullDim X.S = d)
    (hreg : IsRegularLocalRing (X.S.presheaf.stalk x)) (D : Divisor X) (hD : ∃ f, LocalEquation D x f)
    (m : ℕ) (hvan : ∀ r : X.F, r ≠ 0 → IsSection D ⊤ 1 r →
      ∀ f, LocalEquation D x f → ∀ z : X.S.presheaf.stalk x,
        Graphs.germ X x z = r*f → z ∉ maximalIdeal _ ^ (m+1)) :
    Module.Finite k (Submodule.span k (complete D 1)) ∧ hZero D ≤ (m+d).choose d := by
  have := X.locallyFiniteType
  let R := X.S.presheaf.stalk x
  let := X.stalkScalars x
  have : Module.Finite k (ResidueField R) := residueFinite X x hcl
  obtain ⟨t,ht⟩ := parameterList (localDimension x hcl hd)
  have hr : Function.Surjective (algebraMap k (ResidueField R)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  obtain ⟨hfin,hcard⟩ := jetCard hr t ht m
  let S := Submodule.span k (complete D 1)
  obtain ⟨f,V,hv,hf,he⟩ := hD
  have hex (r : S) : ∃ u : R, algebraMap R X.F u = r.val * f := by
    by_cases h : r.val = 0
    · exact ⟨0,by rw [map_zero,h,zero_mul]⟩
    apply germ_of_order_nonneg hx hv
    intro P hP
    have h' := (unroundedSectionTest D ⊤ 1 r.val h).mp
      (section_span_mem hx D r.val r.property) P trivial
    rw [he P hP,Nat.cast_one,one_mul] at h'
    rw [ord,Scheme.ord_mul h hf]
    exact_mod_cast h'
  choose a ha using hex
  have hinj := FaithfulSMul.algebraMap_injective R X.F
  let l : S →ₗ[k] R :=
    { toFun := a
      map_add' := fun r u => hinj (by rw [ha,map_add,ha,ha,Submodule.coe_add,add_mul])
      map_smul' := fun c r => hinj (by
        change algebraMap R X.F (a (c • r)) = algebraMap R X.F (c • a r)
        have hsc : algebraMap R X.F (algebraMap k R c) = algebraMap k X.F c :=
          X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)
            (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop) c)
        rw [ha,Algebra.smul_def,map_mul,hsc,ha,Submodule.coe_smul_of_tower,
          Algebra.smul_def,mul_assoc]) }
  let g := (Ideal.Quotient.mkₐ k (maximalIdeal R ^ (m+1))).toLinearMap.comp l
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr fun r hr => ?_
    change r = 0
    by_contra hn
    exact hvan r.val (fun h => hn (Subtype.ext h)) (section_span_mem hx D _ r.property) f
      ⟨V,hv,hf,he⟩ (a r) (ha r) (Ideal.Quotient.eq_zero_iff_mem.mp hr)
  exact ⟨Module.Finite.of_injective g hi,(LinearMap.finrank_le_finrank_of_injective hi).trans hcard⟩
end JetLength

open Filter
open scoped Topology
attribute [local instance] Variety.scalars

/-- The number of independent anticanonical sections is at most the
dimension of the jets of order ⌊d*m/α⌋ at a smooth closed point. -/
theorem jetBound [IsAlgClosed k] {π : X.S ⟶ Z.S}
    (hn : IsNormal X.S) (K : Divisor X) (hK : IsCanonical K)
    (hd : topologicalKrullDim X.S = d) (hd' : 0 < d) {α : ℝ} (ha : 0 < α)
    (hc : ∀ D, 0 ≤ D → RationalDiv D → QRel π D (-K) → LC K (α • D))
    (m : ℕ) (hm : 0 < m) :
    Module.Finite k (Submodule.span k (complete (m • (-K)) 1)) ∧
      hZero (m • (-K)) ≤ (⌊(d : ℝ)/α*m⌋₊ + d).choose d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd'.ne'
  have := X.locallyFiniteType
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨U,hu,hU⟩ := Applications.regularLocus X
  let D := m • (-K)
  have hV : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let V : X.S.Opens := ⟨(support D)ᶜ,hV.isOpen_compl⟩
  obtain ⟨x,⟨hx,hx'⟩,hcl⟩ := nonempty_inter_closedPoints (Z := ((U ⊓ V : X.S.Opens) : Set X.S))
    ⟨genericPoint X.S,hu,Session3.genericOutside D⟩ (U ⊓ V).isOpen.isLocallyClosed
  have hreg := (hU x).mp hx
  have hm' : ∃ f, LocalEquation (m • (-K)) x f := by
    refine ⟨1,V,hx',one_ne_zero,fun P hP => ?_⟩
    have hz : D P = 0 := Finsupp.notMem_support_iff.mp fun h =>
      hP (Set.mem_iUnion₂.mpr ⟨P,h,subset_closure (Set.mem_singleton _)⟩)
    simpa [D,ord] using hz
  obtain ⟨Y,a,hy,hb,y,rfl,hy'⟩ := pointBlowup hn x hcl hreg hd
  refine dimensionByJets hn _ hcl hd hreg _ hm' _ (fun r hr hs f hf z hz h => ?_)
  have he := boundPointOrder π hn K hK hd ha hc a hy hb hcl hreg hy' hm r hr hs f hf z h hz
  rw [Nat.cast_add,Nat.cast_one] at he
  have hlt := Nat.lt_floor_add_one ((↑(e+1 : ℕ) : ℝ)/α*m)
  have hlt' : (↑(e+1 : ℕ) : ℝ)*m / α < ↑⌊(↑(e+1 : ℕ) : ℝ)/α*m⌋₊ + 1 :=
    (div_mul_eq_mul_div _ _ _).symm.trans_lt hlt
  have hlt := (div_lt_iff₀' ha).mp hlt'
  exact hlt.not_ge he

private theorem normJetBound {m N : ℕ} (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a)
    (h : N ≤ (⌊a*m⌋₊ + d).choose d) :
    (d.factorial : ℝ) * N / (m : ℝ)^d ≤ (a + (d : ℝ) / m)^d := by
  let t := ⌊a*m⌋₊ + d
  have hb : d.factorial * N ≤ t^d := by
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow t d
  have hm' : 0 < (m : ℝ) := by positivity
  have hu : (t : ℝ) / m ≤ a + (d : ℝ) / m := by
    rw [show (t : ℝ) = (⌊a*m⌋₊ : ℝ)+d by exact Nat.cast_add _ _,add_div]
    exact add_le_add_left ((div_le_iff₀ hm').mpr (Nat.floor_le (by positivity))) _
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu d)
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)

section GrowthLimit
private lemma lowerDegreeTerm {f : ℕ → ℝ} {a : ℝ} {b d : ℕ}
    (h : Tendsto (fun m : ℕ => f m / (m : ℝ)^b) atTop (𝓝 a)) (hd : b < d) :
    Tendsto (fun m : ℕ => f m / (m : ℝ)^d) atTop (𝓝 0) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh := h.mul (hinv.pow (d-b))
  rw [zero_pow (by omega : d-b ≠ 0),mul_zero] at hh
  simpa only [div_eq_mul_inv,inv_pow,mul_assoc,← mul_inv,← pow_add,Nat.add_sub_of_le hd.le] using hh
private lemma polynomialGrowthLimit (P : Polynomial ℚ) :
    Tendsto (fun m : ℕ => ((P.eval (m : ℚ) : ℚ) : ℝ) / (m : ℝ)^P.natDegree)
      atTop (𝓝 (P.leadingCoeff : ℝ)) := by
  let c (i : ℕ) (m : ℕ) := (P.coeff i : ℝ) * (m : ℝ)^i
  have h (i : ℕ) : Tendsto (fun m : ℕ => c i m / (m : ℝ)^i) atTop (𝓝 (P.coeff i : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact (mul_div_cancel_right₀ _ (pow_ne_zero i (Nat.cast_ne_zero.mpr hm.ne'))).symm
  have he (i : ℕ) (hi : i ∈ Finset.range P.natDegree) :=
    lowerDegreeTerm (h i) (Finset.mem_range.mp hi)
  have hh := (tendsto_finsetSum _ he).add (h P.natDegree)
  rw [Finset.sum_const_zero,zero_add,Polynomial.coeff_natDegree] at hh
  refine hh.congr' ?_
  filter_upwards with m
  simp only [Polynomial.eval_eq_sum_range,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    Finset.sum_range_succ,add_div,Finset.sum_div,c]


private theorem ratioNatDiv {N : ℕ} (hN : 0 < N) :
    Tendsto (fun m : ℕ => ((m/N : ℕ) : ℝ)/m) atTop (𝓝 (1/(N : ℝ))) := by
  have hN' : 0 < (N : ℝ) := by positivity
  have hh := (tendsto_const_nhds (x := (1/(N : ℝ)))).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    have h : (m : ℝ) < ↑(m/N : ℕ) * (N:ℝ) + N := by exact_mod_cast (Nat.lt_div_mul_add (a := m) hN)
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [div_le_div_iff₀ (by positivity) hN',one_mul]
  exact_mod_cast Nat.div_mul_le_self m N

private theorem changeIndex {h : ℕ → ℕ} {N : ℕ} {v : ℝ}
    (hv : Growth (fun i => h (i*N)) d v) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hr : Tendsto (fun m => (f m : ℝ) / m) atTop (𝓝 (1/(N : ℝ)))) :
    Tendsto (fun m : ℕ => (d.factorial : ℝ) * h (f m*N) / (m : ℝ)^d)
      atTop (𝓝 (v*(1/(N : ℝ))^d)) := by
  unfold Growth at hv
  refine ((hv.comp hf).mul (hr.pow d)).congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m hm hm'
  simp only [Function.comp_apply,div_pow]
  field_simp

/-- A Hilbert limit on sufficiently divisible multiples gives the same
normalized limit on all multiples when one can move forward any large step. -/
private theorem interpolateGrowth {h : ℕ → ℕ} {N M : ℕ} {v : ℝ}
    (hN : 0 < N) (hv : Growth (fun i => h (i*N)) d v)
    (hm : ∀ i j : ℕ, i + M ≤ j → h i ≤ h j) :
    Growth h d (v * (1/(N : ℝ))^d) := by
  let f := fun m => m/N - M
  let g := fun m => m/N + (M+1)
  have ht := Nat.tendsto_div_const_atTop hN.ne'
  have hf : Tendsto f atTop atTop := (tendsto_sub_atTop_nat M).comp ht
  have hg : Tendsto g atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_right _ (M+1)) ht
  have hm' (m : ℕ) := (tendsto_const_nhds (x := (m : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hf' : Tendsto (fun m => (f m : ℝ) / m) atTop (𝓝 (1/(N : ℝ))) := by
    have h' := (ratioNatDiv hN).sub (hm' M)
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [ht.eventually (eventually_ge_atTop M)] with m he
    simp only [f,Nat.cast_sub he,sub_div]
  have hg' : Tendsto (fun m => (g m : ℝ) / m) atTop (𝓝 (1/(N : ℝ))) := by
    have h' := (ratioNatDiv hN).add (hm' (M+1))
    rw [add_zero] at h'
    simpa only [g,Nat.cast_add,add_div] using h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (changeIndex hv f hf hf') (changeIndex hv g hg hg') ?_ ?_
  · filter_upwards [ht.eventually (eventually_ge_atTop M)] with m he
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (hm _ _ ?_)) (Nat.cast_nonneg _)) (by positivity)
    have he' : M ≤ m/N := he
    unfold f
    rw [Nat.sub_mul]
    have := Nat.div_mul_le_self m N
    have := Nat.mul_le_mul_right N he'
    have := Nat.le_mul_of_pos_right M hN
    omega
  filter_upwards with m
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (hm _ _ ?_)) (Nat.cast_nonneg _)) (by positivity)
  unfold g
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  have := Nat.lt_div_mul_add (a := m) hN
  have := Nat.le_mul_of_pos_right M hN
  omega

end GrowthLimit

section Compare
open scoped Pointwise
private theorem completeScale (D : Divisor X) (i : ℕ) : complete (i • D) 1 = complete D i := by
  ext s
  change IsSection _ _ _ _ ↔ IsSection _ _ _ _
  simp only [IsSection,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_one,one_mul]

/-- Multiplication by a nonzero section injects a smaller complete system. -/
private theorem compareHZero (D : Divisor X) (i j : ℕ) {t : X.F} (ht : t ≠ 0)
    (h : IsSection D ⊤ j t)
    (hf : Module.Finite k (Submodule.span k (complete ((i+j) • D) 1))) :
    Module.Finite k (Submodule.span k (complete (i • D) 1)) ∧
      hZero (i • D) ≤ hZero ((i+j) • D) := by
  let S (i : ℕ) := Submodule.span k (complete D i)
  have hmul : S i * S j ≤ S (i+j) := by
    unfold S
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact sectionMul D _ i j x y hx hy
  let f : S i →ₗ[k] S (i+j) :=
    { toFun := fun s => ⟨s.val * t,hmul (Submodule.mul_mem_mul s.property
        (Submodule.subset_span h : t ∈ S j))⟩
      map_add' := fun a b => Subtype.ext (add_mul _ _ _)
      map_smul' := fun c a => Subtype.ext (smul_mul_assoc _ _ _) }
  have hi : Function.Injective f :=
    fun _ _ e => Subtype.ext (mul_right_cancel₀ ht (congrArg Subtype.val e))
  rw [completeScale] at hf
  change Module.Finite k (Submodule.span k (complete (i • D) 1)) ∧
    Module.finrank k (Submodule.span k (complete (i • D) 1)) ≤
      Module.finrank k (Submodule.span k (complete ((i+j) • D) 1))
  rw [completeScale,completeScale]
  exact ⟨Module.Finite.of_injective f hi,LinearMap.finrank_le_finrank_of_injective hi⟩

private theorem forwardHZero (D : Divisor X) (hx : IsNormal X.S) (ha : AbsoluteAmple D)
    {N : ℕ} (hN : 0 < N) (hfin : ∀ i : ℕ, 0 < i →
      Module.Finite k (Submodule.span k (complete ((i*N) • D) 1))) :
    ∃ M : ℕ, ∀ i j : ℕ, i+M ≤ j → hZero (i • D) ≤ hZero (j • D) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ampleDominates hx ha 0)
  have aux (i j : ℕ) (hij : i+M ≤ j)
      (hj : Module.Finite k (Submodule.span k (complete (j • D) 1))) :
      Module.Finite k (Submodule.span k (complete (i • D) 1)) ∧ hZero (i • D) ≤ hZero (j • D) := by
    obtain ⟨t,ht,h⟩ := hM (j-i) (by omega)
    have hs : IsSection D ⊤ (j-i) t :=
      (unroundedSectionTest _ _ _ _ ht).mpr (fun P _ => h P)
    have he : i+(j-i) = j := by omega
    simpa only [he] using compareHZero D i (j-i) ht hs (by rw [he]; exact hj)
  exact ⟨M,fun i j hij => (aux i j hij (aux j ((j+M+1)*N)
    (Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hN))
    (hfin _ (Nat.succ_pos _))).1).2⟩

private theorem volumeOnMultiples [IsAlgClosed k] (hx : IsNormal X.S)
    (hp : IsHProjective X.toSpec) (hd : topologicalKrullDim X.S = d)
    (D : Divisor X) (ha : AbsoluteAmple D) {N : ℕ} (hN : 0 < N) (hc : Cartier (N • D)) :
    ∃ v : ℝ, Growth (fun i => hZero ((i*N) • D)) d v := by
  obtain ⟨Z,π,hZ,hπ,m,c,B,hB,he⟩ := ha
  have ha' : AbsAmple (N • D) := by
    refine ⟨Z,π,hZ,hπ,m,fun i => (N : ℝ)*c i,B,fun i =>
      ⟨mul_pos (by positivity) (hB i).1,(hB i).2⟩,?_⟩
    rw [he,← Nat.cast_smul_eq_nsmul ℝ,Finset.smul_sum]
    simp only [mul_smul]
  obtain ⟨P,hdP,hp',hP⟩ := ampleHilbertGrowth hx hp d hd _ hc ha'
  have h := polynomialGrowthLimit P
  rw [hdP] at h
  refine ⟨_,(h.const_mul (d.factorial : ℝ)).congr' ?_⟩
  filter_upwards [hP] with i hi
  rw [hi,Rat.cast_natCast,← mul_div_assoc,mul_smul]

private theorem cartierTimes (D : Divisor X) (hc : Cartier D) (m : ℕ) : Cartier (m • D) := by
  intro x
  obtain ⟨V,f,hv,hf,h⟩ := hc x
  refine ⟨V,f^m,hv,pow_ne_zero _ hf,fun P hp => ?_⟩
  rw [Finsupp.smul_apply,h P hp,nsmul_eq_mul,ord,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]
end Compare

/-- Count jets after blowing up a smooth closed point. The common lc
threshold bounds the order of every effective rational anticanonical member.
After the estimate on Cartier multiples, interpolate using sections of all
large multiples of the ample anticanonical divisor. -/
theorem anticanonicalVolume [IsAlgClosed k] (π : X.S ⟶ Z.S) (I : Set ℚ)
    (K B : Divisor X) (h : RankOneCompletion π K B I)
    (hd : topologicalKrullDim X.S = d) (hdp : 0 < d)
    (α : ℝ) (ha : 0 < α)
    (hc : ∀ D, 0 ≤ D → RationalDiv D → QRel π D (-K) → LC K (α • D)) :
    ∃ v : ℝ, Volume (-K) d v ∧ v ≤ ((d : ℝ)/α)^d := by
  obtain ⟨hZ,hπ,_,hf,hA,hk,_⟩ := h
  have hx := hk.1.1
  have hK := hk.1.2.1
  have hp : IsHProjective X.toSpec := by
    have : IsProper π := isProper_of_isProjectiveMorphism _ hπ.1.1
    exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
      ⟨X.quasiProjective,by rw [← hπ.1.2]; infer_instance⟩
  have hint : IntegralDiv (-K) := by
    obtain ⟨_,_,_,_,h⟩ := hK
    intro P
    obtain ⟨m,hm,_⟩ := h P
    exact ⟨-m,by rw [Finsupp.neg_apply,hm,Int.cast_neg]⟩
  obtain ⟨N,hN,hC⟩ := hf (-K) hint
  have hbound (i : ℕ) (hi : 0 < i) := jetBound hx K hK hd hdp ha hc (i*N)
    (mul_pos hi hN)
  have habs : AbsoluteAmple (-K) := ⟨Z,π,hZ,hπ.1,hA⟩
  obtain ⟨v,hv⟩ := volumeOnMultiples hx hp hd (-K) habs hN hC
  obtain ⟨M,hM⟩ := forwardHZero (-K) hx habs hN (fun i hi => (hbound i hi).1)
  have hlim := interpolateGrowth (h := fun i => hZero (i • (-K))) hN hv hM
  refine ⟨v * (1/(N : ℝ))^d,?_,?_⟩
  · have he (i : ℕ) :
        Module.finrank k (Submodule.span k (complete (-K) i)) = hZero (i • (-K)) := by
      rw [← completeScale]
      rfl
    unfold Volume
    simp_rw [he]
    exact hlim
  · unfold Growth at hlim
    have ht : Tendsto (fun i : ℕ => i*N) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right _ hN) tendsto_id
    have hl := (tendsto_const_nhds (x := (d : ℝ)/α)).add
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at hl
    apply le_of_tendsto_of_tendsto (hlim.comp ht) ((hl.pow d).comp ht)
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact normJetBound (mul_pos hi hN) (by positivity) (hbound i hi).2
end BCHM.Bounded
end
