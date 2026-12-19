module

public import BCHM.Session2.ResolutionLocus
public import BCHM.Session2.ResolutionBlowup
public import BCHM.Session2.ResolutionPlaceAlgebra
public import BCHM.Session2.ResolutionTransport
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

/-! The contraction from the valuation ring gives an ideal supported on the centre. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.IdealSheafData
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y T : Variety k}

theorem stalk_fractions (a : Modification Y X) (y : Y.S) (s : Y.S.presheaf.stalk y) :
    ∃ b c : X.S.presheaf.stalk (a.f y), (a.f.stalkMap y).hom c ≠ 0 ∧
      (a.f.stalkMap y).hom b = (a.f.stalkMap y).hom c * s := by
  let S := Y.S.presheaf.stalk y
  let R := X.S.presheaf.stalk (a.f y)
  obtain ⟨b, c, hc, hb⟩ := IsFractionRing.div_surjective R
    (a.pull.symm (algebraMap S Y.S.functionField s))
  have hc' := (map_ne_zero_iff _ (IsFractionRing.injective R X.S.functionField)).mpr (nonZeroDivisors.ne_zero hc)
  refine ⟨b, c, ?_, IsFractionRing.injective S Y.S.functionField ?_⟩
  · intro hz
    have h := stalk_comm a y c
    rw [hz, map_zero] at h
    exact hc' ((map_eq_zero_iff _ a.pull.injective).mp h)
  · have he := (div_eq_iff hc').mp hb
    rw [map_mul, ← stalk_comm, ← stalk_comm, he, map_mul, a.pull.apply_symm_apply, mul_comm]

private theorem contracted_ideal {R : CommRingCat.{u}} [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [Ring.KrullDimLE 1 R]
    (b : R) (hb : b ≠ 0) :
    ∃ J : (Spec R).IdealSheafData,
      (J.support : Set (Spec R)) ⊆ {IsLocalRing.closedPoint R} ∧
      J.ideal ⟨⊤, isAffineOpen_top _⟩ = (Ideal.span {b}).map (Scheme.ΓSpecIso R).inv.hom := by
  let K := (Ideal.span {b}).map (Scheme.ΓSpecIso R).inv.hom
  refine ⟨ofIdealTop K, ?_, by simp [K]⟩
  rw [coe_support_ofIdealTop, Spec_zeroLocus, ← Ideal.coe_comap]
  have he : K.comap (Scheme.ΓSpecIso R).inv.hom = Ideal.span {b} :=
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
  rw [he]
  intro p hp
  have hn : p.asIdeal ≠ ⊥ := by
    intro hz
    exact hb (show b ∈ (⊥ : Ideal R) from hz ▸ hp (Ideal.mem_span_singleton_self _))
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
    (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance p.asIdeal hn p.isPrime))

private theorem push_ideal (a : Modification Y X) (y : Y.S) (J : (Spec (Y.S.presheaf.stalk y)).IdealSheafData)
    (U : X.S.affineOpens) (hu : a.f y ∈ U.val) :
    ((J.map (Y.S.fromSpecStalk y ≫ a.f)).ideal U).map
      (X.S.presheaf.germ _ (a.f y) hu).hom =
      ((J.ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (Y.S.presheaf.stalk y)).inv.hom).comap (a.f.stalkMap y).hom := by
  let S := Y.S.presheaf.stalk y
  let R := X.S.presheaf.stalk (a.f y)
  let q := Y.S.fromSpecStalk y ≫ a.f
  have he : q ⁻¹ᵁ U.val = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem q (by
    unfold q
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint]
    exact hu)
  have ha : IsAffineOpen (q ⁻¹ᵁ U.val) := by rw [he]; exact isAffineOpen_top _
  let _ : Algebra Γ(X.S, U.val) R := X.S.presheaf.algebra_section_stalk ⟨_, hu⟩
  let p := U.property.primeIdealOf ⟨a.f y, hu⟩
  have : IsLocalization.AtPrime R p.asIdeal := U.property.isLocalization_stalk ⟨_, hu⟩
  have hr : (J.ideal ⟨q ⁻¹ᵁ U.val, ha⟩).comap
      ((Spec S).presheaf.map (homOfLE le_top).op).hom = J.ideal ⟨⊤, isAffineOpen_top _⟩ := by
    generalize q ⁻¹ᵁ U.val = W at he ha ⊢
    subst W
    simp
  have hc : (J.map q).ideal U =
      ((((J.ideal ⟨q ⁻¹ᵁ U.val, ha⟩).comap
        ((Spec S).presheaf.map (homOfLE le_top).op).hom).comap (Scheme.ΓSpecIso S).inv.hom).comap
          (a.f.stalkMap y).hom).comap (X.S.presheaf.germ _ (a.f y) hu).hom := by
    rw [ideal_map J q U ha]
    unfold q
    erw [Scheme.Hom.comp_app, Scheme.fromSpecStalk_app (x := y)
      (show y ∈ a.f ⁻¹ᵁ U.val from hu), ← Category.assoc, ← a.f.germ_stalkMap]
    rfl
  rw [hc, hr]
  exact IsLocalization.map_under p.asIdeal.primeCompl R _

theorem valuation_ideal (a : Modification Y X) (y : Y.S) (hy : Order.coheight y = 1)
    (b : Y.S.presheaf.stalk y) (hb : b ≠ 0) :
    ∃ I : X.S.IdealSheafData, (I.support : Set X.S) ⊆ closure {a.f y} ∧
      ∀ (U : X.S.affineOpens) (hu : a.f y ∈ U.val),
        (I.ideal U).map (X.S.presheaf.germ _ (a.f y) hu).hom =
          (Ideal.span {b}).comap (a.f.stalkMap y).hom := by
  have : Ring.KrullDimLE 1 (Y.S.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  obtain ⟨J, hJ, htop⟩ := contracted_ideal b hb
  refine ⟨J.map (Y.S.fromSpecStalk y ≫ a.f), ?_, fun U hu => ?_⟩
  · rw [support_map, Closeds.coe_closure]
    apply closure_mono
    rintro _ ⟨p, hp, rfl⟩
    erw [show p = IsLocalRing.closedPoint (Y.S.presheaf.stalk y) from hJ hp,
      Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint]
    exact Set.mem_singleton _
  · rw [push_ideal a y J U hu, htop, Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)]

end BCHM.Resolution
end
end

/-! A normal modification displaying a divisorial valuation away from its centre. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.IdealSheafData
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y T W : Variety k}

private theorem normal_over_iso (a : Modification Y X) (hx : IsNormal X.S)
    (V : X.S.Opens) (hi : IsIso (a.f ∣_ V)) :
    IsNormal (a.f ⁻¹ᵁ V).toScheme := by
  apply (isNormal_iff_stalk_normal _).mpr
  intro y
  let q := (a.f ∣_ V) ≫ V.ι
  have : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion ((a.f ∣_ V) ≫ V.ι))
  let e := (asIso (q.stalkMap y)).commRingCatIsoToRingEquiv
  have : IsDomain ((a.f ⁻¹ᵁ V).toScheme.presheaf.stalk y) :=
    Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, @IsIntegrallyClosed.of_equiv _ _ _ _ e (hx.stalk_normal _)⟩

theorem normalized_blowup (hx : IsNormal X.S) (I : X.S.IdealSheafData) (hn : I ≠ ⊥) :
    ∃ (Y : Variety k) (a : Modification Y X), IsNormal Y.S ∧
      (∀ x ∉ I.support, ∃ V : X.S.Opens, x ∈ V ∧ IsIso (a.f ∣_ V)) ∧
      (∀ y : Y.S, ∃ A : Y.S.affineOpens, y ∈ A.1 ∧ ∃ t : Γ(Y.S, A.1),
        t ∈ nonZeroDivisors _ ∧ (I.comap a.f).ideal A = Ideal.span {t}) := by
  let V : X.S.Opens := I.support.compl
  have hv : I.comap V.ι = ⊤ := by
    apply (support_eq_bot_iff _).mp
    rw [support_comap]
    exact bot_unique fun x hx => (x.property hx).elim
  have hc : Stacks.Divisors.IsEffectiveCartierDivisor (I.comap V.ι) := by
    rw [hv]; exact Stacks.Divisors.isEffectiveCartierDivisor_top
  obtain ⟨T, a, ha, hi⟩ := blowUp_open (X := X) I hn V hc
  obtain ⟨Y, b, hy, hb⟩ := normalization T
  refine ⟨Y, compose a b, hy, ?_, ?_⟩
  · intro x hxV
    obtain ⟨z, hz⟩ := surjective (compose a b) x
    have hz' : a.f (b.f z) ∈ V := hz.symm ▸ (show x ∈ V from hxV)
    let U := a.f ⁻¹ᵁ V
    have : Nonempty U.toScheme := ⟨⟨b.f z, hz'⟩⟩
    have : Nonempty (b.f ⁻¹ᵁ U).toScheme := ⟨⟨z, hz'⟩⟩
    have := isIntegral_of_isOpenImmersion U.ι
    have := isIntegral_of_isOpenImmersion (b.f ⁻¹ᵁ U).ι
    have : IsNormal U.toScheme := normal_over_iso a hx V ha
    have : AlgebraicGeometry.IsFinite (b.f ∣_ U) := inferInstance
    have hbi := isIso_of_isIntegralHom_of_isBirational_of_isNormal _ ((birational b).morphismRestrict U)
    exact ⟨V, hxV, restrict_comp b.f a.f V hbi ha⟩
  · change ∀ y : Y.S, ∃ A : Y.S.affineOpens, y ∈ A.1 ∧ ∃ t : Γ(Y.S, A.1),
      t ∈ nonZeroDivisors _ ∧ (I.comap (b.f ≫ a.f)).ideal A = Ideal.span {t}
    rw [comap_comp]
    apply invertible_pull
    intro x
    obtain ⟨U, hU, hx, t, ht, hgen⟩ :=
      Stacks.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ hi x
    exact ⟨⟨U, hU⟩, hx, t, isRegular_iff_mem_nonZeroDivisors.mp ht, hgen⟩

private theorem principal_stalk (I : X.S.IdealSheafData) (a : Modification T X)
    (z : T.S) (U : X.S.affineOpens) (hu : a.f z ∈ U.val)
    (hi : ∃ A : T.S.affineOpens, z ∈ A.val ∧ ∃ t : Γ(T.S, A.val),
      t ∈ nonZeroDivisors _ ∧ (I.comap a.f).ideal A = Ideal.span {t}) :
    ∃ c : T.S.presheaf.stalk z,
      ((I.ideal U).map (X.S.presheaf.germ U.val (a.f z) hu).hom).map (a.f.stalkMap z).hom =
        Ideal.span {c} := by
  obtain ⟨A, ha, t, _, ht⟩ := hi
  obtain ⟨V, hV, hz, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show z ∈ a.f ⁻¹ᵁ U.val from hu)
  have h : V ≤ a.f ⁻¹ᵁ U.val := hsub
  have hgen := ideal_germ (I.comap a.f) z ⟨V, hV⟩ A hz ha
  rw [ht, Ideal.map_span, Set.image_singleton,
    Stacks.IdealSheaf.ideal_comap_appLE I a.f U ⟨V, hV⟩ h, Ideal.map_map,
    ← CommRingCat.hom_comp] at hgen
  refine ⟨(T.S.presheaf.germ A.val z ha).hom t, ?_⟩
  rw [Ideal.map_map, ← CommRingCat.hom_comp, a.f.germ_stalkMap, ← hgen]
  have hg : a.f.appLE U.val V h ≫ T.S.presheaf.germ V z hz =
      a.f.app U.val ≫ T.S.presheaf.germ (a.f ⁻¹ᵁ U.val) z hu := by
    rw [Scheme.Hom.appLE, Category.assoc, T.S.presheaf.germ_res]
  exact congrArg (fun f => (I.ideal U).map (CommRingCat.Hom.hom f)) hg.symm

private theorem cast_principal {x x' : X.S} (e : x = x') (I : X.S.IdealSheafData)
    (U : X.S.affineOpens) (hu : x ∈ U.val) (A : CommRingCat.{u}) (q : X.S.presheaf.stalk x' ⟶ A)
    (h : ∃ c : A, ((I.ideal U).map (X.S.presheaf.germ _ x' (e ▸ hu)).hom).map q.hom =
      Ideal.span {c}) :
    ∃ c : A, ((I.ideal U).map (X.S.presheaf.germ _ x hu).hom).map
      ((X.S.presheaf.stalkCongr (.of_eq e)).hom ≫ q).hom = Ideal.span {c} := by
  subst x'
  simpa using h

private theorem compare_stalk (a : Modification Y X) (b : Modification T X)
    (d : Modification W Y) (c : Modification W T) (h : d.f ≫ a.f = c.f ≫ b.f)
    (hy : IsNormal Y.S) (y : Y.S) (he : Order.coheight y = 1) (w : W.S) (hw : d.f w = y)
    (hu : (a.f.stalkMap y).hom.EssFiniteType) (r : X.S.presheaf.stalk (a.f y))
    (hr : (a.f.stalkMap y).hom r ≠ 0)
    (hgen : ∀ x ∈ hu.finset, ∃ s, (a.f.stalkMap y).hom s = (a.f.stalkMap y).hom r * x)
    (I : X.S.IdealSheafData)
    (hI : ∀ (U : X.S.affineOpens) (hU : a.f y ∈ U.val),
      (I.ideal U).map (X.S.presheaf.germ _ (a.f y) hU).hom =
        (Ideal.span {(a.f.stalkMap y).hom r}).comap (a.f.stalkMap y).hom)
    (hb : ∀ z : T.S, ∃ A : T.S.affineOpens, z ∈ A.val ∧ ∃ t : Γ(T.S, A.val),
      t ∈ nonZeroDivisors _ ∧ (I.comap b.f).ideal A = Ideal.span {t}) :
    Order.coheight (c.f w) = 1 := by
  subst y
  let z := c.f w
  have e : a.f (d.f w) = b.f z := congrArg (fun q : W.S ⟶ X.S => q w) h
  let φ := (X.S.presheaf.stalkCongr (.of_eq e)).hom ≫ b.f.stalkMap z
  have hcomp : φ ≫ c.f.stalkMap w = a.f.stalkMap (d.f w) ≫ d.f.stalkMap w := by
    have hh := Scheme.Hom.stalkMap_congr_hom _ _ h w
    exact (Category.assoc _ _ _).trans
      ((congrArg ((X.S.presheaf.stalkCongr (.of_eq e)).hom ≫ ·)
        (Scheme.Hom.stalkMap_comp c.f b.f w).symm).trans
          (hh.symm.trans (Scheme.Hom.stalkMap_comp d.f a.f w)))
  have hi : Function.Injective (c.f.stalkMap w).hom := by
    intro x y hxy
    apply IsFractionRing.injective _ T.S.functionField
    apply c.pull.injective
    rw [stalk_comm, stalk_comm, hxy]
  have hs : Function.Surjective (c.f.stalkMap w).hom := by
    refine surjective_of_principal _ hu r hr hgen φ.hom (c.f.stalkMap w).hom
      (d.f.stalkMap w).hom (bijective_stalkMap d hy w he) ?_ ?_
    · exact fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) t
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f (d.f w)))
    rw [← hI ⟨U, hU⟩ hx]
    exact cast_principal e I ⟨U, hU⟩ hx _ _ (principal_stalk I b z ⟨U, hU⟩ (e ▸ hx) (hb z))
  have hd := ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective _ ⟨hi, hs⟩)
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, coheight_one d hy w he] at hd
  exact WithBot.coe_injective hd

theorem display (hx : IsNormal X.S) (a : Modification Y X) (hy : IsNormal Y.S) (E : Prime Y) :
    ∃ (T : Variety k) (b : Modification T X), IsNormal T.S ∧
      (∃ P : Prime T, ∀ t : X.F, ord P (b.pull t) = ord E (a.pull t)) ∧
      ∀ x : X.S, x ∉ closure {a.f E.val} → ∃ V : X.S.Opens, x ∈ V ∧ IsIso (b.f ∣_ V) := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have hu := LocallyOfFiniteType.stalkMap a.f E.val
  obtain ⟨r, hr, hgen⟩ := common_denominator (a.f.stalkMap E.val).hom (stalk_fractions a E.val) hu.finset
  obtain ⟨I, hs, hI⟩ := valuation_ideal a E.val E.property _ hr
  have hn : I ≠ ⊥ := by
    intro h
    obtain ⟨U, hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f E.val))
    have hm : r ∈ (I.ideal ⟨U, hU⟩).map (X.S.presheaf.germ U (a.f E.val) hxU).hom := by
      rw [hI ⟨U, hU⟩ hxU]; exact Ideal.mem_span_singleton_self _
    rw [h] at hm
    change r ∈ (⊥ : Ideal Γ(X.S, U)).map _ at hm
    rw [Ideal.map_bot, Ideal.mem_bot] at hm
    exact hr (hm ▸ map_zero _)
  obtain ⟨T, b, ht, hi, hb⟩ := normalized_blowup hx I hn
  obtain ⟨W, d, c, h, _⟩ := graph a b
  obtain ⟨w, hw⟩ := surjective d E.val
  have hp := compare_stalk a b d c h hy E.val E.property w hw hu r hr hgen I hI hb
  refine ⟨T, b, ht, ⟨⟨c.f w, hp⟩, fun t => ?_⟩, fun x h => hi x fun h' => h (hs h')⟩
  change T.S.ord (b.pull t) (c.f w) = Y.S.ord (a.pull t) E.val
  have hd : Order.coheight (d.f w) = 1 := hw.symm ▸ E.property
  rw [← ord_pull c ht w hp, pull_comp b c (compose a d) h.symm,
    ← pull_comp a d (compose a d) rfl, ord_pull d hy w hd, hw]

end BCHM.Resolution
end
end

