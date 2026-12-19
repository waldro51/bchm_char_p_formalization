module

public import BCHM.Session2.ResolutionFanInitial
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes
import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.RingTheory.IntegrallyClosed.Defs

/-! The normalized blowup tested on spectra of local subrings. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.Divisors
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup
open Resolution
variable {k : Type u} [Field k] {X Y : Variety k}

def Initial {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing S] [IsDomain S]
    (f : R →+* S) (I : Ideal R) : Prop :=
  (∃ c : S, c ≠ 0 ∧ I.map f = Ideal.span {c}) ∧
    ∀ (A : Subring S) [IsLocalRing A] [IsLocalHom A.subtype] [IsIntegrallyClosed A]
      (g : R →+* A), A.subtype.comp g = f →
      (∃ c : A, c ≠ 0 ∧ I.map g = Ideal.span {c}) → Function.Surjective A.subtype

theorem normalSpec (A : CommRingCat.{u}) [IsDomain A] [IsIntegrallyClosed A] :
    IsNormal (Spec A) := by
  have h : IsNormal (Spec A) ↔
      ∃ (I : Type u) (U : I → (Spec A).affineOpens),
        IsOpenCover (fun i ↦ (U i : (Spec A).Opens)) ∧
          ∀ i, IsNormalRing Γ(Spec A, U i) := (isNormal_tfae _).out 1 3
  exact h.mpr ⟨PUnit,fun _ => ⟨⊤,isAffineOpen_top _⟩, IsOpenCover.mk (by simp), fun _ =>
    IsNormalRing.congr (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
      (IsNormalRing.of_isIntegrallyClosed A)⟩

theorem pullSpec (I : X.S.IdealSheafData) (x : X.S) {A : CommRingCat.{u}} [IsDomain A]
    (g : X.S.presheaf.stalk x ⟶ A) (c : A) (hc : c ≠ 0)
    (h : (IdealSheafData.stalk I x).map g.hom = Ideal.span {c}) :
    IsEffectiveCartierDivisor (I.comap (Spec.map g ≫ X.S.fromSpecStalk x)) := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let U : X.S.affineOpens := ⟨V,hV⟩
  let e := X.S.presheaf.germ V x hx
  let b := (Scheme.ΓSpecIso A).inv c
  have he : Spec.map g ≫ X.S.fromSpecStalk x = Spec.map (e ≫ g) ≫ U.2.fromSpec := by
    rw [Spec.map_comp,Category.assoc]
    exact congrArg (Spec.map g ≫ ·) (hV.fromSpecStalk_eq_fromSpecStalk hx).symm
  apply isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro z
  refine ⟨⊤,isAffineOpen_top _,trivial,b,isRegular_iff_mem_nonZeroDivisors.mpr ?_,?_⟩
  · let e' := (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv
    rw [← MulEquivClass.map_nonZeroDivisors e']
    exact ⟨_,mem_nonZeroDivisors_of_ne_zero hc,rfl⟩
  rw [he,Scheme.IdealSheafData.comap_comp]
  have e' := Stacks.IdealSheaf.ideal_comap_of_isAffineHom (I.comap U.2.fromSpec)
    (Spec.map (e ≫ g)) ⟨⊤,isAffineOpen_top _⟩
  rw [IdealSheafData.stalk_eq_map_germ I x U hx] at h
  refine e'.trans ?_
  have H := Stacks.Blowup.ideal_comap_fromSpec_top I U
  change (I.comap U.2.fromSpec).ideal _ = _ at H
  rw [H]
  refine (Stacks.Blowup.map_appTop_map_ΓSpecIso_inv _ _).trans ?_
  rw [CommRingCat.hom_comp,← Ideal.map_map,h,Ideal.map_span,Set.image_singleton]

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

theorem initial (a : Modification Y X) (hy : IsNormal Y.S) (I : X.S.IdealSheafData)
    (ha : Universal I a) (y : Y.S) :
    Initial (a.f.stalkMap y).hom (IdealSheafData.stalk I (a.f y)) := by
  obtain ⟨U,hU,h,c,hc,he⟩ := exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ ha.1 y
  let d := (Y.S.presheaf.germ U y h).hom c
  have hd : d ≠ 0 := by
    have : Nonempty U := ⟨⟨y,h⟩⟩
    intro hz
    have h0 : Y.S.germToFunctionField U c = 0 := by
      rw [← Y.S.algebraMap_germ_eq_germToFunctionField h]
      change algebraMap _ _ d = 0
      rw [hz,map_zero]
    exact isRegular_iff_ne_zero.mp hc (Y.S.germToFunctionField_injective _ (h0.trans (map_zero _).symm))
  have hm : (IdealSheafData.stalk I (a.f y)).map (a.f.stalkMap y).hom = Ideal.span {d} := by
    obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (a.f y))
    erw [IdealSheafData.stalk_eq_map_germ I _ ⟨V,hV⟩ hx,Ideal.map_map,← CommRingCat.hom_comp,
      Chart.comap_germ I a.f ⟨V,hV⟩ y hx ⟨U,hU⟩ h,he,Ideal.map_span,Set.image_singleton]
  refine ⟨⟨d,hd,hm⟩,?_⟩
  rintro A _ _ _ g hg ⟨b,hb,hb'⟩
  let i : CommRingCat.of A ⟶ Y.S.presheaf.stalk y := CommRingCat.ofHom A.subtype
  let q : X.S.presheaf.stalk (a.f y) ⟶ CommRingCat.of A := CommRingCat.ofHom g
  let r := Spec.map q ≫ X.S.fromSpecStalk (a.f y)
  have hr : Spec.map i ≫ r = Y.S.fromSpecStalk y ≫ a.f := by
    rw [show r = _ ≫ _ from rfl,← Spec.map_comp_assoc,show q ≫ i = a.f.stalkMap y from
      CommRingCat.hom_ext hg,Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hη : IsDominant (Y.S.fromSpecStalk y) := by
    apply isDominant_of_genericPoints_subset_range
    rw [genericPoints_eq_singleton,Set.singleton_subset_iff,Scheme.range_fromSpecStalk]
    exact genericPoint_specializes _
  have := (birational a).isDominant
  have hη' : IsDominant r := by
    have : IsDominant (Spec.map i ≫ r) := by rw [hr]; infer_instance
    exact IsDominant.of_comp (Spec.map i) r
  have := normalSpec (CommRingCat.of A)
  obtain ⟨u,hu,_⟩ := ha.2 _ r (((tfae_isDominant_of_isIntegral r).out 1 2).mp hη')
    (pullSpec I _ q b hb hb')
  have := hy.stalk_normal y
  have := normalSpec (Y.S.presheaf.stalk y)
  have hη'' := ((tfae_isDominant_of_isIntegral (Y.S.fromSpecStalk y ≫ a.f)).out 1 2).mp
    (inferInstance : IsDominant (Y.S.fromSpecStalk y ≫ a.f))
  have hu' : IsEffectiveCartierDivisor (I.comap (Y.S.fromSpecStalk y ≫ a.f)) := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact pullSpec I _ _ d hd hm
  apply surjOfLift i u
  apply (ha.2 _ _ hη'' hu').unique
  · rw [Category.assoc,hu,hr]
  · rfl

end BCHM.Comparison.FanBlowup
end
end
