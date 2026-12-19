module

public import BCHM.Session2.ResolutionBlowup
public import BCHM.Session2.ResolutionTransport
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.StandardChart
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalChart
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

/-! Identify each standard affine blowup chart by generation of the
inverse-image ideal in the local ring. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Resolution.Chart

/-- A homomorphism to a domain extends to the blowup chart at t if the
image of t is nonzero and generates the image ideal. -/
theorem lift {R S : Type u} [CommRing R] [CommRing S] [IsDomain S]
    (I : Ideal R) (t : R) (φ : R →+* S) (ht : φ t ≠ 0)
    (h : I.map φ = Ideal.span {φ t}) :
    ∃ g : affineBlowupAlgebra I t (Localization.Away t) →+* S,
      g.comp (algebraMap R _) = φ := by
  let a := algebraMap S (FractionRing S)
  have hi := IsFractionRing.injective S (FractionRing S)
  have hunit : IsUnit ((a.comp φ) t) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff a hi).mpr ht)
  let q : Localization.Away t →+* FractionRing S := IsLocalization.Away.lift t hunit
  have hq (r : R) : q (algebraMap R (Localization.Away t) r) = a (φ r) :=
    IsLocalization.Away.lift_eq t hunit r
  let A := affineBlowupAlgebra I t (Localization.Away t)
  have hr (x : Localization.Away t) (hx : x ∈ A) : q x ∈ a.range := by
    unfold A affineBlowupAlgebra at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
        (show φ z ∈ Ideal.span {φ t} by rw [← h]; exact Ideal.mem_map_of_mem φ hz)
      refine ⟨b, hunit.mul_right_cancel ?_⟩
      change a b * a (φ t) = _ * a (φ t)
      rw [← map_mul, mul_comm b, ← hb, ← hq, ← hq, ← map_mul]
      exact congrArg q (IsLocalization.mk'_spec _ z ⟨t, Submonoid.mem_powers t⟩).symm
    | algebraMap r => exact ⟨φ r, (hq r).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e : S ≃+* a.range := RingEquiv.ofBijective a.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), fun x =>
      Exists.elim x.property (fun y hy => ⟨y, Subtype.ext hy⟩)⟩
  let g : A →+* a.range := (q.comp A.val.toRingHom).codRestrict a.range fun x => hr x x.property
  refine ⟨e.symm.toRingHom.comp g, ?_⟩
  ext r
  change e.symm (g (algebraMap R A r)) = φ r
  apply e.symm_apply_eq.mpr
  exact Subtype.ext (hq r)

variable {X Y : Scheme.{u}}

def atPoint (f : Y ⟶ X) (U : X.affineOpens) (y : Y) (hy : f y ∈ U.val) :
    Γ(X, U.val) ⟶ Y.presheaf.stalk y :=
  X.presheaf.germ U.val (f y) hy ≫ f.stalkMap y

theorem over_stalk (f : Y ⟶ X) (U : X.affineOpens) (y : Y) (hy : f y ∈ U.val) :
    Spec.map (atPoint f U y hy) ≫ U.property.fromSpec = Y.fromSpecStalk y ≫ f := by
  rw [atPoint, Spec.map_comp, Category.assoc]
  change Spec.map (f.stalkMap y) ≫ U.property.fromSpecStalk hy = _
  rw [U.property.fromSpecStalk_eq_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem comap_germ (I : X.IdealSheafData) (f : Y ⟶ X) (U : X.affineOpens)
    (y : Y) (hy : f y ∈ U.val) (V : Y.affineOpens) (hv : y ∈ V.val) :
    (I.ideal U).map (atPoint f U y hy).hom =
      ((I.comap f).ideal V).map (Y.presheaf.germ V.val y hv).hom := by
  obtain ⟨W, hW, hw, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ f ⁻¹ᵁ U.val from hy)
  have h : W ≤ f ⁻¹ᵁ U.val := hsub
  rw [ideal_germ (I.comap f) y V ⟨W, hW⟩ hv hw,
    Stacks.IdealSheaf.ideal_comap_appLE I f U ⟨W, hW⟩ h, Ideal.map_map, ← CommRingCat.hom_comp]
  have he : f.appLE U.val W h ≫ Y.presheaf.germ W y hw = atPoint f U y hy := by
    rw [atPoint, f.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res]
  exact congrArg (fun g => (I.ideal U).map (CommRingCat.Hom.hom g)) he.symm

theorem comap_local (I : X.IdealSheafData) (f : Y ⟶ X) (U : X.affineOpens)
    (y : Y) (hy : f y ∈ U.val) (t : Γ(X,U.val))
    (h : (I.ideal U).map (atPoint f U y hy).hom = Ideal.span {atPoint f U y hy t})
    (ht : atPoint f U y hy t ≠ 0) [IsDomain (Y.presheaf.stalk y)] :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap (Y.fromSpecStalk y ≫ f)) := by
  let R := Y.presheaf.stalk y
  let b := (Scheme.ΓSpecIso R).inv (atPoint f U y hy t)
  have hi : (I.comap (Y.fromSpecStalk y ≫ f)).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {b} := by
    rw [← over_stalk f U y hy, Scheme.IdealSheafData.comap_comp]
    have e := Stacks.IdealSheaf.ideal_comap_of_isAffineHom (I.comap U.property.fromSpec)
      (Spec.map (atPoint f U y hy)) ⟨⊤, isAffineOpen_top _⟩
    erw [e, Stacks.Blowup.ideal_comap_fromSpec_top I U, Stacks.Blowup.map_appTop_map_ΓSpecIso_inv,
      h, Ideal.map_span, Set.image_singleton]
  apply Stacks.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro z
  have hreg : b ∈ nonZeroDivisors Γ(Spec R, ⊤) := by
    let e := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
    rw [← MulEquivClass.map_nonZeroDivisors e]
    exact ⟨_, mem_nonZeroDivisors_of_ne_zero ht, rfl⟩
  exact ⟨⊤, isAffineOpen_top _, trivial, b, isRegular_iff_mem_nonZeroDivisors.mpr hreg, hi⟩

/-- The structure map of the standard chart is induced by the algebra
map into the affine blowup algebra. Thus at y the standard chart test
reduces to extension of a map of rings. -/
theorem opens (I : X.IdealSheafData) (f : Y ⟶ X) [AlgebraicGeometry.IsIntegral Y]
    (e : Y ≅ blowUp I) (he : e.hom ≫ blowUpToBase I = f)
    (U : X.affineOpens) (x : Y) (hx : f x ∈ U.val) :
    ∃ (t : I.ideal U) (A : Y.Opens), t.val ≠ 0 ∧ x ∈ A ∧ IsAffineOpen A ∧
      A ≤ f ⁻¹ᵁ U.val ∧ ∀ (y : Y) (hy : f y ∈ U.val),
        atPoint f U y hy t.val ≠ 0 → (y ∈ A ↔
          (I.ideal U).map (atPoint f U y hy).hom = Ideal.span {atPoint f U y hy t.val}) := by
  obtain ⟨t, z, hz⟩ := exists_mem_range_blowUpAffineChart_of_mem I U (e.hom x)
    (show (e.hom ≫ blowUpToBase I) x ∈ U.val by rwa [he])
  let B := CommRingCat.of (blowUpAffineChartRing I U t)
  let q : Γ(X,U.val) ⟶ B := CommRingCat.ofHom (algebraMap Γ(X,U.val) (blowUpAffineChartRing I U t))
  let j : Spec B ⟶ Y := blowUpAffineChart I U t ≫ e.inv
  have : IsOpenImmersion j :=
    inferInstanceAs (IsOpenImmersion (blowUpAffineChart I U t ≫ e.inv))
  have hj : j ≫ f = Spec.map q ≫ U.property.fromSpec := by
    rw [show j = _ ≫ e.inv from rfl, ← he, Category.assoc, e.inv_hom_id_assoc]
    exact blowUpAffineChart_comp_blowUpToBase I U t
  have ht : t.val ≠ 0 := fun h => (isEmpty_spec_blowUpAffineChartRing_of_eq_zero I U t h).false z
  refine ⟨t, j.opensRange, ht, ⟨z, ?_⟩, isAffineOpen_opensRange j, ?_, ?_⟩
  · change e.inv (blowUpAffineChart I U t z) = x
    rw [hz]
    exact congrArg (fun g : Y ⟶ Y => g x) e.hom_inv_id
  · rintro _ ⟨w, rfl⟩
    change (j ≫ f) w ∈ U.val
    rw [hj]
    exact U.property.opensRange_fromSpec.le ⟨_, rfl⟩
  intro y hy hn
  let R := Y.presheaf.stalk y
  let φ := atPoint f U y hy
  have hbase (g : B ⟶ R) : q ≫ g = φ ↔
      (Spec.map g ≫ j) ≫ f = Y.fromSpecStalk y ≫ f := by
    let hU : IsAffineOpen U.val := U.property
    have : Mono U.property.fromSpec := inferInstanceAs (Mono hU.fromSpec)
    rw [Category.assoc, hj, ← Spec.map_comp_assoc, ← over_stalk f U y hy, cancel_mono]
    exact ⟨fun h => congrArg Spec.map h, fun h => Spec.map_injective h⟩
  constructor
  · intro h
    have hr : Set.range (Y.fromSpecStalk y) ⊆ Set.range j := by
      have he := Scheme.preimage_eq_top_of_closedPoint_mem (Y.fromSpecStalk y)
        (U := j.opensRange) (by rw [Scheme.fromSpecStalk_closedPoint]; exact h)
      rintro _ ⟨w, rfl⟩
      exact he.ge (show w ∈ (⊤ : (Spec R).Opens) from trivial)
    obtain ⟨g, hg⟩ := Scheme.Spec.map_surjective (IsOpenImmersion.lift j (Y.fromSpecStalk y) hr)
    have hφ := (hbase g.unop).mpr (by
      change (Scheme.Spec.map g ≫ j) ≫ f = _
      rw [hg]
      exact congrArg (· ≫ f) (IsOpenImmersion.lift_fac j (Y.fromSpecStalk y) hr))
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun b hb => ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ t.property))
    change φ.hom b ∈ Ideal.span {φ.hom t.val}
    rw [← hφ]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨g.unop (affineBlowupFraction _ _ _ hb), ?_⟩
    change g.unop (q b) = g.unop (q t.val) * g.unop _
    rw [← map_mul]
    exact congrArg g.unop (algebraMap_mul_affineBlowupFraction _ _ _ hb).symm
  · intro h
    obtain ⟨g,hg⟩ := lift (I.ideal U) t.val φ.hom hn h
    have hgf := (hbase (CommRingCat.ofHom g)).mp (CommRingCat.hom_ext hg)
    have hc := comap_local I f U y hy t.val h hn
    have hq (p : Spec R ⟶ Y) (hp : p ≫ f = Y.fromSpecStalk y ≫ f) :
        p ≫ e.hom = blowUpLift I (Y.fromSpecStalk y ≫ f) hc :=
      blowUpLift_unique _ _ hc _ (by rw [Category.assoc, he, hp])
    have eq := (cancel_mono e.hom).mp ((hq _ hgf).trans (hq _ rfl).symm)
    refine ⟨Spec.map (CommRingCat.ofHom g) (IsLocalRing.closedPoint R), ?_⟩
    exact (congrArg (fun p : Spec R ⟶ Y => p (IsLocalRing.closedPoint R)) eq).trans
      Scheme.fromSpecStalk_closedPoint

end BCHM.Resolution.Chart
end
end
