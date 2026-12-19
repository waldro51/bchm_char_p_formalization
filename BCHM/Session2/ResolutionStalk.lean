module

public import BCHM.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Codimension-one points under projective birational morphisms. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y W : Variety k}

theorem pull_comp (a : Modification Y X) (b : Modification W Y)
    (c : Modification W X) (hc : b.f ≫ a.f = c.f) (t : X.F) :
    b.pull (a.pull t) = c.pull t := by
  have h : (CommRingCat.ofHom a.pull.toRingHom ≫ CommRingCat.ofHom b.pull.toRingHom) =
      CommRingCat.ofHom c.pull.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [Spec.map_comp, Category.assoc, ← a.generic, ← Category.assoc, ← b.generic,
      Category.assoc, hc, c.generic]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) t

/-- The pullback on rational functions restricts to the stalk homomorphism. -/
theorem stalk_comm (a : Modification Y X) (y : Y.S)
    (s : X.S.presheaf.stalk (a.f y)) :
    a.pull (algebraMap (X.S.presheaf.stalk (a.f y)) X.S.functionField s) =
      algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (a.f.stalkMap y s) := by
  let φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom a.pull.toRingHom
  have h :
      X.S.presheaf.stalkSpecializes ((genericPoint_spec X.S).specializes (Set.mem_univ (a.f y))) ≫
          φ =
        a.f.stalkMap y ≫
          Y.S.presheaf.stalkSpecializes ((genericPoint_spec Y.S).specializes (Set.mem_univ y)) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (a.f y))).mp
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact a.generic.symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) s

theorem surjective (a : Modification Y X) : Function.Surjective a.f := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism a.f a.projective.1
  have h : a.f (genericPoint Y.S) = genericPoint X.S := by
    let y := IsLocalRing.closedPoint Y.S.functionField
    let z := Spec.map (CommRingCat.ofHom a.pull.toRingHom) y
    have hy : Y.S.fromSpecStalk (genericPoint Y.S) y = genericPoint Y.S :=
      Scheme.fromSpecStalk_closedPoint
    have hz : X.S.fromSpecStalk (genericPoint X.S) z = genericPoint X.S := by
      rw [show z = IsLocalRing.closedPoint X.S.functionField from
        Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _]
      exact Scheme.fromSpecStalk_closedPoint
    exact (congrArg a.f hy).symm.trans ((congrArg (fun f : Spec Y.S.functionField ⟶ X.S =>
      f y) a.generic).trans hz)
  exact fun x => ((genericPoint_spec X.S).specializes (Set.mem_univ x)).mem_closed
    a.f.isClosedMap.isClosed_range ⟨_, h⟩

/-- A local ring in a field, dominating a valuation ring of the same field,
coincides with the valuation ring.  We allow different names for the fields. -/
private theorem bijective_of_domination {R S K L : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S] [IsDomain S]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra S L] [IsFractionRing S L]
    (f : R →+* S) [IsLocalHom f] (e : K ≃+* L)
    (h : ∀ r, e (algebraMap R K r) = algebraMap S L (f r)) :
    Function.Bijective f := by
  refine ⟨fun a b hab => IsFractionRing.injective R K (e.injective ?_), fun x => ?_⟩
  · rw [h, h, hab]
  by_cases hx : x = 0
  · exact ⟨0, (map_zero f).trans hx.symm⟩
  have hx' := (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr hx
  rcases ValuationRing.isInteger_or_isInteger R (e.symm (algebraMap S L x))
    with ⟨a, ha⟩ | ⟨a, ha⟩
  · refine ⟨a, IsFractionRing.injective S L ?_⟩
    rw [← h, ha, e.apply_symm_apply]
  have hax : f a * x = 1 := by
    apply IsFractionRing.injective S L
    rw [map_mul, ← h, ha, map_inv₀, e.apply_symm_apply, inv_mul_cancel₀ hx', map_one]
  obtain ⟨u, rfl⟩ := isUnit_of_map_unit f a (IsUnit.of_mul_eq_one _ hax)
  refine ⟨↑u⁻¹, ?_⟩
  apply (IsUnit.map f u.isUnit).mul_right_inj.mp
  rw [hax, ← map_mul, Units.mul_inv, map_one]

theorem bijective_stalkMap (a : Modification Y X) (hx : IsNormal X.S)
    (y : Y.S) (hp : Order.coheight (a.f y) = 1) :
    Function.Bijective (a.f.stalkMap y).hom := by
  have hr : Ring.KrullDimLE 1 (X.S.presheaf.stalk (a.f y)) :=
    krullDimLE_of_coheight_le hp.le
  have ht := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.S.presheaf.stalk (a.f y))).out 4 2
  have : ValuationRing (X.S.presheaf.stalk (a.f y)) :=
    ht.mp ⟨IsNormal.stalk_normal _, fun I hI hi => IsLocalRing.eq_maximalIdeal
      (Ring.krullDimLE_one_iff_of_isPrime_bot.mp hr I hI hi)⟩
  exact bijective_of_domination (a.f.stalkMap y).hom a.pull (stalk_comm a y)

theorem coheight_one (a : Modification Y X) (hx : IsNormal X.S)
    (y : Y.S) (hp : Order.coheight (a.f y) = 1) : Order.coheight y = 1 := by
  have he := ringKrullDim_eq_of_ringEquiv
    (RingEquiv.ofBijective _ (bijective_stalkMap a hx y hp))
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hp] at he
  exact WithBot.coe_injective he.symm

/-- Orders under the induced identification of the function fields agree at
all points above a given codimension-one point on a normal scheme. -/
theorem ord_pull (a : Modification Y X) (hx : IsNormal X.S)
    (y : Y.S) (hp : Order.coheight (a.f y) = 1) (t : X.F) :
    Y.S.ord (a.pull t) y = X.S.ord t (a.f y) := by
  have hy := coheight_one a hx y hp
  let R := X.S.presheaf.stalk (a.f y)
  let S := Y.S.presheaf.stalk y
  let e := RingEquiv.ofBijective _ (bijective_stalkMap a hx y hp)
  have : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hp.le
  have : Ring.KrullDimLE 1 S := krullDimLE_of_coheight_le hy.le
  have hord (r : R) :
      Ring.ordFrac S (a.pull (algebraMap R X.S.functionField r)) =
        Ring.ordFrac R (algebraMap R X.S.functionField r) := by
    rw [stalk_comm, Ring.ordFrac_eq_ord, Ring.ordFrac_eq_ord]
    exact Stacks.RingTheory.HeightOneOrders.ordMonoidWithZeroHom_ringEquiv e r
  have ht : Ring.ordFrac S (a.pull t) = Ring.ordFrac R t := by
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective R t
    simp only [map_div₀, hord]
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hy, Scheme.ord_eq_ordHom_of_coheight_eq_one hp]
  change Multiplicative.toAdd ((Ring.ordFrac S (a.pull t)).unzeroD 1) = _
  rw [ht]
  rfl

end BCHM.Resolution
end
end
