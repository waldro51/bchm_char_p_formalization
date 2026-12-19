module

public import BCHM.Session1.IntegralChange
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericBaseChange

/-! The degree-p step of normalization over an extension of constants.
The geometric generic point gives a quotient of a vector space of
dimension p. A proper quotient field must have degree one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct Classical
universe u
namespace BCHM.Session1

variable {k L K M : Type u} [Field k] [Field L] [Field K] [Field M]
  {X : Variety k} {Y : Variety L} {Z : Scheme.{u}}

private theorem subsingleton_tensor [Algebra k K] [Algebra k L] [IsPurelyInseparable k L] :
    Subsingleton (PrimeSpectrum (K ⊗[k] L)) := by
  have h (P Q : PrimeSpectrum (K ⊗[k] L)) : P.asIdeal ≤ Q.asIdeal := by
    intro t ht
    obtain ⟨n,hn,x,hx⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct t
    have hx0 : x = 0 := by
      by_contra hne
      have hu := (isUnit_iff_ne_zero.mpr hne).map (algebraMap K (K ⊗[k] L))
      rw [hx] at hu
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (P.asIdeal.pow_mem_of_mem ht n hn) hu)
    apply Q.isPrime.mem_of_pow_mem n
    rw [← hx,hx0,map_zero]
    exact Q.asIdeal.zero_mem
  exact ⟨fun P Q => PrimeSpectrum.ext (le_antisymm (h P Q) (h Q P))⟩

private theorem field_quotient [Algebra k K] [Algebra k L] [IsPurelyInseparable k L]
    {p : ℕ} [CharP k p] (hp : p.Prime) [Module.Finite k L]
    (hd : Module.finrank k L = p) (φ : K ⊗[k] L →+* M)
    (hφ : Function.Surjective φ) :
    Function.Injective φ ∨ Function.Bijective (φ.comp (algebraMap K (K ⊗[k] L))) := by
  letI : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  letI := (φ.comp (algebraMap K (K ⊗[k] L))).toAlgebra
  let f : K ⊗[k] L →ₐ[K] M := { φ with commutes' := fun _ => rfl }
  have hs : Function.Surjective f.toLinearMap := hφ
  have : Module.Finite K M := Module.Finite.of_surjective f.toLinearMap hs
  have h : IsPurelyInseparable K M := by
    apply (isPurelyInseparable_iff_pow_mem K p).mpr
    intro z
    obtain ⟨t,rfl⟩ := hφ z
    obtain ⟨n,x,hx⟩ := IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar p t
    exact ⟨n,x,by change φ (algebraMap K _ x) = _; rw [hx,map_pow]⟩
  have hr : Module.finrank K (K ⊗[k] L) = p := by rw [Module.finrank_baseChange,hd]
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  obtain ⟨n,hn⟩ := IsPurelyInseparable.finrank_eq_pow K M p
  cases n with
  | zero =>
    rw [pow_zero] at hn
    exact Or.inr (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hn)
  | succ n =>
    have hge : p ≤ Module.finrank K M := by
      rw [hn, pow_succ]
      exact Nat.le_mul_of_pos_left p (pow_pos hp.pos n)
    exact Or.inl ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (hr.le.trans hge) hle)).mpr hs)

private theorem surjective_residue_stalk (j : Y.S ⟶ Z)
    (hj : IsIso (j.residueFieldMap (genericPoint Y.S))) :
    Function.Surjective (j.stalkMap (genericPoint Y.S)) := by
  intro t
  obtain ⟨u,hu⟩ := (ConcreteCategory.bijective_of_isIso
    (j.residueFieldMap (genericPoint Y.S))).surjective (Y.S.residue (genericPoint Y.S) t)
  obtain ⟨v,rfl⟩ := Z.residue_surjective _ u
  refine ⟨v, (Y.S.residue (genericPoint Y.S)).hom.injective ?_⟩
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.residue_residueFieldMap j (genericPoint Y.S))) v).symm.trans hu

theorem surjective_lift {R : Type u} [CommRing R] [Subsingleton (PrimeSpectrum R)]
    (φ : CommRingCat.of R ⟶ CommRingCat.of Y.F)
    (g : Spec (.of R) ⟶ Z) (j : Y.S ⟶ Z)
    (hg : Spec.map φ ≫ g = Y.S.fromSpecStalk (genericPoint Y.S) ≫ j)
    (hj : IsIso (j.residueFieldMap (genericPoint Y.S))) :
    Function.Surjective φ.hom := by
  let w : Spec (.of Y.F) := IsLocalRing.closedPoint Y.S.functionField
  have hs : Function.Surjective ((Spec.map φ ≫ g).stalkMap w) := by
    rw [hg, Scheme.Hom.stalkMap_comp]
    have h₁ := isIso_stalkMap_fromSpecStalk_closedPoint Y.S (genericPoint Y.S)
    have h₂ : Function.Surjective (j.stalkMap (Y.S.fromSpecStalk (genericPoint Y.S) w)) := by
      rw [show Y.S.fromSpecStalk (genericPoint Y.S) w = _ from Scheme.fromSpecStalk_closedPoint]
      exact surjective_residue_stalk j hj
    exact (ConcreteCategory.bijective_of_isIso
      ((Y.S.fromSpecStalk (genericPoint Y.S)).stalkMap w)).surjective.comp h₂
  rw [Scheme.Hom.stalkMap_comp] at hs
  have hf : Function.Surjective ((Spec.map φ).stalkMap w) := Function.Surjective.of_comp hs
  let x := Spec.map φ w
  have he : Function.Surjective ((Spec (.of R)).presheaf.germ ⊤ x trivial) := by
    intro t
    obtain ⟨V,hV,s,rfl⟩ := (Spec (.of R)).presheaf.exists_germ_eq t
    have : V = ⊤ := top_unique fun y _ => by
      rwa [Subsingleton.elim (α := PrimeSpectrum R) y x]
    subst V
    exact ⟨s,rfl⟩
  have ht : Function.Surjective (Scheme.stalkClosedPointTo (Spec.map φ)) :=
    (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of Y.F)).hom).surjective.comp hf
  have ht' : Function.Surjective ((Spec (.of R)).presheaf.germ ⊤ x trivial ≫
      Scheme.stalkClosedPointTo (Spec.map φ)) := ht.comp he
  rw [Scheme.germ_stalkClosedPointTo_Spec] at ht'
  exact Function.Surjective.of_comp ht'

theorem finite_generic_iso (hx : IsNormal X.S) (f : Y.S ⟶ X.S) [IsIntegralHom f]
    (i : X.F →+* Y.F) (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hi : Function.Bijective i) : IsIso f := by
  have hη := generic_image (i := i) he
  let g : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom i
  have hg : IsIso g := (ConcreteCategory.isIso_iff_bijective _).mpr hi
  refine isIso_of_isIntegralHom_of_isBirational_of_isNormal f ?_
  rw [isBirational_iff, genericPoints_eq_singleton, genericPoints_eq_singleton,
    Set.bijOn_singleton]
  refine ⟨hη, ?_⟩
  rintro _ (rfl : _ = genericPoint Y.S)
  let j := (X.S.presheaf.stalkCongr (Inseparable.of_eq hη)).hom
  have hj : IsIso j := by unfold j; infer_instance
  have h : f.stalkMap (genericPoint Y.S) = j ≫ g := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (f (genericPoint Y.S))),
      Scheme.SpecMap_stalkMap_fromSpecStalk, he, Spec.map_comp, Category.assoc]
    exact congrArg (Spec.map g ≫ ·) (Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (specializes_of_eq hη.symm)).symm
  rw [h]
  infer_instance

theorem prime_dichotomy {p : ℕ} [CharP k p] (hp : p.Prime) (hx : IsNormal X.S)
    (b : Z ⟶ X.S) (c : Z ⟶ Spec (.of L)) (j : Y.S ⟶ Z) (i₀ : k →+* L)
    (hs : IsPullback b c X.toSpec (Spec.map (CommRingCat.ofHom i₀)))
    (hf : AlgebraicGeometry.IsFinite j) (hj : Function.Surjective j)
    (hb : IsIso (j.residueFieldMap (genericPoint Y.S))) (i : X.F →+* Y.F)
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ j ≫ b =
      Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hd : letI := i₀.toAlgebra; Module.Finite k L ∧ Module.finrank k L = p)
    (hi : ∀ z : L, z^p ∈ Set.range i₀) :
    IsIntegral Z ∨ IsIso (j ≫ b) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI := i₀.toAlgebra
  have : Module.Finite k L := hd.1
  have : IsPurelyInseparable k L := by
    refine (isPurelyInseparable_iff_pow_mem k p).mpr fun z => ⟨1,?_⟩
    rw [pow_one]
    exact hi z
  let u := X.S.fromSpecStalk (genericPoint X.S)
  let v := Y.S.fromSpecStalk (genericPoint Y.S)
  obtain ⟨r,hr⟩ := Spec.map_surjective (u ≫ X.toSpec)
  letI : Algebra k X.F := r.hom.toAlgebra
  let R := X.F ⊗[k] L
  let e : CommRingCat.of X.F ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap X.F R)
  let d : CommRingCat.of L ⟶ CommRingCat.of R :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have h : IsPullback (Spec.map e) (Spec.map d) (u ≫ X.toSpec)
      (Spec.map (CommRingCat.ofHom i₀)) := by
    rw [← hr]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k X.F L)
  obtain ⟨a,ha⟩ : ∃ a : Spec (.of R) ⟶ Z, IsPullback (Spec.map e) a u b :=
    ⟨_,h.of_bot' hs⟩
  let q := Spec.map (CommRingCat.ofHom i)
  have hq : q ≫ u = (v ≫ j) ≫ b := by rw [Category.assoc]; exact he.symm
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (ha.lift q (v ≫ j) hq)
  have hφ₁ : Spec.map φ ≫ a = v ≫ j := by rw [hφ,ha.lift_snd]
  have hφ₂ : φ.hom.comp (algebraMap X.F R) = i := by
    have eq : e ≫ φ = CommRingCat.ofHom i := by
      apply Spec.map_injective
      rw [Spec.map_comp,hφ,ha.lift_fst]
    exact congrArg CommRingCat.Hom.hom eq
  have : Subsingleton (PrimeSpectrum R) := subsingleton_tensor
  have hsur := surjective_lift φ a j hφ₁ hb
  rcases field_quotient (k := k) (L := L) (K := X.F) hp hd.2 φ.hom hsur with hin|hbij
  · left
    have : _root_.IsReduced R := isReduced_of_injective φ.hom hin
    have : Flat b := MorphismProperty.of_isPullback hs.flip
      (inferInstance : Flat (Spec.map (CommRingCat.ofHom i₀)))
    have : IsDominant u := by
      refine ⟨fun x => ?_⟩
      refine (genericPoint_specializes x).mem_closed isClosed_closure (subset_closure ?_)
      exact ⟨IsLocalRing.closedPoint X.S.functionField,Scheme.fromSpecStalk_closedPoint⟩
    have : QuasiCompact u := quasiCompact_of_compactSpace _
    have : IsSchemeTheoreticallyDominant u := IsSchemeTheoreticallyDominant.of_isDominant u
    have : IsSchemeTheoreticallyDominant a := IsSchemeTheoreticallyDominant.of_isPullback ha
    have : QuasiCompact a := MorphismProperty.of_isPullback ha (inferInstance : QuasiCompact u)
    have : IsReduced Z := IsSchemeTheoreticallyDominant.isReduced a
    have hir := (IrreducibleSpace.isIrreducible_univ Y.S).image j j.continuous.continuousOn
    rw [Set.image_univ,hj.range_eq] at hir
    have : IrreducibleSpace Z := (irreducibleSpace_def _).mpr hir
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · right
    have : IsIntegralHom (j ≫ b) := integral_constant_change b c j i₀
      (inferInstance : Algebra.IsAlgebraic k L) hs hf
    exact finite_generic_iso hx _ i he (hφ₂ ▸ hbij)

end BCHM.Session1
end

