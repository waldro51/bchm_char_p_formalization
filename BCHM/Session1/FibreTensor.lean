module
public import BCHM.GenericFibreSteps
import BCHM.Session1.PrimeExtension
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The generic tensor product of an integral extension of constants.
The fibre over the generic point has just one point by incomparability.
Its stalk is a stalk of the integral base change. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Transport
open BCHM.Generic

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}

lemma injective_singleton {R : Type u} [CommRing R] [_root_.IsReduced R]
    [Subsingleton (PrimeSpectrum R)] (f : R →+* k) : Function.Injective f := by
  intro x y h
  have he : x-y ∈ Ideal.radical (⊥ : Ideal R) := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    rintro J ⟨_,hj⟩
    have hu : J = RingHom.ker f :=
      congrArg PrimeSpectrum.asIdeal (Subsingleton.elim ⟨J,hj⟩ ⟨RingHom.ker f,RingHom.ker_isPrime f⟩)
    rw [hu,RingHom.mem_ker,map_sub,h,sub_self]
  obtain ⟨n,hn⟩ := he
  exact sub_eq_zero.mp (IsNilpotent.eq_zero (show IsNilpotent (x-y) from ⟨n,hn⟩))

lemma generic_tensor_ring {R : Type u} [CommRing R]
    (a : ConstantChange X Y) (hi : IsIntegral a.Z)
    (e : CommRingCat.of X.F ⟶ CommRingCat.of R)
    (g : Spec (.of R) ⟶ a.Z)
    (hs : IsPullback (Spec.map e) g (X.S.fromSpecStalk (genericPoint X.S)) a.b) :
    Subsingleton (PrimeSpectrum R) ∧ _root_.IsReduced R := by
  have : Flat g := MorphismProperty.of_isPullback hs (flat_fromSpecStalk _ _)
  have : IsPreimmersion g := MorphismProperty.of_isPullback hs inferInstance
  have hb : IsIntegralHom a.b := by
    apply MorphismProperty.of_isPullback a.square.flip
    letI := a.i₀.toAlgebra
    have : Algebra.IsAlgebraic k L := a.algebraic
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral k L)
  have hg (x : Spec (.of R)) : a.b (g x) = genericPoint X.S := by
    rw [← Scheme.Hom.comp_apply,← hs.w,Scheme.Hom.comp_apply]
    rw [show Spec.map e x = IsLocalRing.closedPoint X.S.functionField from
      Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _,Scheme.fromSpecStalk_closedPoint]
  have hz (x : Spec (.of R)) : genericPoint a.Z = g x := by
    have h := genericPoint_specializes (g x)
    apply eq_of_specializes_of_base_eq_of_isIntegralHom a.b h
    refine ((h.map a.b.continuous).antisymm ?_).eq
    change a.b (g x) ⤳ _
    rw [hg]
    exact genericPoint_specializes _
  refine ⟨⟨fun x y => g.isEmbedding.injective ((hz x).symm.trans (hz y))⟩,?_⟩
  apply (affine_isReduced_iff (.of R)).mp
  have hred (x : Spec (.of R)) : _root_.IsReduced ((Spec (.of R)).presheaf.stalk x) := by
    have : IsIso (g.stalkMap x) := isIso_stalkMap_of_flat_isPreimmersion g x
    exact isReduced_of_injective (inv (g.stalkMap x)).hom
      (ConcreteCategory.bijective_of_isIso (inv (g.stalkMap x))).injective
  exact isReduced_of_isReduced_stalk _


theorem generic_tensor (a : ConstantChange X Y) (hi : IsIntegral a.Z) :
    ∃ r : k →+* X.F, Spec.map (CommRingCat.ofHom r) =
      X.S.fromSpecStalk (genericPoint X.S) ≫ X.toSpec ∧
    (letI := a.i₀.toAlgebra
     letI := r.toAlgebra
     letI := a.i.toAlgebra
     Nonempty ((X.F ⊗[k] L) ≃ₐ[X.F] Y.F)) := by
  letI := a.i₀.toAlgebra
  let u := X.S.fromSpecStalk (genericPoint X.S)
  let v := Y.S.fromSpecStalk (genericPoint Y.S)
  obtain ⟨r,hr⟩ := Spec.map_surjective (u ≫ X.toSpec)
  letI : Algebra k X.F := r.hom.toAlgebra
  let R := X.F ⊗[k] L
  let e : CommRingCat.of X.F ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap X.F R)
  let d : CommRingCat.of L ⟶ CommRingCat.of R :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have h : IsPullback (Spec.map e) (Spec.map d) (u ≫ X.toSpec)
      (Spec.map (CommRingCat.ofHom a.i₀)) := by
    rw [← hr]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k X.F L)
  obtain ⟨g,hg⟩ : ∃ g : Spec (.of R) ⟶ a.Z, IsPullback (Spec.map e) g u a.b :=
    ⟨_,h.of_bot' a.square⟩
  let q := Spec.map (CommRingCat.ofHom a.i)
  have hq : q ≫ u = (v ≫ a.j) ≫ a.b := by rw [Category.assoc,a.proj]; exact a.generic.symm
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (hg.lift q (v ≫ a.j) hq)
  have hφ₁ : Spec.map φ ≫ g = v ≫ a.j := by rw [hφ,hg.lift_snd]
  have hφ₂ : φ.hom.comp (algebraMap X.F R) = a.i := by
    have eq : e ≫ φ = CommRingCat.ofHom a.i := by
      apply Spec.map_injective
      rw [Spec.map_comp,hφ,hg.lift_fst]
    exact congrArg CommRingCat.Hom.hom eq
  obtain ⟨hs,hrd⟩ := generic_tensor_ring a hi e g hg
  have hsur := surjective_lift φ g a.j hφ₁ a.bir
  have hin := injective_singleton (R := R) (k := Y.F) φ.hom
  letI := a.i.toAlgebra
  let m : R →ₐ[X.F] Y.F := { φ.hom with
    commutes' := fun t => DFunLike.congr_fun hφ₂ t }
  exact ⟨r.hom,hr,⟨AlgEquiv.ofBijective m ⟨hin,hsur⟩⟩⟩

theorem base_at_points (r : k →+* X.F) (hr : Spec.map (CommRingCat.ofHom r) =
    X.S.fromSpecStalk (genericPoint X.S) ≫ X.toSpec) (x : X.S) :
    ∃ b : k →+* X.S.presheaf.stalk x,
      (algebraMap (X.S.presheaf.stalk x) X.S.functionField).comp b = r := by
  obtain ⟨b,hb⟩ := Spec.map_surjective (X.S.fromSpecStalk x ≫ X.toSpec)
  let s := X.S.presheaf.stalkSpecializes (genericPoint_specializes x)
  have he : b ≫ s = CommRingCat.ofHom r := by
    apply Spec.map_injective
    rw [Spec.map_comp,hb,hr]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc _ _
  exact ⟨b.hom,congrArg CommRingCat.Hom.hom he⟩

end BCHM.Session1.Transport
end
