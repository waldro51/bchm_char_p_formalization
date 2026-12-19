module

public import BCHM.Session4.NormalCoefficients
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.StructureSheaf
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.NormalCoefficients
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

set_option backward.isDefEq.respectTransparency false in
theorem integralApp [IsProper f] (V : Y.Opens) (hv : IsAffineOpen V) :
    (f.app V).hom.IsIntegral := by
  exact Stacks.AlgebraicGeometry.isIntegral_app_of_universallyClosed f hv

set_option backward.isDefEq.respectTransparency false in
theorem integralGerm [IsProper f] (V : Y.Opens) (s : Γ(X,f ⁻¹ᵁ V)) (x : X)
    (hx : f x ∈ V) : (f.stalkMap x).hom.IsIntegralElem (X.presheaf.germ _ x hx s) := by
  obtain ⟨W,hw,hy,hle⟩ := exists_isAffineOpen_mem_and_subset hx
  let i := (f.app W).hom
  let j := (f.stalkMap x).hom
  let g := (Y.presheaf.germ W (f x) hy).hom
  let k := (X.presheaf.germ (f ⁻¹ᵁ W) x hy).hom
  have he : j.comp g = k.comp i := by
    ext a
    exact f.germ_stalkMap_apply W x hy a
  have h := integralApp f W hw
    (X.presheaf.map (homOfLE (f.preimage_mono hle)).op s)
  letI := i.toAlgebra
  letI := j.toAlgebra
  have h' := _root_.IsIntegral.map_of_comp_eq g k he h
  change _root_.IsIntegral (Y.presheaf.stalk (f x)) (X.presheaf.germ _ x hy
    (X.presheaf.map (homOfLE (f.preimage_mono hle)).op s)) at h'
  rwa [X.presheaf.germ_res_apply] at h'

theorem fieldMap [IsIntegral X] [IsIntegral Y] (hs : Function.Surjective f) :
    ∃ i : Y.functionField →+* X.functionField, ∀ (x : X) (a : Y.presheaf.stalk (f x)),
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) =
      i (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) := by
  have hg : f (genericPoint X) = genericPoint Y := by
    obtain ⟨x,hx⟩ := hs (genericPoint Y)
    have he : f (genericPoint X) ⤳ genericPoint Y := by
      rw [← hx]
      exact (genericPoint_specializes x).map f.continuous
    exact (he.antisymm (genericPoint_specializes _)).eq
  obtain ⟨i,hi⟩ : ∃ φ : Y.presheaf.stalk (genericPoint Y) ⟶ X.presheaf.stalk (genericPoint X),
      X.fromSpecStalk (genericPoint X) ≫ f = Spec.map φ ≫ Y.fromSpecStalk (genericPoint Y) := by
    generalize h : genericPoint Y = y
    rw [← hg] at h
    subst y
    exact ⟨f.stalkMap _,(Scheme.SpecMap_stalkMap_fromSpecStalk f).symm⟩
  refine ⟨i.hom,fun x a => ?_⟩
  have hx : genericPoint X ⤳ x := genericPoint_specializes _
  have hy : genericPoint Y ⤳ f x := genericPoint_specializes _
  have e : f.stalkMap x ≫ X.presheaf.stalkSpecializes hx =
      Y.presheaf.stalkSpecializes hy ≫ i := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk (f x))]
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hi]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) a

end BCHM.BPF.NormalCoefficients
end
