module

public import BCHM.Session4.NormalStalk
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.NormalCoefficients
variable {X Z : Scheme.{u}} [IsIntegral Z]
    (f : X ⟶ Z) [IsProper f] [IsIntegral X]

/-- The same polynomial on the function field is computed over every
local ring on the base. No finite flatness of the proper cover is needed. -/
theorem weightGerm (hz : IsNormal Z)
    (i : Z.functionField →+* X.functionField)
    (hi : ∀ (x : X) (a : Z.presheaf.stalk (f x)),
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) =
        i (algebraMap (Z.presheaf.stalk (f x)) Z.functionField a))
    (V : Z.Opens) [Nonempty (f ⁻¹ᵁ V)]
    (s : Γ(X,f ⁻¹ᵁ V)) (x : X) (hx : f x ∈ V) (d : ℕ) :
    letI := i.toAlgebra
    letI := (f.stalkMap x).hom.toAlgebra
    weight d (minpoly Z.functionField (X.germToFunctionField (f ⁻¹ᵁ V) s)) =
      algebraMap (Z.presheaf.stalk (f x)) Z.functionField
        (weight d (minpoly (Z.presheaf.stalk (f x)) (X.presheaf.germ _ x hx s))) := by
  letI := i.toAlgebra
  letI := (f.stalkMap x).hom.toAlgebra
  let R := Z.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  letI : Algebra R X.functionField := (i.comp (algebraMap R Z.functionField)).toAlgebra
  haveI : IsScalarTower R Z.functionField X.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R S X.functionField :=
    IsScalarTower.of_algebraMap_eq fun a => (hi x a).symm
  haveI : IsIntegrallyClosed R := hz.stalk_normal _
  have hi' : _root_.IsIntegral R (X.presheaf.germ _ x hx s) := integralGerm f V s x hx
  rw [← X.algebraMap_germ_eq_germToFunctionField (U := f ⁻¹ᵁ V) hx]
  exact fractionWeight hi' d

set_option backward.isDefEq.respectTransparency false in
/-- Descend a coefficient, expressed in the local rings at all points of the
proper cover. Normality enters in identifying these coefficients over the
common function field. -/
theorem descendCoefficient (hs : Function.Surjective f) (hz : IsNormal Z)
    (V : Z.Opens) (s : Γ(X,f ⁻¹ᵁ V)) (d : ℕ) :
    ∃ t : Γ(Z,V), ∀ x : X, ∀ hx : f x ∈ V,
      letI := (f.stalkMap x).hom.toAlgebra
      Z.presheaf.germ _ (f x) hx t =
        weight d (minpoly (Z.presheaf.stalk (f x)) (X.presheaf.germ _ x hx s)) := by
  by_cases h : Nonempty V
  swap
  · exact ⟨0,fun x hx => (h ⟨⟨f x,hx⟩⟩).elim⟩
  have : Nonempty (f ⁻¹ᵁ V) := by
    obtain ⟨⟨y,hy⟩⟩ := h
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨⟨x,hy⟩⟩
  obtain ⟨i,hi⟩ := fieldMap f hs
  letI := i.toAlgebra
  let a := weight d (minpoly Z.functionField (X.germToFunctionField (f ⁻¹ᵁ V) s))
  have ha : ∀ y : Z, y ∈ V → ∃ r : Z.presheaf.stalk y, algebraMap _ Z.functionField r = a := by
    intro y hy
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨_,(weightGerm f hz i hi V s x hy d).symm⟩
  obtain ⟨t,ht⟩ := exists_germToFunctionField_eq_of_forall_mem_range Z V a
    (fun y => ha y y.property)
  refine ⟨t,fun x hx => ?_⟩
  apply IsFractionRing.injective _ Z.functionField
  rw [Z.algebraMap_germ_eq_germToFunctionField hx,ht]
  exact weightGerm f hz i hi V s x hx d

end BCHM.BPF.NormalCoefficients
end
