module

public import BCHM.Session5.MovField
public import BCHM.Session5.MovRows
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Jacobson.Ring

/-! The two evaluations of a projective chart used in linear projection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Projection
open NV
variable {k : Type u} [Field k] {X Y W : Variety k} {U : X.S.Opens}
attribute [local instance] Variety.scalars

theorem rationalValue [IsAlgClosed k] (hU : IsAffineOpen U) {x : X.S}
    (hx : x ∈ U) (hc : IsClosed ({x} : Set X.S)) :
    letI := (Row.scalar X U).toAlgebra
    ∃ φ : Γ(X.S,U) →ₐ[k] k, ∀ t, φ t ≠ 0 ↔ x ∈ X.S.basicOpen t := by
  letI := (Row.scalar X U).toAlgebra
  have : Algebra.FiniteType k Γ(X.S,U) := Row.scalarFinite X hU
  let I := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : I.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨x,hx⟩ hc
  let : Field (Γ(X.S,U) ⧸ I) := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (Γ(X.S,U) ⧸ I)
  let ψ : (Γ(X.S,U) ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ k I),fun t => ?_⟩
  have h : ψ ((Ideal.Quotient.mkₐ k I) t) ≠ 0 ↔ t ∉ I := by
    have hi : Function.Injective ψ := ψ.injective
    rw [← map_zero ψ,hi.ne_iff]
    exact not_congr Ideal.Quotient.eq_zero_iff_mem
  exact h.trans (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨x,hx⟩ t).symm

def intoField (X : Variety k) (U : X.S.Opens) [Nonempty U] :
    letI := (Row.scalar X U).toAlgebra
    Γ(X.S,U) →ₐ[k] X.F := by
  letI := (Row.scalar X U).toAlgebra
  refine { (X.S.germToFunctionField U).hom with commutes' := fun c => ?_ }
  have h : X.toSpec.appLE ⊤ U (by simp) ≫ X.S.germToFunctionField U =
      X.toSpec.appTop ≫ X.S.germToFunctionField ⊤ := by
    unfold Scheme.Hom.appLE Scheme.germToFunctionField
    rw [Category.assoc,X.S.presheaf.germ_res]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) ((Scheme.ΓSpecIso (.of k)).inv c)

def onModel {f : W.S ⟶ X.S} (hk : f ≫ X.toSpec = W.toSpec)
    (U : X.S.Opens) [Nonempty (f ⁻¹ᵁ U)] :
    letI := (Row.scalar X U).toAlgebra
    Γ(X.S,U) →ₐ[k] W.F := by
  letI := (Row.scalar X U).toAlgebra
  letI := (Row.scalar W (f ⁻¹ᵁ U)).toAlgebra
  refine (intoField W (f ⁻¹ᵁ U)).comp
    { (f.app U).hom with commutes' := fun c => ?_ }
  have h : X.toSpec.appLE ⊤ U (by simp) ≫ f.app U = W.toSpec.appLE ⊤ (f ⁻¹ᵁ U) (by simp) := by
    rw [f.app_eq_appLE,← hk]
    exact Scheme.Hom.appLE_comp_appLE f X.toSpec ⊤ U (f ⁻¹ᵁ U) (by simp) le_rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) ((Scheme.ΓSpecIso (.of k)).inv c)

theorem onModel_restrict {f : W.S ⟶ X.S} (hk : f ≫ X.toSpec = W.toSpec)
    [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (hy : f (genericPoint W.S) ∈ U) (t : Γ(X.S,U)) :
    RestrictsFunction f (intoField X U t) (onModel hk U t) := by
  refine ⟨X.S.presheaf.germ U _ hy t,X.S.algebraMap_germ_eq_germToFunctionField hy t,?_⟩
  exact f.germ_stalkMap_apply U _ hy t

theorem onModel_nonzero {f : W.S ⟶ X.S} (hk : f ≫ X.toSpec = W.toSpec)
    [Nonempty (f ⁻¹ᵁ U)] (hy : f (genericPoint W.S) ∈ U) (t : Γ(X.S,U)) :
    onModel hk U t ≠ 0 ↔ f (genericPoint W.S) ∈ X.S.basicOpen t := by
  rw [X.S.mem_basicOpen t _ hy]
  let η := genericPoint W.S
  change W.S.presheaf.germ (f ⁻¹ᵁ U) η hy (f.app U t) ≠ 0 ↔ _
  rw [← f.germ_stalkMap_apply U η hy,← isUnit_iff_ne_zero]
  exact isUnit_map_iff (f.stalkMap η).hom _

theorem fractions {i : Y.S ⟶ X.S} [IsClosedImmersion i] (hk : i ≫ X.toSpec = Y.toSpec)
    (a : Modification W Y) (hU : IsAffineOpen U) [Nonempty ((a.f ≫ i) ⁻¹ᵁ U)] (z : W.F) :
    let ρ := onModel (show (a.f ≫ i) ≫ X.toSpec = W.toSpec by
      rw [Category.assoc,hk,a.projective.2]) U
    ∃ b c, ρ b / ρ c = z := by
  obtain ⟨w,hw⟩ := Classical.arbitrary ((a.f ≫ i) ⁻¹ᵁ U)
  have : Nonempty (a.f ⁻¹ᵁ (i ⁻¹ᵁ U)) := ⟨⟨w,hw⟩⟩
  have : Nonempty (i ⁻¹ᵁ U) := ⟨⟨a.f w,hw⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Y.S _ (hU.preimage i)
  obtain ⟨z,rfl⟩ := a.pull.surjective z
  obtain ⟨b,c,_,rfl⟩ := IsFractionRing.div_surjective Γ(Y.S,i ⁻¹ᵁ U) z
  obtain ⟨b,rfl⟩ := i.app_surjective U hU b
  obtain ⟨c,rfl⟩ := i.app_surjective U hU c
  refine ⟨b,c,?_⟩
  have h (r : Γ(X.S,U)) : a.pull (Y.S.germToFunctionField (i ⁻¹ᵁ U) (i.app U r)) =
      W.S.germToFunctionField ((a.f ≫ i) ⁻¹ᵁ U) ((a.f ≫ i).app U r) :=
    fieldRestriction (f := a.f) (e := a.pull.toRingHom) a.generic (i.app U r)
  rw [map_div₀]
  exact congrArg₂ (· / ·) (h b).symm (h c).symm

end BCHM.NR.Projection
end
