module

public import BCHM.Session1.Restriction
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalCurveDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! The product formula on the parameter curve, in the unweighted coefficient
convention over an algebraically closed ground field. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X : Variety k}

theorem curve_prime_closed (C : Curve X) (P : Prime C.T) : IsClosed ({P.val} : Set C.T.S) := by
  have hd : Order.KrullDimLE 1 C.T.S := by
    rw [Order.krullDimLE_iff, ← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := C.T.S)), Nat.cast_one]
    exact C.dim.le
  have hm := Order.isMin_of_le_coheight_of_krullDimLE (n := 1) (x := P.val)
    (by rw [Nat.cast_one, P.property])
  apply isClosed_of_closure_subset
  intro y hy
  have he : P.val ⤳ y := specializes_iff_mem_closure.mpr hy
  exact (Specializes.antisymm (show y ⤳ P.val from hm he) he).eq

/-- The residue field of a closed point is finite over the field of definition.
Use the finite type composite with the residue field immersion. -/
theorem residueFinite (X : Variety k) [LocallyOfFiniteType X.toSpec] (x : X.S)
    (hx : IsClosed ({x} : Set X.S)) :
    let := Algebra.compHom (X.S.residueField x)
      ((X.S.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom)
    Module.Finite k (X.S.residueField x) := by
  let := Algebra.compHom (X.S.residueField x)
    ((X.S.Γevaluation x).hom.comp ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop).hom)
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have hf : LocallyOfFiniteType (X.S.fromSpecResidueField x ≫ X.toSpec) := inferInstance
  rw [← X.toSpec.SpecMap_residueFieldMap_fromSpecResidueField x] at hf
  simp only [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, Spec.map_comp] at hf
  simp only [← Spec.map_comp] at hf
  change LocallyOfFiniteType (Spec.map _) at hf
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hf
  have : Algebra.FiniteType k (X.S.residueField x) := by
    change RingHom.FiniteType
      ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom
    convert hf using 1
    rw [← Scheme.Γevaluation_naturality]
    simp only [Scheme.Γevaluation, Scheme.evaluation, Category.assoc]
  exact finite_of_finite_type_of_isJacobsonRing _ _

theorem curve_residue_one [IsAlgClosed k] (C : Curve X) (P : Prime C.T) :
    C.T.toSpec.residueDegree P.val = 1 := by
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  let := Algebra.compHom (C.T.S.residueField P.val)
    ((C.T.S.Γevaluation P.val).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ C.T.toSpec.appTop).hom)
  have := residueFinite C.T P.val (curve_prime_closed C P)
  rw [Scheme.Hom.residueDegree_eq_finrank]
  exact Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

def total (X : Variety k) : Divisor X →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun _ => LinearMap.id

theorem total_eq (D : Divisor X) : total X D = D.sum (fun _ x => x) := rfl

theorem degree_principal [IsAlgClosed k] (C : Curve X) {G : Divisor C.T} {f : C.T.F}
    (h : Principal G f) : total C.T G = 0 := by
  let : C.T.S.Over (Spec (.of k)) := ⟨C.T.toSpec⟩
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have : IsVariety k C.T.toSpec := IsVariety.mk
  have : IsCurve k (C.T.S ↘ Spec (.of k)) := (isCurve_iff k C.T.toSpec).mpr ⟨inferInstance, C.dim⟩
  have : IsProper (C.T.S ↘ Spec (.of k)) := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have := C.normal
  have hp : Stacks.Chow.principalDivisorDegree C.T.toSpec f = 0 :=
    Stacks.Chow.principalDivisorDegree_eq_zero_of_isNormal k C.T.S f h.1
  unfold Stacks.Chow.principalDivisorDegree at hp
  have hs : Function.support (fun x : C.T.S =>
      C.T.S.ord f x * (C.T.toSpec.residueDegree x : ℤ)) ⊆
      ↑(G.support.image Subtype.val) := by
    intro x hx
    have hn : C.T.S.ord f x ≠ 0 := fun he => hx (by simp [he])
    have hc : Order.coheight x = 1 := by
      by_contra hh
      exact hn (Scheme.ord_eq_zero_of_coheight_neq_one hh f)
    refine Finset.mem_image.mpr ⟨⟨x,hc⟩, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    rw [h.2]
    exact_mod_cast hn
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image Subtype.val_injective.injOn] at hp
  simp only [curve_residue_one C, Nat.cast_one, mul_one] at hp
  rw [total_eq, Finsupp.sum]
  simp_rw [h.2, ord]
  exact_mod_cast hp

end BCHM.Session1
end
end
