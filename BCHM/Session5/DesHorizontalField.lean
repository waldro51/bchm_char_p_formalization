module

public import BCHM.Divisors
public import BCHM.Session5.DesFieldLift
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.NormNum
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ImmediateSpecialization
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A horizontal prime has a coefficient field containing the base functions
and leaving at most one transcendental variable in the function field. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

private lemma immediatePrime (Q : Prime X) :
    IsImmediateSpecialization (genericPoint X.S) Q.val := by
  have hmax : IsMax (genericPoint X.S) :=
    fun z _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes z)
  refine ⟨genericPoint_specializes _,fun e => ?_,fun z hg hz => ?_⟩
  · have h := Order.coheight_eq_zero.mpr hmax
    rw [e,Q.property] at h
    exact one_ne_zero h
  by_cases he : z = Q.val
  · exact .inr he
  have hlt : Q.val < z := ⟨Scheme.le_iff_specializes.mpr hz,fun h => he
    (hz.antisymm (Scheme.le_iff_specializes.mp h)).eq⟩
  have h := Order.coheight_add_one_le hlt
  rw [Q.property] at h
  have hzero : Order.coheight z = 0 := by
    by_contra hn
    have hh := le_trans (add_le_add_left (Order.one_le_iff_pos.mpr (pos_of_ne_zero hn)) 1) h
    norm_num at hh
  have hm := Order.coheight_eq_zero.mp hzero
  exact .inl (hg.antisymm (Scheme.le_iff_specializes.mp
    (hm (Scheme.le_iff_specializes.mpr hg)))).eq.symm

lemma horizontalField (hπ : ProjectiveOver π) (Q : Prime X)
    (hQ : π Q.val = genericPoint U.S) (V : U.S.Opens) (hv : π Q.val ∈ V)
    [Nonempty (π ⁻¹ᵁ V)] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra L X.F), Algebra.trdeg L X.F ≤ 1 ∧
      (∀ c : L, c ≠ 0 → ord Q (algebraMap L X.F c) = 0) ∧
      ∀ s : Γ(U.S,V), X.S.germToFunctionField (π ⁻¹ᵁ V) (π.app V s) ∈
        Set.range (algebraMap L X.F) := by
  have : LocallyOfFiniteType X.toSpec := by
    obtain ⟨n,i,_,_,e⟩ := X.quasiProjective
    have := isProper_projectiveSpaceOver n (Spec (.of k))
    rw [← e]
    infer_instance
  let η := genericPoint X.S
  let R := X.S.presheaf.stalk Q.val
  let F := U.S.presheaf.stalk (π Q.val)
  have hf : IsField F := by
    unfold F
    rw [hQ]
    exact Field.toIsField _
  let := hf.toField
  let := X.scalars
  let := (π.stalkMap Q.val).hom.toAlgebra
  let : Algebra k F := ((Scheme.ΓSpecIso (.of k)).inv ≫ U.toSpec.appTop ≫
    U.S.presheaf.germ ⊤ (π Q.val) trivial).hom.toAlgebra
  let : Algebra k R := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫
    X.S.presheaf.germ ⊤ Q.val trivial).hom.toAlgebra
  have : IsScalarTower k R X.F := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    exact (X.S.algebraMap_germ_eq_germToFunctionField
      (U := ⊤) (x := Q.val) trivial _).symm
  have : IsScalarTower k F R := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    let c := (Scheme.ΓSpecIso (.of k)).inv a
    change X.S.presheaf.germ ⊤ Q.val trivial (X.toSpec.appTop c) =
      π.stalkMap Q.val (U.S.presheaf.germ ⊤ _ trivial (U.toSpec.appTop c))
    rw [← hπ.2]
    exact (π.germ_stalkMap_apply ⊤ Q.val trivial (U.toSpec.appTop c)).symm
  let : Algebra k (X.S.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation η).hom.toAlgebra
  let r : X.F →ₐ[k] X.S.residueField η := { toRingHom := (X.S.residue η).hom, commutes' := fun _ => rfl }
  have hd : Algebra.trdeg k X.F ≤ Algebra.trdeg k (IsLocalRing.ResidueField R) + 1 :=
    (trdeg_le_of_injective r r.injective).trans_eq
      (trdeg_residueField_eq_add_one_of_isImmediateSpecialization k X.S X.toSpec (immediatePrime Q))
  have hfin : Algebra.trdeg k (IsLocalRing.ResidueField R) < Cardinal.aleph0 :=
    finTrdeg_iff_trdeg.mp (residueField_finTrdeg k X.toSpec Q.val)
  obtain ⟨L,_,j,hj,ht⟩ := liftCoefficientField k F R X.F hd hfin
  let := ((algebraMap R X.F).comp j).toAlgebra
  refine ⟨L,inferInstance,inferInstance,ht,fun c hc => ?_,fun s => ?_⟩
  · exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((isUnit_iff_ne_zero.mpr hc).map j)
  obtain ⟨a,ha⟩ := hj ⟨U.S.presheaf.germ V _ hv s,rfl⟩
  refine ⟨a,?_⟩
  change algebraMap R X.F (j a) = _
  rw [ha]
  change algebraMap R X.F (π.stalkMap Q.val (U.S.presheaf.germ V _ hv s)) = _
  rw [π.germ_stalkMap_apply, X.S.algebraMap_germ_eq_germToFunctionField hv]

end BCHM.NV
