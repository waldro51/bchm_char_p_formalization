module

public import BCHM.Session1.LayerSlope
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The local ring at the image of a curve and the finite residual
extension induced by its parametrization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Module
open scoped Classical
universe u
namespace BCHM.Session1.Loss
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k}

abbrev stalkScalar (X : Variety k) (x : X.S) : Algebra k (X.S.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra

abbrev residueScalar (X : Variety k) (x : X.S) : Algebra k (X.S.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra

def incl (X : Variety k) (x : X.S) :
    letI := stalkScalar X x
    X.S.presheaf.stalk x →ₐ[k] X.F :=
  letI := stalkScalar X x
  { algebraMap (X.S.presheaf.stalk x) X.F with
    commutes' c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)
      (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) }

def reduce (X : Variety k) (x : X.S) :
    letI := stalkScalar X x
    letI := residueScalar X x
    X.S.presheaf.stalk x →ₐ[k] X.S.residueField x :=
  letI := stalkScalar X x
  letI := residueScalar X x
  { (X.S.residue x).hom with commutes' _ := rfl }

abbrev imagePoint (C : Curve X) := C.f (genericPoint C.T.S)

abbrev residual (C : Curve X) : X.S.residueField (imagePoint C) →+* C.T.F :=
  ResidueField.lift (C.f.stalkMap (genericPoint C.T.S)).hom

lemma residual_tower (C : Curve X) :
    letI := residueScalar X (imagePoint C)
    letI := (residual C).toAlgebra
    IsScalarTower k (X.S.residueField (imagePoint C)) C.T.F := by
  letI := residueScalar X (imagePoint C)
  letI := (residual C).toAlgebra
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  let z := (Scheme.ΓSpecIso (.of k)).inv a
  let η := genericPoint C.T.S
  change C.T.S.presheaf.germ ⊤ η trivial (C.T.toSpec.appTop z) =
    (ResidueField.lift (C.f.stalkMap η).hom)
      (residue _ (X.S.presheaf.germ ⊤ (C.f η) trivial (X.toSpec.appTop z)))
  rw [ResidueField.lift_residue_apply,← C.overK,Scheme.Hom.comp_appTop]
  exact (C.f.germ_stalkMap_apply ⊤ η trivial (X.toSpec.appTop z)).symm

lemma local_dim {d : ℕ} (hx : topologicalKrullDim X.S = ↑(d+1 : ℕ)) (C : Curve X) :
    letI := residueScalar X (imagePoint C)
    letI := (residual C).toAlgebra
    Algebra.trdeg k (X.S.residueField (imagePoint C)) = 1 ∧
    Module.Finite (X.S.residueField (imagePoint C)) C.T.F ∧
    ringKrullDim (X.S.presheaf.stalk (imagePoint C)) = d := by
  let y := imagePoint C
  let K := X.S.residueField y
  letI := residueScalar X (imagePoint C)
  letI := (residual C).toAlgebra
  have := residual_tower C
  have := X.locallyFiniteType
  have hdim := hx
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec y,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec y,
    ringKrullDim_stalk_eq_coheight] at hdim
  have he : Cardinal.toENat (Algebra.trdeg k K) + Order.coheight y = ((d+1 : ℕ):ℕ∞) :=
    WithBot.coe_injective hdim
  have ht : Algebra.trdeg k K ≠ 0 := by
    intro ht
    rw [ht,map_zero,zero_add] at he
    have hd : Order.KrullDimLE (d+1) X.S := by
      rw [Order.krullDimLE_iff,← Order.krullDim_eq_of_orderIso
        (irreducibleSetEquivPoints (α := X.S))]
      exact hx.le
    have hm := Order.isMin_of_le_coheight_of_krullDimLE (n := d+1) (x := y) he.ge
    apply image_not_closed C
    apply isClosed_of_closure_subset
    intro z hz
    have hh : y ⤳ z := specializes_iff_mem_closure.mpr hz
    exact (Specializes.antisymm (show z ⤳ y from hm hh) hh).eq
  have ht' : Algebra.trdeg k K + Algebra.trdeg K C.T.F = 1 := by
    rw [trdeg_add_eq k K]
    simpa using dimension_trdeg (X := C.T) (n := 1) (by simpa using C.dim)
  have ht₁ : Algebra.trdeg k K = 1 :=
    le_antisymm (le_self_add.trans ht'.le) (Cardinal.one_le_iff_ne_zero.mpr ht)
  have ht₀ : Algebra.trdeg K C.T.F = 0 := by
    by_contra h
    have hle := add_le_add (Cardinal.one_le_iff_ne_zero.mpr ht) (Cardinal.one_le_iff_ne_zero.mpr h)
    rw [ht'] at hle
    exact (by norm_num : ¬ (1:Cardinal.{u}) + 1 ≤ 1) hle
  have := trdeg_eq_zero_iff.mp ht₀
  have := C.T.genericDimension.1
  have := Algebra.EssFiniteType.of_comp k K C.T.F
  refine ⟨ht₁,Algebra.finite_of_essFiniteType_of_isAlgebraic,?_⟩
  rw [ht₁,map_one] at he
  rw [ringKrullDim_stalk_eq_coheight]
  have hl : Order.coheight y ≠ ⊤ := by
    intro h
    rw [h,add_top] at he
    exact ENat.coe_ne_top _ he.symm
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp hl
  rw [← hm,← Nat.cast_one,← Nat.cast_add,ENat.natCast_inj] at he
  have hm' : m = d := by omega
  change (Order.coheight y : WithBot ℕ∞) = _
  rw [← hm,hm']
  rfl

end BCHM.Session1.Loss
end
