module

public import BCHM.Session2.ResolutionFanResidue
import BCHM.Session3.Frames
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ResidueField
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Codimension along a projective modification and the transcendence
degree of the residue field extension. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.FanBlowup
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

private abbrev residual (X : Variety k) (x : X.S) : Algebra k (X.S.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation x).hom.toAlgebra

theorem codimension (a : Modification Y X) (y : Y.S) :
    letI := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
    Order.coheight (a.f y) = Cardinal.toENat (Algebra.trdeg
      (ResidueField (X.S.presheaf.stalk (a.f y))) (ResidueField (Y.S.presheaf.stalk y))) +
      Order.coheight y := by
  have := X.locallyFiniteType
  have := Y.locallyFiniteType
  let := residual X (a.f y)
  let := residual Y y
  let := (a.f.residueFieldMap y).hom.toAlgebra
  have : IsScalarTower k (X.S.residueField (a.f y)) (Y.S.residueField y) := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    let t := (Scheme.ΓSpecIso (.of k)).inv c
    change Y.S.Γevaluation y (Y.toSpec.appTop t) =
      a.f.residueFieldMap y (X.S.Γevaluation (a.f y) (X.toSpec.appTop t))
    rw [Scheme.Γevaluation_naturality_apply,← a.projective.2]
    rfl
  let e : X.F ≃ₐ[k] Y.F := AlgEquiv.ofCommutes a.pull a.pull_constants
  have he : topologicalKrullDim X.S = topologicalKrullDim Y.S := by
    rw [X.genericDimension.2,Y.genericDimension.2,e.trdeg_eq]
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X.S X.toSpec (a.f y),
    topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y.S Y.toSpec y,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X.S X.toSpec (a.f y),
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y.S Y.toSpec y,
    ringKrullDim_stalk_eq_coheight,ringKrullDim_stalk_eq_coheight,
    ← trdeg_add_eq k (X.S.residueField (a.f y)) (A := Y.S.residueField y),map_add,
    ← WithBot.coe_add,← WithBot.coe_add,add_assoc] at he
  have : Algebra.EssFiniteType k (X.S.residueField (a.f y)) :=
    residueField_essFiniteType k X.toSpec (a.f y)
  have hfin : Cardinal.toENat (Algebra.trdeg k (X.S.residueField (a.f y))) ≠ ⊤ :=
    Cardinal.toENat_ne_top.mpr (trdeg_lt_aleph0 k _)
  exact ENat.add_right_injective_of_ne_top hfin (WithBot.coe_injective he)

end BCHM.Comparison.FanBlowup
end
end
