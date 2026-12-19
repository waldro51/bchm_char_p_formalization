module

public import BCHM.Session1.ResidueBase
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RestrictionDegreeZero
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionLongExactSequence

/-! Divisibility after restriction to a curve. The restriction map
on cohomology is the same one used in the étale Picard comparison. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
open Stacks.EtaleCohomology
attribute [local instance high] AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology
universe u
namespace BCHM.Session1.Lattice

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [HasExt.{u+2} (AbEt X)] [HasExt.{u+2} (AbEt Y)]

theorem etale_multiple {S : ShortComplex (AbEt X)} (hS : S.ShortExact)
    {W : X.Etale} (r : Scheme.Etale.mk (𝟙 Y) ⟶ (smallEtaleBaseChange f).obj W)
    (m : ℕ) (z : S.X₃.obj.obj (op (Scheme.Etale.mk (𝟙 X))))
    (v : S.X₂.obj.obj (op W)) (t : S.X₃.obj.obj (op W))
    (he : S.g.hom.app (op W) v + m • t = S.X₃.obj.map ((finalEt X).from W).op z) :
    ∃ y : Sheaf.H.{u+2} ((etaleAbelianInverseImage.{u,0} f).obj S.X₁) 1,
      etaleCohomologyRestrictionMap.{u,0,u+2} f _ 1 (connect (finalEt X) hS z) = m • y := by
  refine restriction_multiple (smallEtaleBaseChange f) (etaleAbelianInverseImage.{u,0} f)
    (etaleAbelianInverseImageDirectImageAdj.{u,0} f) (finalEt X)
    ((finalEt X).isTerminalObj (smallEtaleBaseChange f)) (finalEt Y) hS
    (etaleCohomologyRestrictionMap.{u,0,u+2} f) ?_ ?_ r m z v t he
  · rw [Subsingleton.elim (finalEt X) (isTerminalEtaleMkId X)]
    exact equiv₀_etaleCohomologyRestrictionMap_zero.{u,0,u+2} f S.X₃ (finalEt Y)
  · exact etaleCohomologyRestrictionMap_comp_extClass.{u,0,u+2} f hS 0 1 (zero_add 1)

end BCHM.Session1.Lattice
end
