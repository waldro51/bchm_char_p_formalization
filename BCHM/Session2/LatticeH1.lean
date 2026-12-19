module

public import BCHM.Session2.LatticeCech
public import BCHM.Session2.LatticeTensor
public import BCHM.Session2.LatticePresentation

/-! Cohomological vanishing supplies the rational descent datum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.RelativeVeryAmple
open scoped Classical
universe u
namespace BCHM.Comparison.Lattice
open BCHM.Foundations.Rational
variable {k : Type u} [Field k] {X : Variety k} {r : ℕ}

theorem h1Zero (M : Lattice X r) (hx : IsNormal X.S) (D : Divisor X) (hc : Cartier D)
    (h : IsZero (Hgroup X.S.ringCatSheaf ⊤ 1
      (tensorModules X.S M.moduleSheaf (sheaf hx D)))) :
    H1Zero M D := by
  let T := M.twist hx D hc
  have hz : IsZero (Hgroup X.S.ringCatSheaf ⊤ 1 T.moduleSheaf) :=
    h.of_iso ((Hfunctor X.S.ringCatSheaf ⊤ 1).mapIso (M.twistIso hx D hc)).symm
  intro m V hv hcov c hs he
  let A : Atlas X m := ⟨fun i => (V i).1,fun i => (V i).2,hv,hcov⟩
  exact T.splitCocycle A T.coherent hz c hs he

end BCHM.Comparison.Lattice
end
