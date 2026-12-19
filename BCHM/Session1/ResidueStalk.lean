module

public import BCHM.Session1.ResiduePoint

/-! The map on stalks associated to a morphism of points agrees
with the map obtained by precomposing a diagram of neighbourhoods. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits GrothendieckTopology AlgebraicGeometry Opposite
universe u
namespace BCHM.Session1.Lattice

variable {B : BigEtaleSite.{u}} {X : B.Scheme} {x y : X.obj}
    (t : geometricPointFiber B X.obj X.property (GeometricPoint.ofPoint X.obj x) ⟶
         geometricPointFiber B X.obj X.property (GeometricPoint.ofPoint X.obj y))

theorem stalk_pre (E : IntEt B X) :
    (show Gp B X y ⟶ Gp B X x from ⟨t⟩).sheafFiber.app E =
      colimit.pre ((Functor.Elements.π (Gp B X y).fiber).op ⋙ E.obj)
        (NatTrans.mapElements t).op := by
  apply (Gp B X x).presheafFiber_hom_ext (P := E.obj)
  intro U z
  refine (germ_comp (show Gp B X y ⟶ Gp B X x from ⟨t⟩) U z E.obj).trans ?_
  exact (colimit.ι_pre ((Functor.Elements.π (Gp B X y).fiber).op ⋙ E.obj)
    (NatTrans.mapElements t).op (op ((Gp B X x).fiber.elementsMk U z))).symm

end BCHM.Session1.Lattice
end