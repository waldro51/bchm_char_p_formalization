module

public import BCHM.Session5.PicardBase
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth

/-! The smooth projective variety attached to a proper open component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
universe u
namespace BCHM.NR.Line
variable {k : Type u} [Field k] {C : Variety k}
  {Y Z : Over (Spec (.of k))}

theorem isCurve (hd : topologicalKrullDim C.S = 1) (hp : IsHProjective C.toSpec) :
    IsCurve k C.toSpec := by
  have := isProper_of_isProjectiveMorphism _ hp
  have : IsVariety k C.toSpec := IsVariety.mk
  exact IsCurve.mk hd

theorem projective_iso (e : Y ≅ Z) (hz : IsProjectiveMorphism Z.hom) :
    IsProjectiveMorphism Y.hom :=
  IsProjectiveMorphism.of_iso ((Over.forget _).mapIso e.symm) (Iso.refl _) (by
    change e.inv.left ≫ Y.hom = Z.hom ≫ 𝟙 _
    rw [Over.w,Category.comp_id]) hz

def model (Y : Over (Spec (.of k))) (hp : IsProjectiveMorphism Y.hom)
    [IsProperVariety k Y.hom] : Variety k where
  S := Y.left
  toSpec := Y.hom
  integral := inferInstance
  noetherian := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  quasiProjective := (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mp hp).1

theorem normal_model (Y : Over (Spec (.of k))) (hp : IsProjectiveMorphism Y.hom)
    [IsProperVariety k Y.hom] [Smooth Y.hom] : IsNormal (model Y hp).S := by
  change IsNormal Y.left
  exact isNormal_of_isRegular Y.left (isRegular_of_smooth_over_field Y.hom)

end BCHM.NR.Line
end
