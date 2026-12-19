module

public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

/-! Complementary line bundles, specified by their product with the given
line bundle. A specified product persists under every base change. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open Stacks.Ample Stacks.RelativeVeryAmple
universe u
namespace BCHM.Session3.Rank

variable {Y : Scheme.{u}}

abbrev tensorFunctor (Y : Scheme.{u}) :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u,u,u,u,u}
    ⟨Y.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ Y.presheaf (forget₂ CommRingCat RingCat)
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y)⟩

theorem tensor_left (M : Y.Modules) :
    IsInvertibleModule Y M ↔ ((tensorFunctor Y).obj M).IsEquivalence :=
  Stacks.SheafOfModules.isInvertible_iff_tensorLeftFunctor_isEquivalence
    Y.presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) M

theorem complement_exists (M H : Y.Modules) [IsInvertibleModule Y M] [IsInvertibleModule Y H] :
    ∃ N : Y.Modules, IsInvertibleModule Y N ∧ Nonempty (tensorModules Y M N ≅ H) := by
  have := (tensor_left M).mp ‹_›
  have := (tensor_left H).mp ‹_›
  let F := tensorFunctor Y
  let N := (F.obj M).objPreimage H
  let e := (F.obj M).objObjPreimageIso H
  refine ⟨N,(tensor_left N).mpr ?_,⟨e⟩⟩
  have : (F.obj N ⋙ F.obj M).IsEquivalence :=
    Functor.isEquivalence_of_iso (F.mapIso e.symm ≪≫
      Stacks.SheafOfModules.tensorLeftFunctorObjIso Y.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) M N)
  exact Functor.isEquivalence_of_comp_right _ (F.obj M)

def cancel_tensor {M N L : Y.Modules} [IsInvertibleModule Y M]
    (e : tensorModules Y M N ≅ tensorModules Y M L) : N ≅ L := by
  have := (tensor_left M).mp ‹_›
  exact ((tensorFunctor Y).obj M).preimageIso e

def complement_baseChange {T : Scheme.{u}} (i : T ⟶ Y) {M H N : Y.Modules}
    (e : tensorModules Y M N ≅ H) {M' H' : T.Modules}
    (eM : (Scheme.Modules.pullback i).obj M ≅ M')
    (eH : (Scheme.Modules.pullback i).obj H ≅ H') :
    tensorModules T M' ((Scheme.Modules.pullback i).obj N) ≅ H' :=
  tensorModulesMapIso T eM.symm (Iso.refl _) ≪≫ (pullbackTensorModulesIso i M N).symm ≪≫
    (Scheme.Modules.pullback i).mapIso e ≪≫ eH

end BCHM.Session3.Rank
end
