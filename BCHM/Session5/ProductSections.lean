module

public import BCHM.Types.NefReduction
import BCHM.Session5.Avoid
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Fiber

/-! Sections of the product through closed points, and the corresponding fibre isomorphisms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace BCHM.NR.Product
variable {k : Type u} [Field k] {X Y : Variety k} (P : Product X Y)

theorem snd_overK : P.snd ≫ Y.toSpec = P.W.toSpec := P.square.w.symm.trans P.overK

def swap : Product Y X := ⟨P.W,P.snd,P.fst,P.snd_overK,P.square.flip,P.normal⟩

variable [IsAlgClosed k]

theorem firstSection (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    ∃ i : Y.S ⟶ P.W.S, i ≫ P.snd = 𝟙 _ ∧ ∀ y, P.fst (i y) = x := by
  have := varietyFiniteType X
  let s := pointOfClosedPoint X.toSpec x hx
  have h : (Y.toSpec ≫ s) ≫ X.toSpec = 𝟙 Y.S ≫ Y.toSpec := by
    rw [Category.assoc,pointOfClosedPoint_comp,Category.comp_id,Category.id_comp]
  refine ⟨_, P.square.lift_snd _ _ h, fun y => ?_⟩
  rw [← Scheme.Hom.comp_apply, P.square.lift_fst, Scheme.Hom.comp_apply]
  exact pointOfClosedPoint_apply _ _ _ _

theorem secondSection (y : Y.S) (hy : IsClosed ({y} : Set Y.S)) :
    ∃ i : X.S ⟶ P.W.S, i ≫ P.fst = 𝟙 _ ∧ ∀ x, P.snd (i x) = y :=
  P.swap.firstSection y hy

theorem fibreSnd (x : X.S) (hx : IsClosed ({x} : Set X.S)) :
    IsIso (P.fst.fiberι x ≫ P.snd) := by
  have := varietyFiniteType X
  have hi : IsIso (X.S.fromSpecResidueField x ≫ X.toSpec) := by
    rw [← SpecMap_residueFieldIsoBase_inv X.toSpec x hx]
    infer_instance
  exact ((IsPullback.of_hasPullback P.fst (X.S.fromSpecResidueField x)).paste_horiz
    P.square.flip).isIso_fst_of_isIso hi

theorem fibreFst (y : Y.S) (hy : IsClosed ({y} : Set Y.S)) :
    IsIso (P.snd.fiberι y ≫ P.fst) := P.swap.fibreSnd y hy

end BCHM.NR.Product
end
