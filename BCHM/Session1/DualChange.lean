module

public import BCHM.Session1.DualDifferential
public import BCHM.Session1.PrimeExtension
import Mathlib.FieldTheory.IntermediateField.Basic

/-! At a birational point of a pullback of the constants, the images
of the old rational functions and of the enlarged constant field
generate the new function field, even for nonreduced pullbacks. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


open BB.Line
attribute [local instance] Variety.scalars
variable {L : Type u} [Field L] {Y : Variety L}

structure Change (X : Variety k) (Y : Variety L) [Algebra k L] where
  f : Y.S ⟶ X.S
  i : X.F →+* Y.F
  generic : BB.Line.Compatible f i
  Z : Scheme.{u}
  b : Z ⟶ X.S
  c : Z ⟶ Spec (.of L)
  square : IsPullback b c X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L)))
  j : Y.S ⟶ Z
  finite : AlgebraicGeometry.IsFinite j
  surj : Function.Surjective j
  bir : IsIso (j.residueFieldMap (genericPoint Y.S))
  proj : j ≫ b = f
  «over» : j ≫ c = Y.toSpec
  normal : IsNormal Y.S

namespace Change
variable [Algebra k L] (a : Change X Y)

theorem scalars (d : k) : a.i (algebraMap k X.F d) = algebraMap L Y.F (algebraMap k L d) := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom a.i) =
      Spec.map (CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom (algebraMap L Y.F)) := by
    rw [Spec.map_comp,Spec.map_comp,← genericScalars,← genericScalars,← Category.assoc,
      ← show Y.S.fromSpecStalk (genericPoint Y.S) ≫ a.f = _ from a.generic,Category.assoc,
      ← a.proj,← a.over,Category.assoc,a.square.w,Category.assoc,Category.assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) d

theorem generates (S : Subfield Y.F) (hl : ∀ d : L, algebraMap L Y.F d ∈ S)
    (hi : ∀ x, a.i x ∈ S) : ∀ z, z ∈ S := by
  let r := a.i.codRestrict S hi
  let l := (algebraMap L Y.F).codRestrict S hl
  let φ := CommRingCat.ofHom S.subtype
  let u := X.S.fromSpecStalk (genericPoint X.S)
  let v := Y.S.fromSpecStalk (genericPoint Y.S)
  let w := Spec.map (CommRingCat.ofHom r) ≫ u
  let t := Spec.map (CommRingCat.ofHom l)
  have hc : w ≫ X.toSpec = t ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    have he : CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom r =
        CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom l := by
      apply CommRingCat.hom_ext
      exact RingHom.ext fun d => Subtype.ext (a.scalars d)
    unfold w t u
    rw [Category.assoc,genericScalars,← Spec.map_comp,← Spec.map_comp,he]
  let g := a.square.lift w t hc
  have he : Spec.map φ ≫ g = v ≫ a.j := by
    apply a.square.hom_ext
    · rw [Category.assoc,Category.assoc,a.proj,show g ≫ a.b = w from a.square.lift_fst _ _ _]
      unfold w
      rw [← Category.assoc,← Spec.map_comp]
      exact Eq.symm a.generic
    · rw [Category.assoc,Category.assoc,a.over,show g ≫ a.c = t from a.square.lift_snd _ _ _]
      unfold t
      rw [← Spec.map_comp]
      exact (genericScalars Y).symm
  intro z
  obtain ⟨x,hx⟩ := surjective_lift φ g a.j he a.bir z
  exact hx ▸ x.property

theorem constant_integral (x : X.F) (hx : _root_.IsIntegral k x) :
    _root_.IsIntegral L (a.i x) := by
  letI : Algebra k Y.F := ((algebraMap L Y.F).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L Y.F := IsScalarTower.of_algebraMap_eq' rfl
  let m : X.F →ₐ[k] Y.F := { a.i with commutes' := a.scalars }
  exact (hx.map m).tower_top
end Change

end BCHM.Session1.Duality
end
