module

public import BCHM.Session1.KleimanSheaf
public import BCHM.Session1.ProjectiveAmple
public import BCHM.Session1.CurveBounds
public import BCHM.Session1.KleimanFrames
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import BCHM.Session3.RankFrames
import StacksFrontier.AlgebraicGeometry.RelativeAmpleAffineBase.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Rational sheaves and the Picard group. Only the direction from a
line bundle pullback to rational restriction is needed here. This part
of Session5.PicardLine is independent of numerical equivalence. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.Picard
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
open Foundations.Rational
variable {k : Type u} [Field k] {X Y : Variety k} {D E : Divisor X}

def base (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0, (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

abbrev toBase (X : Variety k) : X.S ⟶ (base k).S := X.toSpec

theorem projective (hp : IsHProjective X.toSpec) : ProjectiveOver (toBase X) :=
  ⟨hp,Category.comp_id _⟩

theorem absolute_ample (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) (hd : Cartier D) :
    letI : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
    Stacks.Ample.IsAmple X.S (sheaf hx D) ↔ AmpleCartier (toBase X) D := by
  have : IsAffine (base k).S := inferInstanceAs (IsAffine (Spec (.of k)))
  have : IsInvertibleModule X.S (sheaf hx D) := invertible hx D hd
  exact (Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple (toBase X)
    (sheaf hx D)).symm.trans (relatively_ample hx D (projective hp) hd)

def integral (X : Variety k) : AddSubgroup (Divisor X) where
  carrier := {D | Cartier D}
  zero_mem' := zero_cartier X
  add_mem' := fun ha hb => cartier_add ha hb
  neg_mem' := fun ha => cartier_neg ha

def cls (hx : IsNormal X.S) (hd : Cartier D) : ofScheme X.S :=
  Stacks.SheafOfModules.picardClass X.S.presheaf X.S.ringCatSheaf.property
    (sheaf hx D) (invertible hx D hd)

theorem cls_add (hx : IsNormal X.S) (hc : Cartier D) (he : Cartier E) :
    cls hx (cartier_add hc he) = cls hx hc + cls hx he := by
  have hi := @Stacks.SheafOfModules.isInvertible_tensorSheaf _ _ _ X.S.presheaf
    X.S.ringCatSheaf.property _ _ _ _ (invertible hx D hc) (invertible hx E he)
  refine Eq.trans ?_ (Stacks.SheafOfModules.picardClass_tensorSheaf _ _ _ _
    (invertible hx D hc) (invertible hx E he) hi).symm
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨(tensorIso hx D E hc he).symm⟩

def pic (hx : IsNormal X.S) : integral X →+ ofScheme X.S where
  toFun D := cls hx (show Cartier D.val from D.property)
  map_add' D E := cls_add hx (D := D.val) (E := E.val) D.property E.property
  map_zero' := by
    let f : integral X → ofScheme X.S := fun D => cls hx (show Cartier D.val from D.property)
    have h (D E : integral X) : f (D+E) = f D + f E :=
      cls_add hx (D := D.val) (E := E.val) D.property E.property
    have h₀ := h 0 0
    rw [zero_add] at h₀
    exact add_left_cancel ((h₀.symm).trans (add_zero (f 0)).symm)

theorem represented (hx : IsNormal X.S) (x : ofScheme X.S) :
    ∃ D : integral X, pic hx D = x := by
  let L := picardRepresentative X.S.toRingedSpace x
  have hL : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L.obj :=
    L.property
  obtain ⟨D,hd,e⟩ := Session3.Rank.divisor_of_invertible hx L.obj
  refine ⟨⟨D,hd⟩,Eq.symm ?_⟩
  exact (classOf_picardRepresentative X.S.toRingedSpace x).symm.trans
    ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr e)

theorem of_pull (hx : IsNormal X.S) (hy : IsNormal Y.S) (f : Y.S ⟶ X.S)
    (D : integral X) (F : integral Y)
    (h : schemePullbackClass f (pic hx D) = pic hy F) : RestrictsCartier f D.val F.val := by
  have hd : Cartier D.val := D.property
  have he : Cartier F.val := F.property
  have g := (pullbackClass_classOf f.toLRSHom.toShHom (sheaf hx D.val)
    (invertible hx D.val hd)).symm.trans h
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp g
  exact (KleimanFrames.induced (hx := hx) (hy := hy) f hd e).restricts hd he

end BCHM.Session1.Kleiman
end
