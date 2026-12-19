module

public import BCHM.Session5.LinePull
public import BCHM.Session5.CurveRestrictions
public import StacksFrontier.AlgebraicGeometry.Picard.GaloisDescent.Pullback
import BCHM.Session3.RankFrames
import BCHM.Session5.Avoid
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! Comparing the divisor formulation of Cartier restriction with Picard pullback. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Line
open Foundations.Rational Stacks.Picard
variable {k : Type u} [Field k] {X Y : Variety k} {D : Divisor X} {E : Divisor Y}

def cls (hx : IsNormal X.S) (hd : Cartier D) : ofScheme X.S :=
  Stacks.SheafOfModules.picardClass X.S.presheaf X.S.ringCatSheaf.property
    (sheaf hx D) (invertible hx D hd)

theorem represented (hx : IsNormal X.S) (x : ofScheme X.S) :
    ∃ D : Divisor X, ∃ hd : Cartier D, cls hx hd = x := by
  let L := picardRepresentative X.S.toRingedSpace x
  have hL : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L.obj :=
    L.property
  obtain ⟨D,hd,e⟩ := Session3.Rank.divisor_of_invertible hx L.obj
  refine ⟨D,hd,Eq.symm ?_⟩
  exact (classOf_picardRepresentative X.S.toRingedSpace x).symm.trans
    ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr e)

theorem of_pull (hx : IsNormal X.S) (hy : IsNormal Y.S) (f : Y.S ⟶ X.S)
    (hd : Cartier D) (he : Cartier E)
    (h : schemePullbackClass f (cls hx hd) = cls hy he) : RestrictsCartier f D E := by
  have g := (pullbackClass_classOf f.toLRSHom.toShHom (sheaf hx D)
    (invertible hx D hd)).symm.trans h
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mp g
  exact (induced (hx := hx) (hy := hy) f hd e).restricts hd he

theorem pull_iff (hx : IsNormal X.S) (hy : IsNormal Y.S) (f : Y.S ⟶ X.S)
    (hd : Cartier D) (he : Cartier E) :
    schemePullbackClass f (cls hx hd) = cls hy he ↔ RestrictsCartier f D E := by
  refine ⟨of_pull hx hy f hd he,fun h => ?_⟩
  obtain ⟨A,ha,eq⟩ := represented hy (schemePullbackClass f (cls hx hd))
  have hA := of_pull hx hy f hd ha eq.symm
  exact eq.symm.trans ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
    (equivalent hy (Completion.linear hx hA h)))

theorem hasPoint (X : Variety k) : ∃ x : X.S, IsClosed ({x} : Set X.S) := by
  have := varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (X := X.S) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  exact ⟨x,hx⟩

theorem pull_zero {S T : Scheme.{u}} (f : S ⟶ T) : schemePullbackClass f 0 = 0 :=
  map_zero (schemePullbackClassHom f)

variable [IsAlgClosed k]

theorem cls_zero (hx : IsNormal X.S) (hz : Cartier (0 : Divisor X)) : cls hx hz = 0 := by
  obtain ⟨x,hx'⟩ := hasPoint X
  have := varietyFiniteType X
  let f := X.toSpec ≫ pointOfClosedPoint X.toSpec x hx'
  obtain ⟨D,hd,e⟩ := represented hx 0
  have h : RestrictsCartier f D 0 := Completion.constant f hd fun a b =>
    (pointOfClosedPoint_apply X.toSpec x hx' (X.toSpec a)).trans
      (pointOfClosedPoint_apply X.toSpec x hx' (X.toSpec b)).symm
  exact ((pull_iff hx hx f hd hz).mpr h).symm.trans
    ((congrArg (schemePullbackClass f) e).trans (pull_zero f))

theorem pull_constant (hx : IsNormal X.S) (hy : IsNormal Y.S) (f : Y.S ⟶ X.S)
    (hf : ∀ a b, f a = f b) (L : ofScheme X.S) : schemePullbackClass f L = 0 := by
  obtain ⟨D,hd,rfl⟩ := represented hx L
  have h := Completion.constant f hd hf
  exact ((pull_iff hx hy f hd h.2.1).mpr h).trans (cls_zero hy h.2.1)

end BCHM.NR.Line
end
