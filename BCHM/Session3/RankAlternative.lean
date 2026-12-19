module

public import BCHM.Session3.RankPower
public import BCHM.Session3.RankTensor
public import BCHM.Session3.RankPair
import BCHM.Session1.FrameRelations
public import BCHM.Session2.FoundationsFormula
import Mathlib.Tactic.Abel

/-! A tensor-product formulation of the two-divisor test. In this
form the alternative may be pulled back from a family without choosing
divisors on the total space of the family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.RelativeAmple
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Foundations.Rational Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {π : X.S ⟶ W.S}

def Alternative {Y V : Scheme.{u}} (f : Y ⟶ V) (H : Y.Modules) : Prop :=
  ∀ M N : Y.Modules, ∀ [IsInvertibleModule Y M] [IsInvertibleModule Y N],
    (tensorModules Y M N ≅ H) → IsRelativelyAmple f M ∨ IsRelativelyAmple f N

theorem inv_sheaf (hx : IsNormal X.S) {D : Divisor X} (hd : Cartier D) :
    IsInvertibleModule X.S (sheaf hx D) :=
  (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp
    (invertible hx D hd)

def sum_iso (hx : IsNormal X.S) {H D : Divisor X} (hh : Cartier H) (hd : Cartier D) :
    tensorModules X.S (sheaf hx D) (sheaf hx (H + -D)) ≅ sheaf hx H :=
  tensorIso hx D _ hd (cartier_add hh (cartier_neg hd)) ≪≫
    eqToIso (congrArg (sheaf hx) (show D + (H + -D) = H by abel))

theorem alternative (hx : IsNormal X.S) (hp : ProjectiveOver π) (hr : RankOne π)
    {H : Divisor X} (hh : AmpleCartier π H) : Alternative π (sheaf hx H) := by
  intro M N hM hN e
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property M :=
    stacksIsInvertible X.S M
  obtain ⟨D,hd,⟨i⟩⟩ := divisor_of_invertible hx M
  haveI := inv_sheaf hx hd
  have hE := cartier_add hh.1 (cartier_neg hd)
  haveI := inv_sheaf hx hE
  have j : N ≅ sheaf hx (H + -D) :=
    cancel_tensor (M := M) (e ≪≫ (sum_iso hx hh.1 hd).symm ≪≫
      tensorModulesMapIso X.S i.symm (Iso.refl _))
  rw [isRelativelyAmple_congr π _ _ i,isRelativelyAmple_congr π _ _ j,
    relatively_ample hx _ hp hd,relatively_ample hx _ hp hE]
  exact ample_pair hx hp hr hh hd

theorem no_mixed_of_alternative (hx : IsNormal X.S) (hp : ProjectiveOver π)
    (L : X.S.Modules) [IsInvertibleModule X.S L] (ha : Alternative π L) : ¬Mixed π := by
  have : Stacks.SheafOfModules.IsInvertible X.S.sheaf.obj X.S.ringCatSheaf.property L :=
    stacksIsInvertible X.S L
  obtain ⟨H,hh,⟨j⟩⟩ := divisor_of_invertible hx L
  refine no_mixed_of_pair hx H (fun D hd => ?_) hh
  have hE := cartier_add hh (cartier_neg hd)
  haveI := inv_sheaf hx hd
  haveI := inv_sheaf hx hE
  rw [← relatively_ample hx _ hp hd,← relatively_ample hx _ hp hE]
  exact ha _ _ (sum_iso hx hh hd ≪≫ j.symm)

end BCHM.Session3.Rank
end
