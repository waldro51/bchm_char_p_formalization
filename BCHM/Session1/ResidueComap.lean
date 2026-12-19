module

public import BCHM.Session1.ResidueTransport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.Basic

/-! Specialization for sheaves pulled back along a stratum. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite GrothendieckTopology
universe u v w
namespace BCHM.Session1.Lattice

variable {C D : Type*} [Category.{w} C] [Category.{w} D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {P Q : Point.{w} K} (e : Q ⟶ P)
  (g : C ⥤ D) [RepresentablyFlat g] [g.IsContinuous J K] (hg : CoverPreserving J K g)
  [InitiallySmall.{w} (g ⋙ P.fiber).Elements] [InitiallySmall.{w} (g ⋙ Q.fiber).Elements]
  {A : Type*} [Category.{v} A] [HasProducts.{w} A] [HasColimitsOfSize.{w,w} A]
  [(g.sheafPushforwardContinuous A J K).IsRightAdjoint]

def over_map : Q.comap g hg ⟶ P.comap g hg :=
  ⟨Functor.whiskerLeft g e.hom⟩

theorem specialization_over (E : Sheaf J A)
    (h : IsIso (e.sheafFiber.app ((g.sheafPullback A J K).obj E))) :
    IsIso ((over_map e g hg).sheafFiber.app E) := by
  have he : (over_map e g hg).sheafFiber.app E ≫ (Q.sheafFiberComapIso g hg A).hom.app E =
      (P.sheafFiberComapIso g hg A).hom.app E ≫
        e.sheafFiber.app ((g.sheafPullback A J K).obj E) := by
    apply (P.comap g hg).presheafFiber_hom_ext (P := E.obj)
    intro X x
    have h₀ : (P.comap g hg).toPresheafFiber X x E.obj ≫
        (over_map e g hg).sheafFiber.app E =
      (Q.comap g hg).toPresheafFiber X (e.hom.app (g.obj X) x) E.obj :=
      germ_comp (over_map e g hg) X x E.obj
    erw [← Category.assoc, h₀]
    change (Q.comap g hg).toSheafFiber E X (e.hom.app (g.obj X) x) ≫ _ =
      (P.comap g hg).toSheafFiber E X x ≫ _ ≫ _
    erw [Point.toSheafFiber_sheafFiberComapIso_hom,← Category.assoc,
      Point.toSheafFiber_sheafFiberComapIso_hom,Category.assoc]
    apply congrArg (fun r => ((g.sheafAdjunctionContinuous A J K).unit.app E).hom.app (op X) ≫ r)
    exact (germ_comp e (g.obj X) x ((g.sheafPullback A J K).obj E).obj).symm
  have h' : IsIso ((over_map e g hg).sheafFiber.app E ≫
      (Q.sheafFiberComapIso g hg A).hom.app E) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((Q.sheafFiberComapIso g hg A).hom.app E)

end BCHM.Session1.Lattice
end