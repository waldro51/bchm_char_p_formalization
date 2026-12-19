module

public import Mathlib.CategoryTheory.Sites.Point.Category

/-! Comparison of specialization maps under changes of coefficients
and natural isomorphisms of sheaves. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite GrothendieckTopology
universe u v w
namespace BCHM.Session1.Lattice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {P Q : Point.{v} J} (e : Q ⟶ P) {A B : Type*} [Category* A] [Category* B]
    [HasColimitsOfSize.{v,v} A] [HasColimitsOfSize.{v,v} B]

@[reassoc]
theorem germ_comp (X : C) (x : P.fiber.obj X) (E : Cᵒᵖ ⥤ A) :
    P.toPresheafFiber X x E ≫ e.presheafFiber.app E =
      Q.toPresheafFiber X (e.hom.app X x) E := by
  rw [Point.Hom.presheafFiber_app, Point.toPresheafFiber_presheafFiberDesc (hφ := _)]

theorem compare_iso (f : A ⥤ B) [PreservesFilteredColimitsOfSize.{v,v} f] (E : Cᵒᵖ ⥤ A) :
    e.presheafFiber.app (E ⋙ f) ≫ (Q.presheafFiberCompIso f).hom.app E =
      (P.presheafFiberCompIso f).hom.app E ≫ f.map (e.presheafFiber.app E) := by
  apply P.presheafFiber_hom_ext
  intro X x
  rw [germ_comp_assoc,Point.toPresheafFiber_presheafFiberCompIso_hom_app,
    Point.toPresheafFiber_presheafFiberCompIso_hom_app_assoc,← f.map_comp,germ_comp]

theorem specialization_change (f : A ⥤ B) [PreservesFilteredColimitsOfSize.{v,v} f]
    (E : Sheaf J A) (G : Sheaf J B) (i : G.obj ≅ E.obj ⋙ f)
    (h : IsIso (e.sheafFiber.app E)) : IsIso (e.sheafFiber.app G) := by
  change IsIso (e.presheafFiber.app E.obj) at h
  change IsIso (e.presheafFiber.app G.obj)
  have : IsIso (e.presheafFiber.app (E.obj ⋙ f)) := by
    have h₁ : IsIso (e.presheafFiber.app (E.obj ⋙ f) ≫
        (Q.presheafFiberCompIso f).hom.app E.obj) := by
      rw [compare_iso]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((Q.presheafFiberCompIso f).hom.app E.obj)
  have h₂ : IsIso (e.presheafFiber.app G.obj ≫ Q.presheafFiber.map i.hom) := by
    rw [← e.presheafFiber.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Q.presheafFiber.map i.hom)

def stalk_change (P : Point.{v} J) (f : A ⥤ B) [PreservesFilteredColimitsOfSize.{v,v} f]
    (E : Sheaf J A) (G : Sheaf J B) (i : G.obj ≅ E.obj ⋙ f) :
    P.sheafFiber.obj G ≅ f.obj (P.sheafFiber.obj E) :=
  P.presheafFiber.mapIso i ≪≫ (P.presheafFiberCompIso f).app E.obj

end BCHM.Session1.Lattice
end