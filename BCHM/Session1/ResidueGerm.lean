module

public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.Algebra.Category.Grp.EpiMono

/-! Simultaneous representatives for a divisibility relation at a site
point. A single neighbourhood works for both sections and the equality. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace BCHM.Session1.Lattice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (P : GrothendieckTopology.Point.{v} J) {T : C} (hT : IsTerminal T)
    [HasColimitsOfSize.{v,v} AddCommGrpCat.{w}]
    {A E : Cᵒᵖ ⥤ AddCommGrpCat.{w}}

include hT in
/-- Specialization of the germ of a global section. -/
theorem germ_compare {P' : GrothendieckTopology.Point.{v} J} (e : P' ⟶ P)
    (x : P.fiber.obj T) (y : P'.fiber.obj T) (z : E.obj (op T)) :
    e.presheafFiber.app E (P.toPresheafFiber T x E z) = P'.toPresheafFiber T y E z := by
  letI := P'.uniqueFiberObj T hT
  rw [← ConcreteCategory.comp_apply, GrothendieckTopology.Point.Hom.presheafFiber_app, GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc (hφ := _) ,
    Subsingleton.elim (e.hom.app T x) y]

variable [PreservesFilteredColimitsOfSize.{v,v} (forget AddCommGrpCat.{w})]

theorem representative_relation (f : A ⟶ E) (m : ℕ) (z : E.obj (op T))
    (x : P.fiber.obj T) (a : (P.presheafFiber.obj A : AddCommGrpCat.{w})) (b : (P.presheafFiber.obj E : AddCommGrpCat.{w}))
    (h : P.presheafFiber.map f a + m • b = P.toPresheafFiber T x E z) :
    ∃ (Y : C) (_ : P.fiber.obj Y) (v : A.obj (op Y)) (t : E.obj (op Y)),
      f.app (op Y) v + m • t = E.map (hT.from Y).op z := by
  letI := P.uniqueFiberObj T hT
  obtain ⟨V,y,v,rfl⟩ := P.toPresheafFiber_jointly_surjective (P := A) a
  obtain ⟨U,r,t,rfl⟩ := P.toPresheafFiber_jointly_surjective (P := E) b
  let I := P.fiber.elementsMk V y
  let K := P.fiber.elementsMk U r
  let W := IsCofiltered.min I K
  let p := IsCofiltered.minToLeft I K
  let q := IsCofiltered.minToRight I K
  let v' := A.map p.hom.op v
  let t' := E.map q.hom.op t
  have hw : P.toPresheafFiber W.obj W.val E (f.app _ v' + m • t') =
      P.toPresheafFiber W.obj W.val E (E.map (hT.from W.obj).op z) := by
    unfold v' t'
    rw [map_add,map_nsmul,← GrothendieckTopology.Point.toPresheafFiber_naturality_apply,
      GrothendieckTopology.Point.toPresheafFiber_w_apply,
      GrothendieckTopology.Point.toPresheafFiber_w_apply,
      GrothendieckTopology.Point.toPresheafFiber_w_apply,p.map_val,q.map_val,
      Subsingleton.elim (P.fiber.map (hT.from W.obj) W.val) x]
    exact h
  obtain ⟨Y,g,u,_,hg⟩ := (P.toPresheafFiber_eq_iff' _ _ _ _).mp hw
  refine ⟨Y,u,A.map g.op v',E.map g.op t',?_⟩
  rw [map_add,map_nsmul,← CategoryTheory.Functor.map_comp_apply E (hT.from W.obj).op g.op z,← op_comp,
      hT.hom_ext (g ≫ hT.from W.obj) (hT.from Y)] at hg
  rw [← hg,← ConcreteCategory.comp_apply, f.naturality, ConcreteCategory.comp_apply]

end BCHM.Session1.Lattice
end