module

public import BCHM.Session1.ResidueConnecting

/-! Transporting a relation through the inverse-image unit. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace BCHM.Session1.Lattice

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (B : C ⥤ D)
    {A E : Sheaf J AddCommGrpCat.{w}} {A' E' : Sheaf K AddCommGrpCat.{w}}
    (f : A ⟶ E) (g : A' ⟶ E')
    (a : A.obj ⟶ B.op ⋙ A'.obj) (e : E.obj ⟶ B.op ⋙ E'.obj)

/-- The choice of a lift over a neighbourhood suffices. We do not
need the comparison of higher direct images with a colimit of the
cohomology of the neighbourhoods. -/
theorem restrict_relation
    (h : f.hom ≫ e = a ≫ CategoryTheory.Functor.whiskerLeft B.op g.hom)
    {T V : C} (hT : IsTerminal T) (hB : IsTerminal (B.obj T)) {U : D}
    (r : U ⟶ B.obj V) (m : ℕ) (z : E.obj.obj (op T))
    (v : A.obj.obj (op V)) (t : E.obj.obj (op V))
    (he : f.hom.app (op V) v + m • t = E.obj.map (hT.from V).op z) :
    ∃ (v' : A'.obj.obj (op U)) (t' : E'.obj.obj (op U)),
      g.hom.app (op U) v' + m • t' =
        E'.obj.map (hB.from U).op (e.app (op T) z) := by
  refine ⟨A'.obj.map r.op (a.app _ v),E'.obj.map r.op (e.app _ t),?_⟩
  have hf := congr($(congr_app h (op V)) v)
  change e.app (op V) (f.hom.app (op V) v) = g.hom.app (op (B.obj V)) (a.app (op V) v) at hf
  have hz := congr($(e.naturality (hT.from V).op) z)
  change e.app (op V) (E.obj.map (hT.from V).op z) =
    E'.obj.map (B.map (hT.from V)).op (e.app (op T) z) at hz
  rw [← ConcreteCategory.comp_apply,g.hom.naturality,ConcreteCategory.comp_apply,← hf,
    ← map_nsmul,← map_add,← map_nsmul,← map_add,he,hz,
    ← CategoryTheory.Functor.map_comp_apply,← op_comp,hB.hom_ext (r ≫ B.map (hT.from V)) (hB.from U)]

end BCHM.Session1.Lattice
end