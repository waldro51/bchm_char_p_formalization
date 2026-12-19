module

public import BCHM.Session1.ResidueRestriction
public import Mathlib.CategoryTheory.Sites.Continuous

/-! Divisibility of the restricted cohomology class from an equation
on a neighbourhood admitting a lift. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
universe u v w w'
namespace BCHM.Session1.Lattice

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w'} (Sheaf K AddCommGrpCat.{w})]
    (B : C ⥤ D) [B.IsContinuous J K]
    (L : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (adj : L ⊣ B.sheafPushforwardContinuous AddCommGrpCat.{w} J K)
    {T : C} (hT : IsTerminal T) (hB : IsTerminal (B.obj T))
    {U : D} (hU : IsTerminal U)

theorem restriction_multiple {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)
    (res : ∀ F n, Sheaf.H.{w'} F n →+ Sheaf.H.{w'} (L.obj F) n)
    (h₀ : ∀ x : Sheaf.H.{w'} S.X₃ 0,
      Sheaf.H.equiv₀ _ hU (res _ 0 x) =
        (L.obj S.X₃).obj.map (hB.from U).op
          ((adj.unit.app S.X₃).hom.app (op T) (Sheaf.H.equiv₀ _ hT x)))
    (h₁ : ∀ x : Sheaf.H.{w'} S.X₃ 0,
      res _ 1 (x.comp hS.extClass (zero_add 1)) =
        (res _ 0 x).comp (hS.map_of_exact L).extClass (zero_add 1))
    {V : C} (r : U ⟶ B.obj V) (m : ℕ) (z : S.X₃.obj.obj (op T))
    (v : S.X₂.obj.obj (op V)) (t : S.X₃.obj.obj (op V))
    (he : S.g.hom.app (op V) v + m • t = S.X₃.obj.map (hT.from V).op z) :
    ∃ y : Sheaf.H.{w'} (L.obj S.X₁) 1,
      res _ 1 (connect hT hS z) = m • y := by
  let x := (Sheaf.H.equiv₀ S.X₃ hT).symm z
  have hu : S.g.hom ≫ (adj.unit.app S.X₃).hom =
      (adj.unit.app S.X₂).hom ≫ CategoryTheory.Functor.whiskerLeft B.op (L.map S.g).hom :=
    congrArg (fun f => f.hom) (adj.unit.naturality S.g)
  obtain ⟨a,b,hab⟩ := restrict_relation B S.g (L.map S.g)
    (adj.unit.app S.X₂).hom (adj.unit.app S.X₃).hom hu hT hB r m z v t he
  have hx : Sheaf.H.equiv₀ _ hU (res _ 0 x) =
      (L.obj S.X₃).obj.map (hB.from U).op ((adj.unit.app S.X₃).hom.app (op T) z) := by
    rw [h₀]
    exact congrArg _ (congrArg _ ((Sheaf.H.equiv₀ S.X₃ hT).apply_symm_apply z))
  have h := connect_multiple hU (hS.map_of_exact L) m (res _ 0 x) a b (hab.trans hx.symm)
  obtain ⟨y,hy⟩ := h
  exact ⟨y,(h₁ x).trans hy⟩

end BCHM.Session1.Lattice
end