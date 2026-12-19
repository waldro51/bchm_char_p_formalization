module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! Section representatives for first cohomology, with a relation that
implies divisibility of a class. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
universe u v w w'
namespace BCHM.Session1.Lattice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {T : C} (hT : IsTerminal T)
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.ShortExact)

def connect : S.X₃.obj.obj (op T) →+ Sheaf.H.{w'} S.X₁ 1 :=
  (hS.extClass.postcomp _ (zero_add 1)).comp (Sheaf.H.equiv₀ S.X₃ hT).symm.toAddMonoidHom

theorem connect_surjective [Injective S.X₂] : Function.Surjective (connect hT hS) := by
  intro x
  obtain ⟨u,hu⟩ := Ext.covariant_sequence_exact₁ _ hS x
    (Ext.eq_zero_of_injective _) (zero_add 1)
  refine ⟨Sheaf.H.equiv₀ _ hT u,?_⟩
  change ((Sheaf.H.equiv₀ S.X₃ hT).symm _).comp hS.extClass (zero_add 1) = _
  rw [AddEquiv.symm_apply_apply]
  exact hu

theorem connect_zero (s : S.X₂.obj.obj (op T)) :
    connect hT hS (S.g.hom.app (op T) s) = 0 := by
  change ((Sheaf.H.equiv₀ S.X₃ hT).symm _).comp hS.extClass (zero_add 1) = _
  rw [← Sheaf.H.equiv₀_symm_naturality,Sheaf.H.map_apply,Ext.comp_assoc_of_second_deg_zero,
    hS.comp_extClass,Ext.comp_zero]

theorem connect_multiple (n : ℕ) (z : Sheaf.H.{w'} S.X₃ 0)
    (v : S.X₂.obj.obj (op T)) (t : S.X₃.obj.obj (op T))
    (h : S.g.hom.app (op T) v + n • t = Sheaf.H.equiv₀ S.X₃ hT z) :
    ∃ u : Sheaf.H.{w'} S.X₁ 1, z.comp hS.extClass (zero_add 1) = n • u := by
  refine ⟨connect hT hS t,?_⟩
  have e := congrArg (connect hT hS) h
  rw [map_add,connect_zero,zero_add,map_nsmul] at e
  rw [e]
  change _ = ((Sheaf.H.equiv₀ S.X₃ hT).symm _).comp hS.extClass (zero_add 1)
  rw [AddEquiv.symm_apply_apply]

end BCHM.Session1.Lattice
end