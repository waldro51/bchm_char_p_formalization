module

public import BCHM.Types.BasePointFree
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Cocycle

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
attribute [local instance] Stacks.SheafOfModules.UnitTransitionCocycle.sectionsProductModule
open Stacks.SheafOfModules
variable {S : Scheme.{u}} (P : Line S)

def Line.powerTransition (n : ℕ) (i j : P.I) (V : S.Opens)
    (hi : V ≤ P.V i) (hj : V ≤ P.V j) : Γ(S,V)ˣ :=
  Units.map (S.presheaf.map (homOfLE (le_inf hj hi)).op).hom.toMonoidHom ((P.u j i)^n)

private theorem germLineTransition (n : ℕ) (i j : P.I) (V : S.Opens)
    (hi : V ≤ P.V i) (hj : V ≤ P.V j) (x : S) (hx : x ∈ V) :
    S.presheaf.germ V x hx (P.powerTransition n i j V hi hj).val =
      (S.presheaf.germ (P.V j ⊓ P.V i) x ⟨hj hx,hi hx⟩ (P.u j i).val)^n := by
  simp [Line.powerTransition]

private theorem germLineSelf (i : P.I) (x : S) (hx : x ∈ P.V i) :
    S.presheaf.germ (P.V i ⊓ P.V i) x ⟨hx,hx⟩ (P.u i i).val = 1 := by
  let a := S.presheaf.germ (P.V i ⊓ P.V i) x ⟨hx,hx⟩ (P.u i i).val
  have ha : IsUnit a := (P.u i i).isUnit.map (S.presheaf.germ (P.V i ⊓ P.V i) x ⟨hx,hx⟩).hom
  apply ha.mul_left_cancel
  exact (P.cocycle i i x ⟨hx,hx⟩ i hx).trans (mul_one a).symm

private theorem lineTransitionCocycleLaw (n : ℕ) (i j k : P.I) (V : S.Opens)
    (hi : V ≤ P.V i) (hj : V ≤ P.V j) (hk : V ≤ P.V k) :
    P.powerTransition n j k V hj hk * P.powerTransition n i j V hi hj =
      P.powerTransition n i k V hi hk := by
  apply Units.ext
  apply TopCat.Presheaf.section_ext S.sheaf
  intro x hx
  change S.presheaf.germ V x hx
      ((P.powerTransition n j k V hj hk).val * (P.powerTransition n i j V hi hj).val) =
    S.presheaf.germ V x hx (P.powerTransition n i k V hi hk).val
  rw [map_mul,germLineTransition,germLineTransition,germLineTransition,← mul_pow]
  exact congrArg (fun t : S.presheaf.stalk x => t^n)
    (P.cocycle k j x ⟨hk hx,hj hx⟩ i (hi hx))

/-- The nth tensor power is the module glued by the nth powers of the
transition functions. The convention reverses indices because the vendor
coordinates multiply when passing from chart i to chart j. -/
def Line.moduleCocycle (n : ℕ) : UnitTransitionCocycle S.toRingedSpace P.V where
  transition := P.powerTransition n
  restrict := by
    intro i j V W hi hj h
    apply Units.ext
    apply TopCat.Presheaf.section_ext S.sheaf
    intro x hx
    change S.presheaf.germ W x hx
        (S.presheaf.map (homOfLE h).op (P.powerTransition n i j V hi hj).val) =
      S.presheaf.germ W x hx (P.powerTransition n i j W (h.trans hi) (h.trans hj)).val
    rw [TopCat.Presheaf.germ_res_apply,germLineTransition,germLineTransition]
  symm := by
    intro i j V hi hj
    have he : P.powerTransition n i j V hi hj * P.powerTransition n j i V hj hi = 1 := by
      rw [lineTransitionCocycleLaw P n j i j V hj hi hj]
      apply Units.ext
      apply TopCat.Presheaf.section_ext S.sheaf
      intro x hx
      change S.presheaf.germ V x hx (P.powerTransition n j j V hj hj).val =
        S.presheaf.germ V x hx 1
      rw [germLineTransition P n j j V hj hj x hx, germLineSelf P j x (hj hx), one_pow, map_one]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact he)
  cocycle := by
    intro i j k V hi hj hk
    exact lineTransitionCocycleLaw P n i j k V hi hj hk

def Line.tensorModule (n : ℕ) : S.Modules := (P.moduleCocycle n).glue

theorem Line.tensorModuleInvertible (n : ℕ) :
    SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property (P.tensorModule n) :=
  (P.moduleCocycle n).isInvertible_glue P.cover.symm.le

/-- Compatible families in the glued sheaf are exactly the families used
in the generation predicate, before imposing the unit condition at a point. -/
theorem Line.memTensorSections (n : ℕ) (O : S.Opens)
    (s : ∀ i, Γ(S,O ⊓ P.V i)) :
    s ∈ (P.moduleCocycle n).sectionsSubmodule O ↔
      ∀ i j x, ∀ hx : x ∈ O, ∀ hi : x ∈ P.V i, ∀ hj : x ∈ P.V j,
        S.presheaf.germ (O ⊓ P.V i) x ⟨hx,hi⟩ (s i) =
        (S.presheaf.germ (P.V i ⊓ P.V j) x ⟨hi,hj⟩ (P.u i j).val)^n *
          S.presheaf.germ (O ⊓ P.V j) x ⟨hx,hj⟩ (s j) := by
  constructor
  · intro h i j x hx hi hj
    let V := (O ⊓ P.V j) ⊓ (O ⊓ P.V i)
    have hy : x ∈ V := ⟨⟨hx,hj⟩,⟨hx,hi⟩⟩
    have he := congrArg (S.presheaf.germ V x hy) (h j i)
    change S.presheaf.germ V x hy
        ((P.powerTransition n j i V (inf_le_left.trans inf_le_right)
          (inf_le_right.trans inf_le_right)).val *
          S.presheaf.map (homOfLE (inf_le_left : V ≤ O ⊓ P.V j)).op (s j)) =
      S.presheaf.germ V x hy
        (S.presheaf.map (homOfLE (inf_le_right : V ≤ O ⊓ P.V i)).op (s i)) at he
    rw [map_mul,germLineTransition,TopCat.Presheaf.germ_res_apply,
      TopCat.Presheaf.germ_res_apply] at he
    exact he.symm
  · intro h i j
    let V := (O ⊓ P.V i) ⊓ (O ⊓ P.V j)
    change (P.powerTransition n i j V (inf_le_left.trans inf_le_right)
          (inf_le_right.trans inf_le_right)).val *
        S.presheaf.map (homOfLE (inf_le_left : V ≤ O ⊓ P.V i)).op (s i) =
      S.presheaf.map (homOfLE (inf_le_right : V ≤ O ⊓ P.V j)).op (s j)
    apply TopCat.Presheaf.section_ext S.sheaf
    intro x hx
    change S.presheaf.germ V x hx _ = S.presheaf.germ V x hx _
    rw [map_mul,germLineTransition,TopCat.Presheaf.germ_res_apply,TopCat.Presheaf.germ_res_apply]
    exact (h j i x hx.1.1 hx.2.2 hx.1.2).symm

set_option backward.isDefEq.respectTransparency false in
/-- Generation on an open means that, at each point, some section of the
glued module has a unit coordinate on a chart through that point. -/
theorem Line.tensorSectionsGenerates (n : ℕ) (O : S.Opens) :
    Generates P (𝟙 S) n O ↔ ∀ x : S, x ∈ O →
      ∃ s : (P.moduleCocycle n).sectionsSubmodule O,
        ∃ j, ∃ h : x ∈ O ⊓ P.V j,
          IsUnit (S.presheaf.germ (O ⊓ P.V j) x h (s.val j)) := by
  constructor
  · intro h x hx
    obtain ⟨s,hs,j,hj,hu⟩ := h x hx
    have he := (P.memTensorSections n O s).mpr (by
      intro i j y hy hi hj
      have h := hs i j y hy hi hj
      erw [Scheme.Hom.stalkMap_id,CommRingCat.id_apply] at h
      exact h)
    exact ⟨⟨s,he⟩,j,hj,hu⟩
  · intro h x hx
    obtain ⟨s,j,hj,hu⟩ := h x hx
    have he := (P.memTensorSections n O s.val).mp s.property
    refine ⟨s.val,?_,j,hj,hu⟩
    intro i l y hy hi hl
    erw [Scheme.Hom.stalkMap_id,CommRingCat.id_apply]
    exact he i l y hy hi hl

end BCHM.BPF
end
