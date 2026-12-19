module

public import BCHM.Session4.StageBranchComparison

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y T R : Scheme.{u}}
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem Line.pullComposition (P : Line X) (f : Y ⟶ X) (g : T ⟶ Y) :
    (P.pull f).pull g = P.pull (g ≫ f) := by
  have he : ((P.pull f).pull g).u = (P.pull (g ≫ f)).u := by
    funext i j
    apply Units.ext
    change g.app _ (f.app _ (P.u i j).val) = (g ≫ f).app _ (P.u i j).val
    rw [Scheme.Hom.comp_app,CommRingCat.comp_apply]
    rfl
  unfold Line.pull at *
  congr 1

def Line.CommonFrame (P Q : Line X) : Prop :=
  ∃ (C : BranchComparison P Q) (E : BranchComparison Q P),
    ∀ j l y hj hl, C.ratio j l y hj hl * E.ratio l j y hl hj = 1

namespace BranchComparison
variable {P Q : Line X}

def pull (C : BranchComparison P Q) (f : R ⟶ X) : BranchComparison (P.pull f) (Q.pull f) where
  q j l := Units.map (f.app (Q.V j ⊓ P.V l)).hom.toMonoidHom (C.q j l)
  source j i l y hj hi hl := by
    have h := congrArg (f.stalkMap y) (C.source j i l _ hj hi hl)
    rw [map_mul,Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply,
      Scheme.Hom.germ_stalkMap_apply] at h
    exact h
  target j l i y hj hl hi := by
    have h := congrArg (f.stalkMap y) (C.target j l i _ hj hl hi)
    rw [map_mul,Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply,
      Scheme.Hom.germ_stalkMap_apply] at h
    exact h

end BranchComparison

theorem Line.CommonFrame.pull {P Q : Line X} (h : P.CommonFrame Q) (f : R ⟶ X) :
    (P.pull f).CommonFrame (Q.pull f) := by
  obtain ⟨C,E,hCE⟩ := h
  refine ⟨C.pull f,E.pull f,fun j l y hj hl => ?_⟩
  have he := congrArg (f.stalkMap y) (hCE j l (f y) hj hl)
  unfold BranchComparison.ratio at he
  rw [map_mul,map_one,Scheme.Hom.germ_stalkMap_apply,Scheme.Hom.germ_stalkMap_apply] at he
  exact he

theorem Line.CommonFrame.square {P : Line X} {Q : Line Y} {i : R ⟶ X} {g : R ⟶ Y}
    (h : (P.pull i).CommonFrame (Q.pull g)) {X' Y' : Scheme.{u}}
    {x : X' ⟶ X} {y : Y' ⟶ Y} {i' : T ⟶ X'} {g' : T ⟶ Y'}
    (v : T ⟶ R) (hi : v ≫ i = i' ≫ x) (hg : v ≫ g = g' ≫ y) :
    ((P.pull x).pull i').CommonFrame ((Q.pull y).pull g') := by
  rw [Line.pullComposition,Line.pullComposition,← hi,← hg,
    ← Line.pullComposition,← Line.pullComposition]
  exact h.pull v

end BCHM.BPF
end
