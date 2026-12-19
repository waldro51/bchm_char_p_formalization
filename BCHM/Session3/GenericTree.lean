module

public import BCHM.Session3.GenericTypes
public import BCHM.Session3.GStepsMarkedTree

/-!
# The subtree over a prime of the complement

The predicate L records compatibility with the prime. The step used
by the threshold argument will preserve that compatibility, so there is no
choice of a new closed centre between steps.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic.Tree
variable {k : Type u} [Field k] {T : Variety k} {X Y Z : Chart T}

def Live (L : Chart T → Prop) (Z : Chart T) : Prop := Z.Failed ∧ L Z

def Reach (L : Chart T → Prop) (Z X : Chart T) : Prop := Descendant Z X ∧ Live L X

def top (L : Chart T → Prop) (Z : Chart T) (B : (T.F → ℝ) → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ X, Reach L Z X ∧ s = threshold X B}

variable {L : Chart T → Prop}

theorem Live.refl (h : Live L X) : Reach L X X := ⟨.refl,h⟩

theorem Reach.trans (h : Reach L X Y) (h' : Reach L Y Z) : Reach L X Z :=
  ⟨h.1.trans h'.1,h'.2⟩

theorem Reach.step (h : Reach L X Y) (he : Transition Y Z) (hz : Live L Z) : Reach L X Z :=
  ⟨h.1.tail ⟨he,hz.1⟩,hz⟩

/-- The pole module is computed on the whole affine chart and does not
depend on the marked point. -/
theorem pole_generators (Z : Chart T)
    (restore : Z.A = {f ∈ Z.C | 0 ≤ Z.v f} ∧ ∃ f ∈ Z.C, Z.v f = -1) (n : ℕ) :
    ∃ F : Finset T.F, (F : Set T.F) ⊆ Z.C ∧ ∀ Y : Chart T, Z.A ⊆ Y.A →
      (F : Set T.F) ⊆ Y.A → ∀ f ∈ Z.C, -(n:ℝ) ≤ Z.v f → f ∈ Y.A := by
  obtain ⟨F,hF,h⟩ := MarkedTree.pole_generators_of_restore Z.base restore n
  exact ⟨F,hF,fun Y => h Y.base⟩

end BCHM.Graphs.Generic.Tree
end
