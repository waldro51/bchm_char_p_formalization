module

public import BCHM.Session3.GStepsHorizontalCut
import BCHM.Session4.DirShiftBase

/-!
# Coherence of the cut models and stabilization in codimension one

The outgoing cuts are normalized before shrinking. This allows use of
their actual (projective) diagrams to rule out extraction, including
along a prime subsequently lost on restriction.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session3 Session4 Directed
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
    {U W : Variety k} {f : W.S ⟶ U.S} {D : OpenSteps f} {z : U.S}
    {R : ∀ i, Prime (D.S i).stage.X} {i : ℕ}
    {B : ∀ i, OpenReplacement (D.S i).stage (R i)}

structure Passage {i : ℕ} (u : OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1)))
    (X : Model (B i)) (Z : Model (B (i+1))) where
  Y : Model u.out
  wall : Across (D.w i) X Y
  smaller : Restriction u.j Y Z

theorem passage_exists (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (h : D.PrimeTrack z R) (u : OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1)))
    (X : Model (B i)) : ∃ Z : Model (B (i+1)), Nonempty (Passage (B := B) u X Z) := by
  have := u.isOpen
  let w := D.w i
  have ht : InRange p (D.R i).X :=
    ⟨hd.1,((dimensionOfModification w.g).trans
      (dimensionOfModification w.f).symm).trans_le (D.dimension_le i) |>.trans_lt hd.2⟩
  obtain ⟨Y,⟨a⟩⟩ := across hp w (D.pos i) ht (h.linked i).2.1 u.common u.boundary X
  have hj : u.j ≫ (D.R i).X.toSpec = (D.S (i+1)).stage.X.toSpec := by
    rw [← (D.R i).proj.2,← (D.S i).overK,← Category.assoc (D.R i).π,
      ← Category.assoc,u.square,Category.assoc,(D.S (i+1)).overK,(D.S (i+1)).stage.proj.2]
  have hnext : InRange p (D.S (i+1)).stage.X := ⟨hd.1,(D.dimension_le _).trans_lt hd.2⟩
  obtain ⟨Z,⟨b⟩⟩ := next_cut (C := B (i+1)) hp hnext u.j hj Y
    u.openCanonical u.openBoundary u.openScale
  exact ⟨Z,⟨⟨Y,a,b⟩⟩⟩

variable (B) (u : ∀ i, OpenSteps.SingleStep (z := z) D R i (B i) (B (i+1)))

theorem path_exists (hp : p.Prime) (hd : InRange p (D.S 0).stage.X)
    (h : D.PrimeTrack z R) (hz : (D.S 0).stage.C (R 0) = 0) :
    ∃ X : ∀ i, Model (B i), ∀ i, Nonempty (Passage (B := B) (u i) (X i) (X (i+1))) := by
  obtain ⟨N,_⟩ := normalizeFloor (R 0)
  obtain ⟨S⟩ := scaled_exists hp hd (B 0) N hz
  let next (i : ℕ) (X : Model (B i)) :=
    (passage_exists (B := B) hp hd h (u i) X).choose
  let X := Nat.rec (motive := fun i => Model (B i)) ⟨N,S⟩ next
  exact ⟨X,fun i => (passage_exists (B := B) hp hd h (u i) (X i)).choose_spec⟩

variable (X : ∀ i, Model (B i))
    (w : ∀ i, Passage (B := B) (u i) (X i) (X (i+1)))

theorem outgoing_wf (hp : p.Prime) (hd : InRange p (D.S 0).stage.X) :
    {b | ∃ i, ∃ Q : Prime (w i).Y.pair.X, (w i).Y.pair.B Q = b}.IsWF := by
  apply (coefficients_wf (range_finite (B 0).B)
    (by rintro _ ⟨P,rfl⟩; exact (B 0).pair.1.1 P)).mono
  rintro _ ⟨i,Q,rfl⟩
  have ht : InRange p (D.R i).X :=
    ⟨hd.1,((dimensionOfModification (D.w i).g).trans
      (dimensionOfModification (D.w i).f).symm).trans_lt ((D.dimension_le _).trans_lt hd.2)⟩
  refine (w i).Y.X.toCut.bound hp ht ?_ Q
  rintro _ ⟨P,rfl⟩
  apply initial B (fun j => ⟨u j⟩) i
  exact ⟨_,((u i).boundary _ (preceding (D.w i) P) P rfl (overPrime_eq (D.w i) P)).symm⟩

theorem no_rise_on_opens (hp : p.Prime) (hd : InRange p (D.S 0).stage.X) :
    ∀ᶠ i in atTop, ∀ E : Prime (w i).wall.g.W,
      Order.coheight ((w i).wall.g.b.f E.val) = 1 → (w i).wall.g.N E = (w i).wall.g.M E :=
  eventually_equal_open hp (fun i => (X i).pair) (fun i => (w i).Y.pair)
    (fun i => (w i).wall.g) (fun i => (w i).smaller.h) (outgoing_wf B u X w hp hd)

end BCHM.Graphs.Cuts
end
