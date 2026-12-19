module

public import BCHM.Basic
import Mathlib.Tactic.Abel

/-! Linear operations on real sums of twists from the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.RelLinEq
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
variable {D E F G : Divisor X}

@[refl] theorem refl (π : X.S ⟶ U.S) (D : Divisor X) : RelLinEq π D D :=
  ⟨0, 0, 0, fun i => Fin.elim0 i, by simp⟩

theorem smul (h : RelLinEq π D E) (t : ℝ) : RelLinEq π (t • D) (t • E) := by
  obtain ⟨n, c, A, ha, hc⟩ := h
  exact ⟨n, fun i => t * c i, A, ha, by rw [← smul_sub, hc]; simp [Finset.smul_sum, mul_smul]⟩

theorem add (h : RelLinEq π D E) (g : RelLinEq π F G) : RelLinEq π (D+F) (E+G) := by
  obtain ⟨m, c, A, ha, hc⟩ := h
  obtain ⟨n, d, B, hb, hd⟩ := g
  refine ⟨m+n, Fin.append c d, Fin.append A B, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using ha i
    | right i => simpa using hb i
  · rw [Fin.sum_univ_add (a := m) (b := n)]
    simp only [Fin.append_left, Fin.append_right, ← hc, ← hd]
    abel

theorem sub (h : RelLinEq π D E) (g : RelLinEq π F G) : RelLinEq π (D-F) (E-G) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using h.add (g.smul (-1))

theorem congrDiff (h : RelLinEq π D E) (he : F - G = D - E) : RelLinEq π F G := by
  obtain ⟨n, c, A, ha, hc⟩ := h
  exact ⟨n, c, A, ha, he.trans hc⟩

@[symm] theorem symm (h : RelLinEq π D E) : RelLinEq π E D :=
  (h.smul (-1)).congrDiff (by simp only [neg_one_smul]; abel)

theorem trans (h : RelLinEq π D E) (g : RelLinEq π E F) : RelLinEq π D F :=
  (h.add g).congrDiff (by abel)

theorem sum {ι : Type*} (s : Finset ι) {f g : ι → Divisor X}
    (h : ∀ i, RelLinEq π (f i) (g i)) :
    RelLinEq π (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (refl π 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem ofTwist (h : BaseTwist π D) : RelLinEq π D 0 :=
  ⟨1, fun _ => 1, fun _ => D, fun _ => h, by simp⟩

end BCHM.RelLinEq
