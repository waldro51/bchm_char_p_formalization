module

public import BCHM.Comparison
import BCHM.Session2.Envelope
public import BCHM.Types.Induction
import BCHM.Induction
import BCHM.Session3.GStepsInductive

/-! Specialize the geometric comparison to the program on the normalized
prime. This module follows the trace lemmas, which are needed to construct
the lower-dimensional program. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n}

/-- Both the terminal modification and the good model are required only
in dimension n, the dimension of the normalized prime. -/
theorem upperOfProgram [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (range : InRange p A.X) (hs : InRange p A.S)
    (ih : Program k n) : Nonempty (Envelope A) := by
  exact Graphs.SystemGap.envelope_of_program hp A range ih

-- @proof cmp:upper | 3212 | frontier
/-- A strict good model of a small perturbation on the terminalization gives
a real ample candidate bounding all the normalized free parts from above. -/
theorem upperEnvelope [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : InRange p A.X) : Nonempty (Envelope A) := by
  have h := range.2
  rw [A.K.dim] at h
  have hn : n + 1 < p := by exact_mod_cast h
  have hr : max 5 n < p := max_lt range.1 (by omega)
  have hs : InRange p A.S := ⟨range.1,by rw [A.R.dim]; exact Nat.cast_lt.mpr (by omega)⟩
  exact upperOfProgram hp A range hs (byDimension p n hp hr k n le_rfl)

-- @supports cmp:comparison
-- @proof cmp:shiftedBounds | 3705 | hard
/-- On the sharp target each shift has its graph transform. Every lowered
boundary has effective klt transform and bounds all shifted fractional parts. -/
theorem shiftedBounds [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T) (J : Shift A) :
    ∃ G, Shifted T J.J J.θ G ∧ (0 ≤ J.J → 0 ≤ G) ∧
    ∀ B c, TestBoundary A B c → ∃ Λ, ComparedBoundary T B c Λ ∧ KltPair T.K.K Λ ∧
      ∀ m : ℤ, FractionBound (m • T.H + G) Λ := by
  obtain ⟨M⟩ := upperEnvelope hp A hn hd
  exact shiftedBoundsOfEnvelope hp hd hn T ht J M

-- @supports cmp:conductorResidue
-- @proof cmp:localGenerator | 3736 | research
/-- At a prime or splitting point every local generator is captured by a
Cartier twist of an ideal. After high divisible twists all its sections come
from the original system in the fixed residue class. -/
theorem localGenerator [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T)
    (J : Shift A) (G : Divisor T.T) (hg : Shifted T J.J J.θ G)
    (d : ℕ) (hd' : 0 < d) (hc : Cartier (d • T.H)) (r : ℤ)
    (x : T.T.S) (hx : GoodPoint p T x) (s : T.T.F) (hs : Local (r • T.H + G) x s) :
    ∃ (I : T.T.S.IdealSheafData) (C : Divisor T.T), Cartier C ∧ ProductAt I C x s ∧
      (∀ y f, ProductAt I C y f → Local (r • T.H + G) y f) ∧
      ∃ N : ℕ, ∀ m ≥ N,
        IdealSections I ((m*d) • T.H + C) ⊆ Restricted T J.J (r + ((m*d : ℕ) : ℤ)) := by
  obtain ⟨M⟩ := upperEnvelope hp A hn hd
  exact localGeneratorOfEnvelope hp hd hn T ht J G hg d hd' hc r x hx s hs M

-- @supports cmp:comparison
-- @proof cmp:conductorResidue | 3757 | hard
/-- A finite sum of the local tests, vanishing for its kernel, and the
annihilator of the quotient give one conductor for each fixed residue class. -/
theorem conductorResidue [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : InRange p A.X) (hn : 2 ≤ n) (T : Target A) (ht : SharpTarget T)
    (J : Shift A) (G : Divisor T.T) (hg : Shifted T J.J J.θ G)
    (d : ℕ) (hd' : 0 < d) (hc : Cartier (d • T.H)) (r : ℤ) :
    ∃ (I : T.T.S.IdealSheafData) (N : ℕ), ConductorAway p T I ∧ ∀ m ≥ N,
      let l := r + ((m*d : ℕ) : ℤ)
      IdealSections I (l • T.H + G) ⊆ Restricted T J.J l := by
  obtain ⟨M⟩ := upperEnvelope hp A hn hd
  exact conductorResidueOfEnvelope hp hd hn T ht J G hg d hd' hc r M

-- @proof cmp:comparison | 3158 | frontier
/-- For a small contraction with klt normalized adjunction and negative weight,
there is a polarized birational model of the normalized image. Its effective graph
error controls every shift. Lowering the boundary preserves the fractional bounds,
and one codimension-two ideal gives uniform lower inclusion for every integral
combination of finitely many shifts. Upper inclusion holds in all degrees. -/
theorem simultaneousComparison [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (A : Setup k n) (hd : 2 ≤ n) (range : InRange p A.X) :
    ∃ T : Target A, FullComparison p T := by
  obtain ⟨M⟩ := upperEnvelope hp A hd range
  exact simultaneousComparisonOfEnvelope hp A hd range M

end BCHM.Comparison
end
