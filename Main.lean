module

public import BCHM.Definitions
import BCHM.Induction

/-!
# BCHM, Theorem 1.2, in characteristic p > max(5, dim X)

The source is Birkar, Cascini, Hacon and McKernan, *Existence of minimal models for
varieties of log general type*, Theorem 1.2 and §§3.1, 3.6 (arXiv:math/0610203).
We replace the complex ground field by an algebraically closed field of characteristic
p greater than both five and the dimension of the source.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective

universe u

namespace BCHM

/-- Positive-characteristic analogue of BCHM Theorem 1.2.

The alternatives in the last hypothesis are shared by all three conclusions.
The algebra in the last conclusion uses every nonnegative integral degree. -/
theorem theorem_1_2
    {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {X U : Variety k} (π : X.S ⟶ U.S) (hπ : ProjectiveOver π)
    (hdim : max 5 (topologicalKrullDim X.S) < p) (hX : IsNormal X.S)
    (K Δ : Divisor X) (hK : IsCanonical K) (hΔ : 0 ≤ Δ)
    (hCartier : RCartier (K + Δ)) (hklt : Klt K Δ)
    (hbig : (Big π Δ ∧ PseudoEffective π (K + Δ)) ∨ Big π (K + Δ)) :
    (∃ φ : BirationalContraction π, LogTerminalModel φ K Δ) ∧
    (Big π (K + Δ) → ∃ ψ : BirationalContraction π, LogCanonicalModel ψ (K + Δ)) ∧
    (QCartier (K + Δ) → FinitelyGeneratedOver π (K + Δ)) := by
  obtain ⟨n, hn⟩ := dimensionNat X
  obtain ⟨h5, hd⟩ := (rangeIff p X).mp hdim
  rw [hn] at hd
  have hr : max 5 n < p := max_lt h5 (by exact_mod_cast hd)
  exact forgetGood K Δ ((byDimension p n hp hr k n le_rfl).models π hπ hn K Δ
    ⟨⟨hX, hK, hCartier⟩, hΔ, hklt⟩ hbig)

end BCHM

end

end
