module

public import BCHM.Session3.GMainFloorLemmas
import BCHM.Session3.GStepsFloor
import BCHM.Session4.ExDimension

/-! Generation uses the program strictly below the dimension of the ambient
variety. The presence of a prime rules out dimension zero. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
-- @supports pre:floorSupport pre:descent pre:givenDescent
-- @proof pre:generateFloor | 5809 | research
/-- A nef rational support becoming ample after subtracting a little
of the floor is semiample by generation on the normalized floor and
descent from the thickening. -/
theorem generateFloor (hp : p.Prime) (hd : InRange p X) (hx : QFactorial X)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B L : Divisor X)
    (h : Dlt K B) (S : Prime X) (hs : B S = 1) (hc : QCartier L) (hn : Nef π L)
    (ha : Ample π (L-(K+B))) (ε : ℚ) (he : 0 < ε)
    (hf : Ample π (L-(ε:ℝ) • S.divisor)) : SemiampleQ π L := by
  obtain ⟨n,hX⟩ := Session4.dimensionNatural X
  have hpos : 0 < n := by
    have hdim := Order.coheight_le_krullDim S.val
    rw [S.property,← Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := X.S))] at hdim
    change (1 : WithBot ℕ∞) ≤ topologicalKrullDim X.S at hdim
    rw [hX] at hdim
    exact Nat.succ_le_iff.mp (by exact_mod_cast hdim)
  exact generateFloorOfThrough hp hd hx hX (previous_program hp hd hX hpos)
    π hπ K B L h S hs hc hn ha ε he hf

end BCHM.Graphs
end
