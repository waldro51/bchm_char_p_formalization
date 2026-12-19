module
public import BCHM.Session3.GMainFloorLemmas
import BCHM.Session3.GenericAll
import BCHM.Session3.GMainDownstream
import BCHM.Graphs

/-! Unmarked transition over a smooth base, with the dimension bound
for the comparisons obtained from the smaller-dimensional program. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]
    {X W U : Variety k}

include alg ch in
-- @supports spread:main
-- @proof spread:unmarkedFailure | 8296 | research
/-- At a generic failure, making the unmarked transition after affine
shrinking removes the fractional boundary and yields a localized
complement algebra that is not finitely generated. -/
theorem unmarkedFailure (hp : p.Prime) (hd : InRange p X)
    (a : Modification X W) (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hs : Regular U) (hdom : DenseRange f)
    (n b : ℕ) (hn : topologicalKrullDim X.S = n) (hb : topologicalKrullDim U.S = b)
    (hi : LargerBases k n b) (he : (GenericFailures a K (S.divisor+B) f).Nonempty) :
    ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b := by
  have h3 : 3 ≤ n := by exact_mod_cast (h.dim_three.trans_eq hn)
  have ih := previous_program hp hd hn (by omega)
  have cmp : Comparisons k p n := comparisons_with_lower hp (fun _ => ih)
  exact (Generic.reduction hp h3 cmp).generic hp hd a S K B h f hf hs hn hb hi he

end BCHM.Graphs
end
