module

public import BCHM.Types.Induction
import BCHM.Divisors

/-! The rational lc modification used by the coefficient and system
arguments. Its upper dimension bound is that of the system being
tested. At a prime-floor step this bound is strictly below the
dimension of the ambient variety. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.Bounded

/-- Restrict the simultaneous induction hypothesis without changing fields. -/
theorem upTo {p m n : ℕ} (pr : Through.{u} p m) (h : n ≤ m) : Through.{u} p n :=
  fun k _ _ _ j hj => pr k j (hj.trans h)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {p d : ℕ} [CharP k p]

/-- The exact low-place extraction used to follow a vertical prime or a
computing place. The pushforward of the boundary follows by subtraction. -/
theorem markedExtraction (pr : Through.{u} p d) (hd : topologicalKrullDim X.S ≤ d)
    (K B : Divisor X) (h : KltPair K B) (F : Finset (Place X))
    (hlow : ∀ v ∈ F, LowPlace K B v) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
      QFactorial Y ∧ KltPair L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      PullsTo a (K+B) (L+G) ∧ Extracts a F := by
  obtain ⟨n,hn,_⟩ := h.1.2.1
  have hnd : n ≤ d := Nat.cast_le.mp (hn.symm.trans_le hd)
  obtain ⟨Y,a,L,G,hf,hg,hl,ha,he⟩ := (pr k n hnd).extract hn K B h F hlow
  refine ⟨Y,a,L,G,hf,hg,hl,?_,ha,he⟩
  intro P E e
  have hsum := ha.pushesTo h.1.1 hg.1.1 P E e
  rw [Finsupp.add_apply,Finsupp.add_apply,hl P E e] at hsum
  exact add_left_cancel hsum

/-- The boundary on a crepant modification has the given pushforward
by compatibility of the canonical divisors. -/
theorem markedModificationOfThrough (ih : Through.{u} p d)
    (hd : topologicalKrullDim X.S ≤ d)
    {K B : Divisor X} (h : LC K B) (hb : RationalDiv B) (hq : QCartier (K+B)) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
      QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      (∀ E, Exceptional a E → G E = 1) ∧ PullsTo a (K+B) (L+G) := by
  obtain ⟨n,hn,_⟩ := h.2.1.2.1
  have hnd : n ≤ d := Nat.cast_le.mp (hn.symm.trans_le hd)
  obtain ⟨Y,a,L,G,hf,hg,hl,ha,he⟩ := (ih k n hnd).modify hn K B h hb hq
  refine ⟨Y,a,L,G,hf,hg,hl,?_,he,ha⟩
  intro P E e
  have hsum := ha.pushesTo h.2.1.1 hg.1.2.1.1 P E e
  rw [Finsupp.add_apply,Finsupp.add_apply,hl P E e] at hsum
  exact add_left_cancel hsum

end BCHM.Bounded
end
