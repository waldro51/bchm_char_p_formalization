module

public import BCHM.Basic

/-! Ordinary thresholds allow one extra ambient dimension. When that
dimension is p, a normalized prime still satisfies the strict bound. -/

@[expose] public noncomputable section
open AlgebraicGeometry
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y : Variety k} {p n : ℕ}

/-- The dimension range for the ambient space of an ordinary threshold. -/
def ThroughChar (p : ℕ) (X : Variety k) : Prop :=
  5 < p ∧ topologicalKrullDim X.S < ((p+1 : ℕ) : WithBot ℕ∞)

/-- Some graph data use a natural number solely as a strict upper bound
on the dimension. In that parameter we can use p + 1. The characteristic
of the ground field is still p. -/
theorem ThroughChar.cap (h : ThroughChar p X) : InRange (p+1) X :=
  ⟨Nat.lt_succ_of_lt h.1,h.2⟩

theorem ThroughChar.ofCap (h5 : 5 < p) (h : InRange (p+1) X) : ThroughChar p X :=
  ⟨h5,h.2⟩

theorem ThroughChar.bound (h : ThroughChar p X) (hn : topologicalKrullDim X.S = n) :
    n ≤ p := by
  have hlt := hn.symm.trans_lt h.2
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)

theorem ThroughChar.lower (h : ThroughChar p X) (hn : topologicalKrullDim X.S = n)
    (hy : topologicalKrullDim Y.S < topologicalKrullDim X.S) : InRange p Y := by
  refine ⟨h.1,hy.trans_le ?_⟩
  rw [hn]
  exact Nat.cast_le.mpr (h.bound hn)

end BCHM
end
