module

public import BCHM.Types.Induction
public import BCHM.Types.Graphs

/-!
An ambient dimension for the simultaneous induction. A prime-floor
flip is available up to this dimension, whereas the full program may
only be used in strictly smaller dimensions. At dimension zero the
lower-program field requires no input.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM

/-- The prime-floor assertion over the point, in a single dimension. -/
def Session4.PrimeFloorAt (k : Type u) [Field k] (p n : ℕ) : Prop :=
  ∀ {T Z : Variety k}, InRange p T → topologicalKrullDim T.S = n →
    ∀ (a : Modification T Z) (S : Prime T) (L G : Divisor T),
      Graphs.NegativeFloor a L S G → FlipExists a L (S.divisor+G)

/-- The common scope of the intermediate geometric results in one
step of the induction, simultaneously for all ground fields. -/
class InductionBound (p : ℕ) where
  maxDim : ℕ
  range : max 5 maxDim < p
  lower : ∀ d : ℕ, 0 < d → d ≤ maxDim → Through.{u} p (d-1)
  prime : ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
    ∀ d ≤ maxDim, Session4.PrimeFloorAt k p d

variable {k : Type u} [Field k] {X Y : Variety k} {p n : ℕ}

/-- The characteristic inequalities with the ambient induction bound. -/
def InScope (p : ℕ) [s : InductionBound.{u} p] (X : Variety k) : Prop :=
  5 < p ∧ topologicalKrullDim X.S < ((s.maxDim+1 : ℕ) : WithBot ℕ∞)

variable [s : InductionBound.{u} p]

theorem InScope.inRange (h : InScope p X) : InRange p X := by
  have hle : s.maxDim+1 ≤ p := (max_lt_iff.mp s.range).2
  exact ⟨h.1, h.2.trans_le (by exact_mod_cast hle)⟩

instance : Coe (InScope p X) (InRange p X) := ⟨InScope.inRange⟩

theorem InScope.of_dim (hd : topologicalKrullDim X.S = n) (hle : n ≤ s.maxDim) :
    InScope p X := by
  refine ⟨(max_lt_iff.mp s.range).1, ?_⟩
  rw [hd]
  exact_mod_cast Nat.lt_succ_of_le hle

theorem InScope.dim_le (h : InScope p X) (hd : topologicalKrullDim X.S = n) :
    n ≤ s.maxDim := by
  have hlt := h.2
  rw [hd] at hlt
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt : n < s.maxDim + 1)

theorem InScope.of_le (h : InScope p X) (he : topologicalKrullDim Y.S ≤ topologicalKrullDim X.S) :
    InScope p Y := ⟨h.1, he.trans_lt h.2⟩

theorem InScope.of_inRange (hr : InRange p X) (h : s.maxDim = p-1) : InScope p X := by
  have hp : 1 ≤ p := by have := hr.1; omega
  exact ⟨hr.1, by rw [h,Nat.sub_add_cancel hp]; exact hr.2⟩

/-- A floor prime forces a positive ambient dimension, hence the
lower program can be invoked without a special base case. -/
theorem Session4.posDimOfPrime (hd : topologicalKrullDim X.S = n) (P : Prime X) : 0 < n := by
  by_contra! h
  have hz : Order.krullDim X.S = 0 := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.S))]
    simpa [topologicalKrullDim,Nat.eq_zero_of_le_zero h] using hd
  have hh := Order.coheight_le_krullDim P.val
  rw [hz,P.property] at hh
  exact (by norm_num : ¬ (↑(1 : ℕ∞) : WithBot ℕ∞) ≤ 0) hh

end BCHM
end
