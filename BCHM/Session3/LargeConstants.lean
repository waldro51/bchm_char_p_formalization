module
public import BCHM.Types.Graphs
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Push

/-! Finitely generated subrings admit only countably many algebraic
elements in a field. -/
@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Graphs

theorem large_of_uncountable (k : Type u) [Field k] [Uncountable k] :
    LargeConstants k := by
  intro S
  let R := Subring.closure (S : Set k)
  let r := (MvPolynomial.aeval (fun x : S => x.val) : MvPolynomial S ℤ →ₐ[ℤ] k).toRingHom
  have hsub : R ≤ r.range := by
    refine Subring.closure_le.mpr fun x hx => ⟨MvPolynomial.X ⟨x,hx⟩,?_⟩
    exact MvPolynomial.aeval_X _ _
  have : Countable R := ((Set.countable_range r).mono (show (R : Set k) ⊆ _ from hsub)).to_subtype
  have : Countable (Polynomial R) := Polynomial.toFinsupp_injective.countable
  let U (p : Polynomial R) : Set k := (p.map R.subtype).roots.toFinset
  have hc : (⋃ p, U p).Countable := Set.countable_iUnion fun p =>
    (p.map R.subtype).roots.toFinset.countable_toSet
  by_contra h
  apply Set.not_countable_univ (α := k)
  apply hc.mono
  intro x _
  push Not at h
  obtain ⟨p,hp,he⟩ := h x
  have hp' : p.map R.subtype ≠ 0 := fun e =>
    hp (Polynomial.map_injective R.subtype Subtype.val_injective (e.trans (Polynomial.map_zero _).symm))
  apply Set.mem_iUnion.mpr
  refine ⟨p,?_⟩
  change x ∈ (p.map R.subtype).roots.toFinset
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hp',Polynomial.IsRoot,Polynomial.eval_map]
  exact he

end BCHM.Graphs
end
