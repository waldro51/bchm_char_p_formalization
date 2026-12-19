module

public import BCHM.Valuations
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Directed

variable {k : Type u} [Field k] {X Y : Variety k} {p n m : ℕ}

/-- The expression of a field element in a Frobenius basis gives a bijection
which is additive and carries scalar multiplication to the pth power action. -/
private def expansion (b : Graphs.Projections X p n) : (Fin (p^n) → X.F) ≃ X.F where
  toFun z := ∑ i, b.basis i * z i ^ p
  invFun f i := b.coord i f
  left_inv z := funext (b.unique _ z rfl)
  right_inv f := (b.expansion f).symm

private theorem expansion_add [CharP X.F p] [Fact p.Prime]
    (b : Graphs.Projections X p n) (x y : Fin (p^n) → X.F) :
    expansion b (x+y) = expansion b x + expansion b y := by
  simp [expansion, add_pow_char, mul_add, Finset.sum_add_distrib]

private theorem expansion_smul (b : Graphs.Projections X p n)
    (c : X.F) (x : Fin (p^n) → X.F) :
    expansion b (c • x) = c ^ p * expansion b x := by
  simp only [expansion, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The rank over the subfield of pth powers is an invariant of the abstract field. -/
private theorem projection_index_eq [CharP X.F p] [CharP Y.F p]
    (hp : p.Prime) (e : X.F ≃+* Y.F) (a : Graphs.Projections X p n)
    (b : Graphs.Projections Y p m) : n = m := by
  have : Fact p.Prime := ⟨hp⟩
  let E := (expansion a).trans (e.toEquiv.trans (expansion b).symm)
  let F := E.trans (Equiv.arrowCongr (Equiv.refl _) e.symm.toEquiv)
  have he (x : Fin (p^n) → X.F) : expansion b (E x) = e (expansion a x) :=
    (expansion b).apply_symm_apply _
  have hadd (x y : Fin (p^n) → X.F) : E (x+y) = E x + E y := by
    apply (expansion b).injective
    rw [he, expansion_add, map_add, expansion_add, he, he]
  have hmul (c : X.F) (x : Fin (p^n) → X.F) : E (c • x) = e c • E x := by
    apply (expansion b).injective
    rw [he, expansion_smul, map_mul, map_pow, expansion_smul, he]
  let L : (Fin (p^n) → X.F) ≃ₗ[X.F] (Fin (p^m) → X.F) :=
    { F with
      map_add' := by
        intro x y
        funext i
        change e.symm (E (x+y) i) = e.symm (E x i) + e.symm (E y i)
        rw [hadd, Pi.add_apply, map_add]
      map_smul' := by
        intro c x
        funext i
        change e.symm (E (c • x) i) = c * e.symm (E x i)
        rw [hmul, Pi.smul_apply, smul_eq_mul, map_mul, e.symm_apply_apply] }
  apply pow_right_injective₀ hp.pos hp.ne_one
  simpa using L.finrank_eq

/-- Comparing the two full Frobenius bases proves dimension invariance without
a choice of open sets or an assumption on the base of a wall. -/
theorem dimension_eq_of_field_equiv [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (e : X.F ≃+* Y.F)
    (hX : ∃ n : ℕ, topologicalKrullDim X.S = n)
    (hY : ∃ m : ℕ, topologicalKrullDim Y.S = m) :
    topologicalKrullDim X.S = topologicalKrullDim Y.S := by
  obtain ⟨n, hn⟩ := hX
  obtain ⟨m, hm⟩ := hY
  obtain ⟨a⟩ := Graphs.fullFrobeniusBasis hp n hn
  obtain ⟨b⟩ := Graphs.fullFrobeniusBasis hp m hm
  letI := X.scalars
  letI := Y.scalars
  have : CharP X.F p := charP_of_injective_ringHom (algebraMap k X.F).injective p
  have : CharP Y.F p := charP_of_injective_ringHom (algebraMap k Y.F).injective p
  rw [hn, hm, projection_index_eq hp e a b]

end BCHM.Directed
end
end
