module

public import BCHM.Session1.DegreeForm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-dimensional continuity on real Cartier presentations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Top
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {n : ℕ} {D H : Divisor X}

variable {I : (Fin n → Divisor X) → ℝ}

lemma slot_sum (hi : Degree.LinearSlots I) (A : Fin n → Divisor X)
    (ha : ∀ i, RCartier (A i)) (i : Fin n) (hh : RCartier H)
    {r : ℕ} (B : Fin r → Divisor X) (hb : ∀ j, RCartier (B j))
    (c : Fin r → ℝ) (s : Finset (Fin r)) :
    I (Function.update A i (H + ∑ j ∈ s, c j • B j)) =
      I (Function.update A i H) + ∑ j ∈ s, c j * I (Function.update A i (B j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hs ih =>
    rw [Finset.sum_insert hs,Finset.sum_insert hs,add_comm (c a • B a),← add_assoc,
      hi A i _ _ _ ha (realAdd hh (realSum _ _ fun j => realSmul (hb j) _)) (hb a),ih]
    ring

theorem sum_tendsto (hi : Degree.LinearSlots I) (hh : RCartier H)
    {r : ℕ} (B : Fin r → Divisor X) (hb : ∀ j, RCartier (B j))
    (c : Fin r → ℝ) (a : ℕ → Fin r → ℝ) (ht : ∀ i, Tendsto (fun m => a m i) atTop (𝓝 (c i))) :
    Tendsto (fun m => I (fun _ => H + ∑ j, a m j • B j)) atTop
      (𝓝 (I (fun _ => H + ∑ j, c j • B j))) := by
  let g := fun (s : Finset (Fin n)) (A : Fin n → Divisor X) (x : Fin r → ℝ) (i : Fin n) =>
    if i ∈ s then H + ∑ j, x j • B j else A i
  have aux (s : Finset (Fin n)) (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) :
      Tendsto (fun m => I (g s A (a m))) atTop (𝓝 (I (g s A c))) := by
    induction s using Finset.induction_on generalizing A with
    | empty => simp only [g,Finset.notMem_empty,ite_false]; exact tendsto_const_nhds
    | @insert i s hs ih =>
      have hr (D : Divisor X) (hd : RCartier D) (j : Fin n) :
          RCartier (Function.update A i D j) := by
        by_cases hj : j = i
        · simpa [hj]
        simpa [hj] using ha j
      have he (x : Fin r → ℝ) : I (g (insert i s) A x) =
          I (g s (Function.update A i H) x) + ∑ j, x j * I (g s (Function.update A i (B j)) x) := by
        have he (D : Divisor X) : g s (Function.update A i D) x =
            Function.update (g s A x) i D := by
          funext j
          by_cases hj : j = i
          · simp [hj,g,hs]
          simp [hj,g]
        have he' : g (insert i s) A x =
            Function.update (g s A x) i (H + ∑ j, x j • B j) := by
          funext j
          by_cases hj : j = i
          · simp [hj,g]
          simp [hj,g]
        simp only [he',he]
        apply slot_sum hi _ _ _ hh _ hb
        intro j
        unfold g
        split
        · exact realAdd hh (realSum _ _ fun j => realSmul (hb j) _)
        · exact ha _
      simp_rw [he]
      exact (ih _ (hr _ hh)).add (tendsto_finsetSum _ (fun j _ =>
        (ht j).mul (ih _ (hr _ (hb j)))))
  simpa only [g,Finset.mem_univ,ite_true] using aux Finset.univ (fun _ => H) (fun _ => hh)

end BCHM.Session1.Top
end
