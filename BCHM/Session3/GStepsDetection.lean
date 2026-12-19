module

public import BCHM.Session3.GStepsEuler
import BCHM.Session3.GMainCartier

/-! # Simultaneous Frobenius detection in every homogeneous chart -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.Graphs.Canonical
open Foundations.Projection Comparison.Frobenius

variable {k L E : Type u} [Field k] [Field L] [Field E] [Algebra k L] [Algebra L E]
    [PerfectField k] [Algebra.EssFiniteType k L] {r s p : ℕ} [Fact p.Prime]
    [CharP k p] [CharP L p] [CharP E p] {b : Fin r → L} {t : Fin (s+2) → E}

theorem polynomial_detection (hb : PBasis k b p) (ha : ∀ i, t i ≠ 0)
    (hi : ∀ i, AlgebraicIndependent L (coordinate t i)) (j : Fin p) (hj : j.val+1 = p) :
    letI : Algebra k (LaurentField L t) :=
      ((algebraMap L (LaurentField L t)).comp (algebraMap k L)).toAlgebra
    ∃ x : Fin (r+(s+1)) → LaurentField L t, PBasis k x p ∧
      ∃ A : LaurentField L t →+ LaurentField L t,
        (∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j)) ∧
        ∃ d : LaurentField L t, d ≠ 0 ∧ ∀ i (z : LaurentField L t),
          z.val / Laurent t (twist i) ∈ polynomial L t i ↔
          ∀ u : LaurentField L t, u.val ∈ polynomial L t i →
            (A (d*u*z)).val / (d.val * Laurent t (twist i)) ∈ polynomial L t i := by
  letI : Algebra k (LaurentField L t) :=
    ((algebraMap L (LaurentField L t)).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L (LaurentField L t) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx (i) := chart_basis hb ha i (hi i)
  obtain ⟨A,hA,rule⟩ := operator (hx 0) j
  let d := (volume L t 0)⁻¹
  refine ⟨combined b ha 0,hx 0,A,hA,d,inv_ne_zero (volume_ne L ha 0),fun i z => ?_⟩
  let q := volume L t i
  have hq : q ≠ 0 := volume_ne L ha i
  have htop := rescaled_top hj (top_of_evaluate hA) rule i
  have he := detects (hx i) hb (combined_left b ha i) hj htop (rescaled_rule rule _)
    (z / q)
  have hr (u : LaurentField L t) :
      rescaled A ((volume L t 0)⁻¹ * volume L t i) (u * (z/q)) = A (d*u*z) / (d*q) := by
    change A (d*q*(u*(z/q))) / (d*q) = _
    rw [show d*q*(u*(z/q)) = d*u*z by field_simp]
  simp only [← chart_ring b ha i,hr] at he
  exact he

end BCHM.Graphs.Canonical
end
