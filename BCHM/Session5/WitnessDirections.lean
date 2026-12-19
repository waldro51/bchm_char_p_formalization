module

public import BCHM.Session5.WitnessData
import BCHM.Session5.DesProper
import BCHM.Session5.DesPullback
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Uniform control of the coefficients after taking an arbitrary finite
weighted sum. The number of terms and the sum of the weights can vary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1
variable {k : Type u} [Field k] {X U Z V Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

variable {D}
namespace Series
variable (J : D.Series)

def term (j : ℕ) := J.approx j + J.t j • J.G + J.t j • J.H

theorem directions :
    ∃ (n : ℕ) (R : Fin n → Divisor D.W) (c : ℕ → Fin n → ℝ) (C : ℝ),
      0 < C ∧ (∀ i j, |c i j| ≤ C * J.t i) ∧
      ∀ i, ProperRestriction D.g (J.term i) (D.N + ∑ j, c i j • R j) := by
  obtain ⟨_,n,F,z,hF,hz,ht⟩ := J.near
  choose K hK using fun j => (ht j).abs.bddAbove_range
  let C := 1 + ∑ j, |K j|
  have hc : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hb (i j) : |z i j| ≤ C * J.t i := by
    have h : |z i j / J.t i| ≤ K j := hK j ⟨i,rfl⟩
    rw [abs_div,abs_of_pos (J.pos i)] at h
    apply (div_le_iff₀ (J.pos i)).mp
    exact h.trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |K j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)))
  have hs := D.contraction.2.2.1
  have hn := D.contraction.2.1
  choose A _ hA using fun j => properExists hs hn (realCartier (hF j))
  obtain ⟨G,_,hG⟩ := properExists hs hn (realCartier J.cartierG)
  obtain ⟨H,_,hH⟩ := properExists hs hn (realCartier J.ampleH.1)
  refine ⟨n+1,Fin.cons (G+H) A,fun i => Fin.cons (J.t i) (z i),C,
    one_pos.trans_le hc,fun i j => ?_,fun i => ?_⟩
  · cases j using Fin.cases with
    | zero => simpa [abs_of_pos (J.pos i)] using
        (le_mul_of_one_le_left (J.pos i).le hc)
    | succ j => simpa using hb i j
  · simp only [term,hz i,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,smul_add]
    rw [show D.N + (J.t i • G + J.t i • H + ∑ j, z i j • A j) =
      D.N + (∑ j, z i j • A j) + J.t i • G + J.t i • H by abel]
    exact properLinear (properLinear (properAdd D.pull (properSum hA (z i) Finset.univ))
      hG _) hH _

theorem weighted {n : ℕ} {R : Fin n → Divisor D.W} {c : ℕ → Fin n → ℝ} {C : ℝ}
    (hb : ∀ i j, |c i j| ≤ C * J.t i)
    (ht : ∀ i, ProperRestriction D.g (J.term i) (D.N + ∑ j, c i j • R j))
    {δ η : ℝ} (he : 0 < η) (he' : η < δ)
    {s : ℕ} (i : Fin s → ℕ) (m : Fin s → ℝ) (hm : ∀ l, 0 < m l)
    (hcost : (∑ l, m l * J.t (i l)) * C < δ) :
    ∃ (B : Fin s → Divisor D.W) (r : Fin (n+1) → ℝ),
      (∀ l, ProperRestriction D.g (J.term (i l)) (B l)) ∧ (∀ j, |r j| < δ) ∧
      (∑ l, m l • B l) + η • J.A = (∑ l, m l) • D.N +
        ∑ j, r j • (Fin.cons J.A R : Fin (n+1) → Divisor D.W) j := by
  let r (j : Fin n) := ∑ l, m l * c (i l) j
  have hr (j : Fin n) : |r j| < δ := by
    apply lt_of_le_of_lt _ hcost
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul,abs_of_pos (hm l),mul_assoc,mul_comm (J.t _)]
    exact mul_le_mul_of_nonneg_left (hb _ j) (hm l).le
  refine ⟨fun l => D.N + ∑ j, c (i l) j • R j,Fin.cons η r,
    fun l => ht (i l),fun j => ?_,?_⟩
  · cases j using Fin.cases with
    | zero => simpa [abs_of_pos he] using he'
    | succ j => simpa using hr j
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,smul_add,Finset.smul_sum,smul_smul,
      Finset.sum_add_distrib,← Finset.sum_smul,r]
    rw [Finset.sum_comm (f := fun l j => (m l * c (i l) j) • R j)]
    simp only [Finset.sum_smul]
    abel

end Series

end BCHM.NV.FreeLimit
end
