module

public import BCHM.Session1.Linear
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Homogeneity and the limit of the diagonal along a ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u
namespace BCHM.Session1.Degree
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ} {D H : Divisor X}

def LinearSlots (I : (Fin n → Divisor X) → ℝ) : Prop :=
  ∀ (A : Fin n → Divisor X) (i : Fin n) (D G : Divisor X) (c : ℝ),
    (∀ j, RCartier (A j)) → RCartier D → RCartier G →
    I (Function.update A i (D+c • G)) =
      I (Function.update A i D) + c * I (Function.update A i G)

variable {I : (Fin n → Divisor X) → ℝ}

theorem LinearSlots.smul (h : LinearSlots I) (A : Fin n → Divisor X)
    (ha : ∀ i, RCartier (A i)) (c : ℝ) :
    I (fun i => c • A i) = c^n * I A := by
  have aux (s : Finset (Fin n)) (B : Fin n → Divisor X) (hb : ∀ i, RCartier (B i)) :
      I (fun i => if i ∈ s then c • B i else B i) = c^s.card * I B := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let C := fun j => if j ∈ s then c • B j else B j
      have he : (fun j => if j ∈ insert i s then c • B j else B j) =
          Function.update C i (0+c • C i) := by
        funext j
        by_cases hj : j = i
        · simp [hj,C,hi]
        simp [C,hj]
      have hr (j) : RCartier (C j) := by
        unfold C
        split
        · exact realSmul (hb _) _
        · exact hb _
      have hz := h C i 0 0 1 hr realZero realZero
      simp only [one_smul,add_zero,one_mul] at hz
      rw [he,h C i _ _ _ hr realZero (hr i),Function.update_eq_self,
        show I (Function.update C i 0) = 0 by linarith,zero_add,
        Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact congrArg (c * ·) ih
  simpa using aux Finset.univ A ha

theorem LinearSlots.ray (h : LinearSlots I) (hd : RCartier D) (hh : RCartier H) :
    Tendsto (fun p : ℕ => I (fun _ => p • D + H) / (p : ℝ)^n)
      atTop (𝓝 (I (fun _ => D))) := by
  let g := fun (s : Finset (Fin n)) (A : Fin n → Divisor X) (t : ℝ) (i : Fin n) =>
    if i ∈ s then D + t • H else A i
  have aux (s : Finset (Fin n)) (A : Fin n → Divisor X) (ha : ∀ i, RCartier (A i)) :
      Tendsto (fun p : ℕ => I (g s A (p : ℝ)⁻¹)) atTop (𝓝 (I (g s A 0))) := by
    induction s using Finset.induction_on generalizing A with
    | empty => simp only [g,Finset.notMem_empty,ite_false]; exact tendsto_const_nhds
    | @insert i s hi ih =>
      have hr (B : Divisor X) (hb : RCartier B) (j : Fin n) :
          RCartier (Function.update A i B j) := by
        by_cases hj : j = i
        · simpa [hj]
        simpa [hj] using ha j
      have he (t : ℝ) : I (g (insert i s) A t) =
          I (g s (Function.update A i D) t) + t * I (g s (Function.update A i H) t) := by
        have he (B : Divisor X) : g s (Function.update A i B) t =
            Function.update (g s A t) i B := by
          funext j
          by_cases hj : j = i
          · simp [hj,g,hi]
          simp [hj,g]
        have he' : g (insert i s) A t = Function.update (g s A t) i (D + t • H) := by
          funext j
          by_cases hj : j = i
          · simp [hj,g]
          simp [hj,g]
        rw [he',he,he]
        apply h _ _ _ _ _ _ hd hh
        intro j
        unfold g
        split
        · exact realAdd hd (realSmul hh _)
        · exact ha _
      simp_rw [he]
      exact (ih _ (hr _ hd)).add ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul
        (ih _ (hr _ hh)))
  have ht := aux Finset.univ (fun _ => D) (fun _ => hd)
  simp only [g,Finset.mem_univ,ite_true,zero_smul,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he := h.smul (fun _ => D + (p : ℝ)⁻¹ • H)
    (fun _ => realAdd hd (realSmul hh _)) p
  simp only [smul_add,smul_smul,mul_inv_cancel₀ hp',one_smul,Nat.cast_smul_eq_nsmul] at he
  rw [he]
  field_simp

end BCHM.Session1.Degree
end
