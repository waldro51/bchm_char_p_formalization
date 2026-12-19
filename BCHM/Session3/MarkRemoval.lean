module
public import BCHM.GraphsSteps
import Mathlib.Logic.Equiv.Fin.Basic

/-! Adding and removing a mark uses only the underlying chart. In particular
it is independent of the chosen centre in a generic fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.MarkChange
variable {k : Type u} [Field k] {T : Variety k} {Z Y : Chart T}

def push (B : Marks Z) (f : T.F) (hf : f ∈ Z.A) (hz : f ≠ 0)
    (e : ℚ) (he : 0 < e) : Marks Z :=
  ⟨B.count+1, Fin.cons f B.f, by
    intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro hf hz
    | succ i => simpa using B.regular i,
    Fin.cons e B.e, by
    intro i
    cases i using Fin.cases with
    | zero => simpa using he.le
    | succ i => simpa using B.effective i⟩

lemma val_push (B : Marks Z) {f : T.F} (hf : f ∈ Z.A) (hz : f ≠ 0)
    {e : ℚ} (he : 0 < e) (v : T.F → ℝ) :
    (push B f hf hz e he).val v = B.val v + e * v f := by
  change (∑ i : Fin (B.count+1), ((Fin.cons e B.e : Fin (B.count+1) → ℚ) i : ℝ)*v ((Fin.cons f B.f : Fin (B.count+1) → T.F) i)) = _
  rw [Fin.sum_univ_succ]
  simp only [Marks.val, Fin.cons_zero, Fin.cons_succ, add_comm]

set_option maxHeartbeats 1200000 in
lemma remove
    (subtract : ∀ {X : Variety k} {K B D : Divisor X},
      QFactorial X → 0 ≤ B → 0 ≤ D → Plt K (B+D) → Plt K B)
    {B : Marks Z} {f : T.F} {hf : f ∈ Z.A} {hz : f ≠ 0}
    {e : ℚ} {he : 0 < e} {I : Finset T.F} {t : ℚ} (ht : 0 < (t : ℝ))
    (h : MarkedPair Y (push B f hf hz e he) I t) : MarkedPair Y B I t := by
  obtain ⟨M,n,g,G,hM,hn,hG,hplt⟩ := h
  change Fin (B.count + 1) → Divisor Y.Y at M
  change ∀ i : Fin (B.count+1), Residual Y ((Fin.cons f B.f : Fin (B.count+1) → T.F) i) (M i) at hM
  change Plt Y.K (Y.S.divisor + (∑ i : Fin (B.count+1), ((Fin.cons e B.e : Fin (B.count+1) → ℚ) i : ℝ) • M i) +
    ((t:ℝ)/n) • ∑ i, G i) at hplt
  have hM' (i) : Residual Y (B.f i) (M i.succ) := by simpa using hM i.succ
  refine ⟨fun i => M i.succ,n,g,G,hM',hn,hG,?_⟩
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hs : 0 ≤ Y.S.divisor := by
    have hbare : Plt Y.K Y.S.divisor := by simpa using Y.data.2.1
    exact hbare.1.1
  refine subtract (D := (e:ℝ) • M 0) Y.data.1
    (add_nonneg (add_nonneg hs (Finset.sum_nonneg fun i _ =>
      smul_nonneg (Rat.cast_nonneg.mpr (B.effective i)) (hM' i).1))
      (smul_nonneg (div_nonneg ht.le (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => (hG i).2.2.1)))
    (smul_nonneg he'.le (hM 0).1) ?_
  rw [Fin.sum_univ_succ] at hplt
  simp only [Fin.cons_zero, Fin.cons_succ] at hplt
  simpa only [add_assoc, add_comm, add_left_comm] using hplt

end BCHM.Graphs.MarkChange
end
