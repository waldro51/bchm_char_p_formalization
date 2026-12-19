module
public import BCHM.Session3.GStepsDilutedLimit
import BCHM.Dilution
import BCHM.Numerical
import BCHM.Session4.DirAmple
import BCHM.Session3.GStepsFullRun
public import BCHM.Types.Induction
import Mathlib.Tactic.Linarith

/-! Special termination for rational scaling on the exceptional floor.
Only the limiting boundary is diluted, preserving the numerical direction
and its bounded denominators throughout the program. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
universe u v
namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p] {W : Variety k}


/-- Termination on the first program in the given dimension. -/
def FractionalStop (k : Type u) [Field k] (p : ℕ) (δ : WithBot ℕ∞) : Prop :=
  ∀ {U : Variety k} (r : Run U), topologicalKrullDim (r.s 0).X.S = δ →
    InRange p (r.s 0).X → r.Controlled → AmpleCartier (r.s 0).π (r.s 0).C →
    AmpleFraction (r.s 0).π (r.s 0).B → ¬ ∀ i, (r.w i).FloorNegative

/-- Termination on the program after the change of base. -/
def RestartStop (k : Type u) [Field k] (p : ℕ) (δ : WithBot ℕ∞) : Prop :=
  ∀ {U : Variety k} (r : Run U), topologicalKrullDim (r.s 0).X.S = δ →
    InRange p (r.s 0).X → r.Controlled → ∀ v : ℝ, r.u 0 ≤ v →
    Restart (r.s 0) v → ¬ ∀ i, (r.w i).FloorNegative

/-- A positive nonincreasing sequence of exceptional floor walls cannot
continue indefinitely, even when the thresholds approach zero. -/
theorem no_fractional_run (hp : p.Prime) {n : ℕ} (ih : Through.{u} p (n-1))
    (r : Run W) (hr : InRange p (r.s 0).X) (dim : topologicalKrullDim (r.s 0).X.S = n)
    (hctl : r.Controlled) (hC : AmpleCartier (r.s 0).π (r.s 0).C)
    (ha : AmpleFraction (r.s 0).π (r.s 0).B) : ¬ ∀ i, (r.w i).FloorNegative := by
  exact no_fractional_of_through hp ih r hr dim hctl hC ha

/-- A collection of marked models closed under floor-negative successors
is impossible. The hypotheses on the scaling divisor apply only at the start. -/
theorem no_fractional_successors {S : Type v}
    (stage : S → Stage W) (upper : S → ℝ) (s₀ : S)
    (stop : FractionalStop k p (topologicalKrullDim (stage s₀).X.S))
    (hr : InRange p (stage s₀).X)
    (hc : 0 ≤ (stage s₀).C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • (stage s₀).C ≤ Fraction (stage s₀).B)
    (hC : AmpleCartier (stage s₀).π (stage s₀).C)
    (ha : AmpleFraction (stage s₀).π (stage s₀).B) :
    ¬ (∀ s, ∃ t, 0 < upper t ∧ upper t ≤ upper s ∧
      ∃ w : Wall (stage s) (stage t) (upper t), w.FloorNegative) := by
  intro next
  choose F hpos hle wall hwall using next
  let seq : ℕ → S := Nat.rec s₀ (fun _ s => F s)
  let r : Run W :=
    { s := stage ∘ seq
      u := fun i => upper (seq (i+1))
      pos := fun i => hpos (seq i)
      mono := antitone_nat_of_succ_le fun i => hle (seq (i+1))
      w := fun i => wall (seq i) }
  exact stop r rfl hr hc hC ha fun i => hwall (seq i)

end BCHM.Graphs
end
