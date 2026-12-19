module

public import BCHM.Types.Directed
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public noncomputable section
open AlgebraicGeometry Filter TopologicalSpace
open scoped Classical Topology
universe u v
namespace BCHM.Session4

variable {k : Type u} [Field k] {U : Variety k} {S : Type v}

/-- A choice of next wall on a set of marked states gives a run.
Each state records an upper bound, and the successor records its wall value. -/
theorem floorRunOfSuccessors (stage : S → Stage U) (upper : S → ℝ)
    (next : ∀ s, ∃ t, 0 < upper t ∧ upper t ≤ upper s ∧
      ∃ w : Wall (stage s) (stage t) (upper t), w.FloorNegative) (s₀ : S) :
    ∃ (r : Run U) (u : ℝ), r.s 0 = stage s₀ ∧ 0 ≤ u ∧ u ≤ upper s₀ ∧
      Tendsto r.u atTop (𝓝 u) ∧ ∀ i, (r.w i).FloorNegative := by
  choose F hFpos hFle w hw using next
  let seq : ℕ → S := Nat.rec s₀ (fun _ s => F s)
  let r : Run U := {
    s := stage ∘ seq
    u := fun i => upper (seq (i+1))
    pos := fun i => hFpos (seq i)
    mono := antitone_nat_of_succ_le (fun i => hFle (seq (i+1)))
    w := fun i => w (seq i) }
  have hb : BddBelow (Set.range r.u) := by
    refine ⟨0, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := hx
    rw [← hi]
    exact (r.pos i).le
  let v := ⨅ i, r.u i
  have hv₀ : 0 ≤ v := le_ciInf (fun i => (r.pos i).le)
  have hv₁ : v ≤ upper s₀ := (ciInf_le hb 0).trans (hFle s₀)
  exact ⟨r, v, rfl, hv₀, hv₁, tendsto_atTop_ciInf r.mono hb, fun i => hw (seq i)⟩


/-- Termination needed for stages over the marked base. The total
dimension agrees with that of the base throughout this birational run. -/
def FloorStopInput (p : ℕ) (U : Variety k) : Prop :=
  ∀ (r : Run U), InRange p (r.s 0).X →
    topologicalKrullDim (r.s 0).X.S = topologicalKrullDim U.S →
    r.Controlled → ∀ u, Tendsto r.u atTop (𝓝 u) →
    Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) →
    AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) →
    ¬ ∀ i, (r.w i).FloorNegative

/-- Directed termination excludes a family of floor-negative successors
once the initial fractional summand is ample at every possible limit. -/
theorem noFloorSuccessorsWith {p : ℕ} (stop : FloorStopInput p U)
    (stage : S → Stage U) (upper : S → ℝ) (s₀ : S)
    (hr : InRange p (stage s₀).X)
    (hd : topologicalKrullDim (stage s₀).X.S = topologicalKrullDim U.S)
    (hc : 0 ≤ (stage s₀).C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • (stage s₀).C ≤ Fraction (stage s₀).B)
    (hlimit : ∀ t ∈ Set.Icc 0 (upper s₀),
      Dlt (stage s₀).K ((stage s₀).B+t • (stage s₀).C) ∧
      AmpleFraction (stage s₀).π ((stage s₀).B+t • (stage s₀).C)) :
    ¬ (∀ s, ∃ t, 0 < upper t ∧ upper t ≤ upper s ∧
      ∃ w : Wall (stage s) (stage t) (upper t), w.FloorNegative) := by
  intro hnext
  obtain ⟨r, u, hstart, hu₀, hu₁, hu, hneg⟩ := floorRunOfSuccessors stage upper hnext s₀
  have hctl : r.Controlled :=
    (congrArg (fun s : Stage U => 0 ≤ s.C ∧ ∃ δ : ℝ, 0 < δ ∧ δ • s.C ≤ Fraction s.B)
      hstart).mpr hc
  obtain ⟨hDlt, hFraction⟩ := hlimit u ⟨hu₀, hu₁⟩
  rw [← hstart] at hr hd hDlt hFraction
  exact stop r hr hd hctl u hu hDlt hFraction hneg

end BCHM.Session4
end
