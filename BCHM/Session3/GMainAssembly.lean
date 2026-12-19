module

public import BCHM.Graphs
public import BCHM.Session3.GMainReturn

/-! The fixed-dimensional comparison used in the graph construction.
The two local finite generation statements are separate so neither
requires the global flip theorem as an input. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
universe u

namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]

theorem comparisons_of_chart (hp : p.Prime) (ih : 3 ≤ n → Through.{u} p (n-1))
    (fan : ∀ ρ : ℚ, 0 ≤ ρ → Session3.Zero.SingleFan k p n ρ)
    (chart : Session3.PencilStep.FiniteChart k p n) : Comparisons k p n := by
  apply comparisons_of_fan hp ih fan
  intro X W D e hd hn
  have h3 : 3 ≤ n := by rw [e] at hn; exact_mod_cast hn
  exact Session3.PencilStep.pencil_failure hp (ih h3) chart e hd hn

end BCHM.Graphs
end
