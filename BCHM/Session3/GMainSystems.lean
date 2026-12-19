module
public import BCHM.Session3.GMainStrict
public import BCHM.Session3.GStepsSamples

/-! The system results needed only through dimension `l` for the chart
argument in dimension `l+1`. The averaging theorem concerns marks on
the normalization of a prime, over the original ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs

structure LowerSystems (k : Type u) [Field k] (p l : ℕ) : Prop where
  acc : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : ℕ → Fin r → ℝ,
      (∀ j i, 0 < v j i) → (∀ i, Monotone (fun j => v j i)) →
      ∀ s : ℕ → ℝ, (∀ j, Bounded.SystemThreshold.{u} p d (v j) (s j)) → ¬ StrictMono s
  bound : ∀ d ≤ l, ∀ r, 0 < d → max 5 d < p → ∀ v : Fin r → ℝ,
      (∀ i, 0 ≤ v i) → ∀ s, Bounded.SystemThreshold.{u} p d v s →
      s ≤ d ∧ ((∀ i, ∃ q : ℚ, v i = (q:ℝ)) → ∃ q : ℚ, s = (q:ℝ))
  avg : ∀ (X : Variety k), topologicalKrullDim X.S = l →
      ∀ L Θ : Divisor X, Bounded.RationalPair L Θ →
      ∀ r (M : Fin r → Bounded.Mark X), SystemGap.AdmitsAverages L Θ M
  den : 0 < l → max 5 l < p → WideTower.DenominatorInput.{u} p l

end BCHM.Graphs
end
