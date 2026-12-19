module
public import BCHM.Session3.GMainWeighted
public import BCHM.Dilution
public import BCHM.Session3.ValWeightDilution

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.CoordinateGraph.MarkedOpen.WeightedResolution
open Dilution
attribute [local instance] Variety.scalars

variable {k : Type u} [Field k] {T X : Variety k} {Z : Chart T}
  {F : Finset Z.Y.F} {G : CoordinateGraph Z.a Z.D F} {χ : T.F → k}
  {D : G.MarkedOpen χ} {B : Marks Z} {I : Finset T.F}
  (R : WeightedResolution D B I)

/-- The generated system on the principalization remembers the coefficients
in the original function field. -/
theorem free_system (hz : 0 ∉ I) :
    ∃ U : FreeSystem R.R.M, U.D = -R.L ∧
      ∀ s ∈ U.V, ∃ f ∈ spanOf T I, R.R.c.pull (Z.ι f) = s :=
  R.data.free_system hz

/-- At the midpoint of the doubled average the resulting dlt boundary
has the original floor. Every member of the average realizes the minimum
order on each such prime. -/
theorem representatives [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K Ω : Divisor R.R.M} (hd : Dlt K Ω) (hs : ∀ x, SNCAt Ω x)
    (hz : 0 ∉ I) {t : ℚ} (ht : 0 < t) :
    ∃ (n : ℕ) (g : Fin n → T.F) (A : Fin n → Divisor R.R.M), 0 < n ∧
      (∀ i, g i ∈ spanOf T I ∧ 0 ≤ A i ∧ Principal (A i + R.L) (R.R.c.pull (Z.ι (g i)))) ∧
      (∀ P : Prime R.R.M, Ω P = 1 → ∀ i, R.weight P (g i) = idealOrder I (R.weight P)) ∧
      let H := ((t:ℝ)/n) • ∑ i, A i
      Dlt K (Ω+H) ∧ RationalDiv H ∧ (∀ P, (Ω+H) P = 1 ↔ Ω P = 1) ∧
      QLinEq H ((t:ℝ) • (-R.L)) :=
  R.data.representatives hp hd hs hz ht

end BCHM.Graphs.CoordinateGraph.MarkedOpen.WeightedResolution
end
