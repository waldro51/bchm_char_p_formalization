module

public import BCHM.Session3.GMainSystems
public import BCHM.Session3.GStepsMarkedReduction
public import BCHM.Session3.GStepsChartSNC
public import BCHM.Session3.GStepsInductive
import BCHM.Session4.FibreDimensions

/-!
# The selected floor test and the strict comparison

The floor test uses ACC for the fixed background weights and the
one-row averaging assertion on a normalized prime. Rationality is
needed only for the strict comparison, to obtain a larger acceptable
coefficient when the given coefficient is irrational. No denominator
bound enters either argument.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.LowerSystems
open Bounded SystemGap
variable {k : Type u} [Field k] [IsAlgClosed k] {p l : ℕ} [CharP k p]
    {T : Variety k} {Z : Chart T} {c : ℝ}

private theorem floor_dim {X : Variety k} (hn : topologicalKrullDim T.S = ↑(l+1))
    (hd : topologicalKrullDim T.S = topologicalKrullDim X.S + 1) :
    topologicalKrullDim X.S = l := by
  obtain ⟨d,he⟩ := Session4.dimensionNatural X
  rw [hn,he] at hd
  have he' : l+1 = d+1 := by exact_mod_cast hd
  rw [he,show d = l by omega]

/-- The floor test works on the full interval up to the given cutoff.
The upper endpoint does not have to be a threshold. -/
theorem floorGap (H : LowerSystems k p l) (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = ↑(l+1)) (B : Marks Z) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      FloorTest Y B I c := by
  obtain ⟨ρ,hρ,hρc,h⟩ := floor_gap_of_lower hp hd hn B hc (chart_dim hp hd)
    (fun _ hx D P => snc_at_prime hp hx P D)
    (fun d h => H.acc d (by omega) B.count)
    (fun X hdX L Θ h M => H.avg X (floor_dim hn hdX) L Θ h _ M)
  refine ⟨ρ,hρ,hρc,?_⟩
  rintro X Y I t ⟨_,_,_,_,ht,_,hm,_⟩
  exact h Y I t ht hm c hc le_rfl

/-- Only inversion on the original chart takes place in the ambient
dimension. Every comparison uses the smaller-dimensional program. -/
theorem balanceStrict (H : LowerSystems k p l) (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = ↑(l+1)) (ih : Through.{u} p l)
    (invert : ∀ (Y : Chart T), InRange p Y.Y → ∀ D,
      0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ (N : PrimeNormalization Y.S) (L Θ : Divisor N.T),
      IsDifferent N Y.K D L Θ → KltPair L Θ → Along Y.K (Y.S.divisor+D) Y.S.locus true)
    (B : Marks Z) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      CloseRows Y B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, CloseRows Y B I d) := by
  have low : MarkedTree.Lower p (l+1) B :=
    ⟨chart_dim hp hd,fun _ hx D P => snc_at_prime hp hx P D,
      fun d h => H.acc d (by omega) B.count,fun d h => H.bound d (by omega) B.count,
      fun X hdX L Θ h M => H.avg X (floor_dim hn hdX) L Θ h _ M,
      fun {_} A => comparison_of_through (n := l+1) hp ih A,invert⟩
  exact low.balance hp hd hn c hc

end BCHM.Graphs.LowerSystems
end
