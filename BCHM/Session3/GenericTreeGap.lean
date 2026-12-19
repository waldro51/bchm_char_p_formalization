module

public import BCHM.Session3.GenericTreeCofinal
public import BCHM.Session3.GStepsMarkedReduction

/-! The interval floor estimate for prime centres and strict-row approximation for arbitrary
positive cutoffs. Their lower-dimensional inputs are stated explicitly,
so no threshold theorem is imported through the later flip construction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open SystemGap Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Z Y X : Chart T} {B : Marks Z}
    {p n : ℕ} {I : Finset T.F} {c ρ : ℝ} {t : ℚ}

theorem selected_nonnegative (h : Selected B X Y I t c ρ) : 0 ≤ idealOrder I Y.v := by
  let S := {s : ℝ | ∃ f ∈ (I : Set T.F), f ≠ 0 ∧ s = Y.v f}
  change 0 ≤ sInf S
  rcases S.eq_empty_or_nonempty with e|hne
  · rw [e,Real.sInf_empty]
  refine le_csInf hne ?_
  rintro _ ⟨f,hf,hf',rfl⟩
  exact (h.2.1.2.2.2.1 f (h.2.2.2.1.1 hf) hf').le

variable [IsAlgClosed k] [CharP k p]

theorem floor (H : MarkedTree.Lower p n B) (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      ∀ d, 0 < d → d ≤ c → FloorTest Y B I d := by
  obtain ⟨ρ,hρ,hρc,h⟩ := floor_gap_of_lower hp hd hn B hc H.chart H.snc H.acc H.average
  refine ⟨ρ,hρ,hρc,?_⟩
  rintro X Y I t ⟨_,_,_,_,ht,_,hp,_⟩
  exact h Y.base I t ht hp

theorem balance (H : MarkedTree.Lower p n B) (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = n) (c : ℝ) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ X Y I t, Selected B X Y I t c ρ →
      (Y.q:ℝ) < B.val Y.v + c*idealOrder I Y.v →
      Graphs.CloseRows Y.base B I c ∧ ((¬∃ r : ℚ, c = r) → ∃ d > c, Graphs.CloseRows Y.base B I d) := by
  obtain ⟨ρ,hρ,hρc,h⟩ := balance_of_lower hp hd hn B hc H.chart H.snc H.acc H.bound H.average
    H.compare H.invert
  refine ⟨ρ,hρ,hρc,fun X Y I t hs hq => ?_⟩
  have hm := selected_nonnegative hs
  obtain ⟨_,_,_,_,ht,_,hp,hle⟩ := hs
  obtain ⟨h1,h2⟩ := h Y.base I t ht hp hm hle hq
  refine ⟨MarkedTree.close_rows h1,fun hirr => ?_⟩
  obtain ⟨d,hd',h'⟩ := h2 hirr
  exact ⟨d,hd',MarkedTree.close_rows h'⟩

end BCHM.Graphs.Generic
end
