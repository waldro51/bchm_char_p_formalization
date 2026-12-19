module

public import BCHM.Session3.GenericTreeOrder
public import BCHM.Session3.GenericRows
public import BCHM.Session3.GStepsLeadingPrefix

/-! Strict prefixes for a tower whose marked centres may be nonclosed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
open Bounded
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T} {Z' : Graphs.Chart T}
    {p l : ℕ} {B' : Graphs.Marks Z'}

set_option maxHeartbeats 1200000 in
theorem strict_prefix [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hd : InRange p T)
    (hl : topologicalKrullDim T.S = ↑(l+1)) {L : Chart T → Prop} (H : Tree.Inputs T (l+1) L)
    (lower : MarkedTree.Lower p (l+1) B')
    (R : WideTower Z) (m : ℕ) (u : T.F → ℝ) (v : ℕ → ℚ)
    (hA : ∀ i < m, R.f i ∈ (R.P m).A)
    (hrows : ∀ j ≤ m, ∃ (X : Chart T) (B : Marks X) (e : Fin B.count ≃ Fin j),
      (∀ i, B.f i = R.f (e i).val ∧ B.e i = R.e (e i).val) ∧
      ∃ t : ℚ, 0 < t ∧ MarkedPair (R.P m) B (R.I m) t ∧
        B.val (R.P m).v + (t:ℝ) * idealOrder (R.I m) (R.P m).v < (R.P m).q ∧
        ∀ s, SystemThreshold.{u} p l (fun i => (B.e i:ℝ)) s →
          (t:ℝ) ≤ s → (R.c j:ℝ) ≤ s)
    (hstrict : ((R.P m).q:ℝ) <
      (∑ i ∈ Finset.range m, (R.e i:ℝ) * (R.P m).v (R.f i)) +
        (R.c m:ℝ) * idealOrder (R.I m) (R.P m).v)
    (hq : (R.P m).Q u 1) (hpoint : (R.P m).AtPoint u) (hC : NonnegativeOn (R.P m).C u)
    (hI : idealOrder (R.I m) u = 1/(R.c 0:ℝ)) (hf : ∀ i, u (R.f i) = (v i:ℝ)) :
    ChartPrefix.{u} p l m
      (fun j => if j = 0 then (R.c 0)⁻¹ else v (j-1))
      (fun i j => if j = 0 then R.c i else R.e (j-1)) := by
  let Y := R.P m
  obtain ⟨f,hf₀,-⟩ := R.generators m
  have hv := H.fixed Y
  refine SystemGap.strict_prefix_of_data hp hd hl lower Y.base m u v R.f R.e R.c (R.I m)
    R.pos ⟨f,hf₀⟩ (R.generates m).2.1
    (fun _ h => (R.selected m).1.1 ((R.generates m).1 h).1)
    (fun i => (R.spans.1 (Set.mem_range_self i)).2)
    hv (H.weight hv) (H.weight hq) (by change Y.A ⊆ Y.C; rw [(H.restore Y).1]; exact Set.sep_subset _ _)
    hA ?_ hstrict hq (centered_floor Y hpoint) hC hI hf
  intro j hj
  obtain ⟨X,B,e,he,h⟩ := hrows j hj
  exact ⟨X.base,B,e,he,h⟩

end BCHM.Graphs.Generic
end
