module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section
noncomputable section
open scoped Classical

namespace BCHM.Session4
theorem compactHull {n : ℕ} {S : Set (Fin n → ℝ)} (h : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  let := isCompact_iff_compactSpace.mp h
  let P (m : ℕ) := stdSimplex ℝ (Fin m) × (Fin m → S)
  let f (m : ℕ) (p : P m) := ∑ i, p.1.val i • (p.2 i).val
  have hc (m : ℕ) : IsCompact (Set.range (f m)) := by
    apply isCompact_range
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd))
  have eq : convexHull ℝ S = ⋃ m ∈ Finset.range (n+2), Set.range (f m) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hι, z, w, hz, hi, hw, hw', he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hm : Fintype.card ι ≤ n+1 := by
        have hle := (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
        rw [Module.finrank_pi, Fintype.card_fin] at hle
        exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right hle 1)
      refine Set.mem_iUnion₂.mpr ⟨Fintype.card ι, Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
        ⟨⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans hw'⟩,
          fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans he
    · intro hx
      obtain ⟨m, _, p, rfl⟩ := Set.mem_iUnion₂.mp hx
      exact mem_convexHull_of_exists_fintype p.1.val (fun i => (p.2 i).val) p.1.property.1
        p.1.property.2 (fun i => (p.2 i).property) rfl
  rw [eq]
  exact Finset.isCompact_biUnion _ fun m _ => hc m

end BCHM.Session4
end
end
