module

public import BCHM.Session5.ProjectionGrowth
public import BCHM.Session5.MovNefTop
import BCHM.Session1.BBSections

/-! Section growth and finiteness for the pencil estimate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Projection
open NV Bounded
variable {k : Type u} [Field k] [IsAlgClosed k] {T : Variety k} {n : ℕ}
attribute [local instance] Variety.scalars

theorem inputs (ht : IsNormal T.S) (hp : IsHProjective T.toSpec)
    (I : IntersectionForm T (n+1)) :
    (∀ A : Divisor T, Module.Finite k (Submodule.span k (complete A 1))) ∧
      ∀ A : Divisor T, AbsNef A → Normalized I A := by
  obtain ⟨hf,hb,hg⟩ := Growth.geometricInput ht hp I.dimension
  refine ⟨fun A => ?_,fun A ha => ?_⟩
  · rw [show complete A 1 = (BB.sectionSpace ht A : Set T.F) from rfl,Submodule.span_eq]
    exact hf A
  obtain ⟨H,hH⟩ := MovingTop.ampleWitness ht hp
  have hv := Growth.volumeSpec (Nat.succ_pos n) ht hp I.dimension
  have h := (Growth.converges hg hb A).const_mul ((n+1).factorial : ℝ)
  unfold Normalized
  rw [← MovingTop.nefTop ht I hv ha hH]
  simpa only [Growth.rate,mul_div_assoc] using h

end BCHM.NR.Projection
end
