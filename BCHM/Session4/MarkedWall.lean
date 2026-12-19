module

public import BCHM.Session4.MarkedImage
public import BCHM.Session4.ExFloorRounding
public import BCHM.Session4.DirRepresentative
public import BCHM.Session4.Connected
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
open BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {s t : Stage U} {v : ℝ}

/-- Rational perturbation whose floor is precisely the marked union. -/
theorem markedBoundary (w : Wall s t v) (hb : IsBoundary s.B)
    (N : Divisor s.X) (hn : ∀ E ∈ N.support, s.B E = 1) :
    ∃ G : Divisor s.X, Dlt s.K G ∧ RationalDiv G ∧ QCartier (Floor G) ∧
      Ample w.f.f (-(s.K+G)) ∧ FloorLocus G = support N := by
  obtain ⟨G,he,hle,hr,hkeep,hlow,hneg⟩ :=
    roundBoundaryAtSet w.f.projective s.pair.1.2.1.1 s.fac s.K s.B hb
      (N.support : Set (Prime s.X)) hn w.neg
  have hd := Directed.dlt_lower s.pair (realCartierOfFactorial s.fac _) he hle
  have hrat : IntegralDiv (Floor G) := by
    intro E
    change ∃ q : ℤ, (if G E = 1 then (1 : ℝ) else 0) = (q : ℝ)
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  refine ⟨G,hd,hr,s.fac _ hrat,hneg,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨E,hE,hxE⟩ := Set.mem_iUnion₂.mp hx
    have hm : E ∈ N.support := by
      by_contra h
      exact (hlow E h).ne hE
    exact Set.mem_iUnion₂.mpr ⟨E,hm,hxE⟩
  · intro x hx
    obtain ⟨E,hE,hxE⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨E,hkeep E hE,hxE⟩

/-- Connectedness of the marked union propagates backwards through a wall. -/
theorem markedBackward (w : Wall s t v) (hfac : ¬ Small w.f → QFactorial w.Z)
    (P N : Divisor s.X) (M : Divisor t.X)
    (hp : 0 ≤ P) (hn : 0 ≤ N) (hr : RationalDiv N)
    (hdis : ∀ E, N E ≠ 0 → P E = 0)
    (htr : SameTransform w.a w.b N M)
    (he : ∀ C : Curve s.X, C.Vertical w.f.f → degree C s.D = degree C (P-N))
    (hc : ConnectedOver w.f.f (support N)) (hc' : ConnectedOver t.π (support M)) :
    ConnectedOver s.π (support N) := by
  have him := markedErrorImage w hfac P N M hp hn hr hdis htr he
  rw [← w.left]
  rw [← w.right] at hc'
  exact ConnectedOver.backward (isProper_of_isProjectiveMorphism _ w.f.projective.1)
    (isClosedDivisorSupport N) him hc hc'

end BCHM.Session4
end
