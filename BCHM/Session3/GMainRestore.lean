module
public import BCHM.Session3.GMainDiscard
public import BCHM.Session3.GMainEndpoint
import BCHM.Session3.GraphCommon
import BCHM.Session4.DirRestart
import BCHM.Numerical

/-! Restoration of an ample fractional summand on a model obtained by
a negative contraction. This is used once before each group of discards. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Discard
open Session1 Session3
variable {k : Type u} [Field k] [IsAlgClosed k] {W : Variety k} {p : ℕ} [CharP k p]

theorem restore (hp : p.Prime) (s : Stage W) (S : ExceptionalState s)
    (ha : AmpleFraction s.π s.B) :
    ∃ A H, Margin S.stage A H := by
  have hx := s.pair.1.2.1.1
  obtain ⟨J,hJ,hpos,hs⟩ := ha
  obtain ⟨J',hJ',_⟩ := transformUnique hx S.φ J
  have ht := transform_fraction S.φ hJ' S.boundary hs
  obtain ⟨M,hM,_,_⟩ := pullbackExists hx S.φ.normalW S.φ.a s.D s.pair.1.2.1.2.2
  obtain ⟨N,hN,_,_⟩ := pullbackExists S.φ.normal S.φ.normalW S.φ.b S.stage.D
    S.pair.1.2.1.2.2
  have hle : N ≤ M := by
    intro P
    obtain ⟨x,y,hx',hy',hle,_⟩ := S.comparison.1.2 P
    rw [(hN P).unique hy' S.φ.normal,(hM P).unique hx' hx]
    exact hle
  have hn : PullsTo S.φ.b (S.K+S.B+0) N := by rw [add_zero];exact hN
  obtain ⟨A,hA,heq,hkeep,H,hH,ha,hfrac⟩ :=
    Directed.restore_fraction hp S.φ s.proj s.fac s.pair S.fac S.pair
      S.canonical (le_refl _) hM hn hle hJ hpos hJ' ht
  refine ⟨A,H,hA,ha,hH,hfrac,?_,hkeep⟩
  intro C hv
  have hnum := numericalOfLinear S.φ.ρ S.φ.projective S.φ.normal _ _ heq
  have hnum' : NumEq S.φ.ρ (S.K+A) (S.K+S.B) := by
    unfold NumEq
    rwa [add_sub_add_left_eq_sub]
  exact degree_eq S.φ.normal (realCartierOfFactorial S.fac _) (realCartierOfFactorial S.fac _)
    hnum' hv
end BCHM.Graphs.Discard
end
