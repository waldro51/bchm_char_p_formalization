module
public import BCHM.Graphs
public import BCHM.Session3.FloorConclusions
import BCHM.Session3.ZeroCase
import BCHM.Session3.ZeroFlip
import BCHM.Session3.ZeroNeighbourhood

/-! The generic zero-sign assertion uses the two-floor theorem, which
depends on the smaller-dimensional program. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W U : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
-- @supports spread:main graph:3 graph:5
-- @proof spread:zeroSign | 8025 | research
/-- A second unit component of degree zero can be avoided at a generic
failure point by descending its Cartier multiple and applying the
two-component flip near the corresponding base divisor. -/
theorem avoidZeroFloor (hp : p.Prime) (hd : InRange p X)
    (a : Modification X W) (hX : QFactorial X) (ha : Small a)
    (hc : Contraction a.f) (hr : RankOne a.f) (K B : Divisor X) (h : Dlt K B)
    (hn : Ample a.f (-(K+B))) (hq : RationalDiv B)
    (S P : Prime X) (hs : B S = 1) (hs' : Ample a.f (-S.divisor))
    (hb : B P = 1) (hz : NumEq a.f P.divisor 0)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec) (hu : Regular U)
    (hd' : DenseRange f) (hfin : (GenericFailures a K B f).Finite)
    (hcl : ∀ x ∈ GenericFailures a K B f,
      ∀ y ∈ closure ({x} : Set W.S), f y = genericPoint U.S → y = x) :
    Disjoint (GenericFailures a K B f) (a.f '' P.locus) := by
  refine Set.disjoint_left.mpr fun x hx hxP => ?_
  obtain ⟨O,ho,hO⟩ := Session3.Open.neighbourhood f {w | FailsAt a K B w}
    (failureClosed a K B) x hx.1 (fun z hz he hzx =>
      (hcl z ⟨he,hz⟩ x hzx.mem_closure hx.1).symm)
  exact Session3.Zero.avoid hp hd a hX ha hc hr K B h hn hq S P hs hs' hb hz x hx.2 hxP
    O ho hO (rankOneDescent hp hd hX a hc hr K B h hn S hs hs')
    (fun _ _ hdim h3 => Session3.Zero.zero_flip hp hdim h3)

end BCHM.Graphs
end
