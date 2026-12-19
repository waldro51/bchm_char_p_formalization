module
public import BCHM.Session2.FloorGraph
import BCHM.Session3.GraphPerturbation
import Mathlib.Tactic.Module

/-! The other canonical section on a comparison target. Its divisor
equals the shift of the effective prime, by the principal correction
in the two rational frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.FloorInput
open Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {L M : Prime X} {C : Crossing D} {p : ℕ}

structure Label (C : Crossing D) (L M : Prime X) (a : ℚ) (i j : ℤ) (f : X.F) : Prop where
  sum : L.divisor+M.divisor = D.S.divisor+D.A.divisor
  orig : Dlt D.K (L.divisor+(M.divisor+D.B))
  ne : M ≠ L
  weight : D.κ-a = (i:ℚ)+(j:ℚ)*(-D.ρ)
  rel : Principal (M.divisor-Weight C i j) f

namespace Base
variable (B : Base C L) {i j : ℤ} {f : X.F}
  (h : Label C L M B.a i j f)

include h in
theorem relOther : QPrincipal (M.divisor-((D.κ-B.a:ℚ):ℝ) • C.P) := by
  have hc : QPrincipal (D.K+L.divisor+(M.divisor+D.B)-(D.κ:ℝ) • C.P) := by
    convert crepant C using 1
    rw [add_assoc D.K L.divisor,← add_assoc L.divisor,h.sum]
    module
  convert qprincipal_sum hc (qprincipal_scale B.test (-1)) using 1
  push_cast
  module

def other (h : Label C L M B.a i j f) : Shift B.setup :=
  ⟨M.divisor,D.κ-B.a,primeIntegral M,by change M.divisor L = 0; simp [Prime.divisor,h.ne],
    B.relOther h⟩

include h in
theorem sectionOrder (T : Target B.setup) {G Q : Divisor T.T}
    (hg : Shifted T M.divisor (D.κ-B.a) G) (hq : Shifted T C.Q (-D.ρ) Q) :
    ∃ s : B.N.T.F, RestrictsFunction B.N.ν f s ∧
      Principal (G-(i • T.H+j • Q)) (T.transport s) := by
  have hz : (M.divisor-Weight C i j) L = 0 := by
    obtain ⟨ha,hb⟩ := avoids C B.floor
    simp [Prime.divisor,h.ne,Weight,ha,hb]
  obtain ⟨s,hs,hs0⟩ := restrictUnitOrder B.setup _ hz _ h.rel
  refine ⟨_,hs,Corresponds.equation ?_ h.rel hs hs0⟩
  have hc := (corresponding hg).sub ((corresponding hq).int j)
  change Corresponds T (M.divisor-(i • C.P+j • C.Q)) _
  change Corresponds T ((M.divisor-((D.κ-B.a:ℚ):ℝ) • C.P)-
    j • (C.Q-((-D.ρ:ℚ):ℝ) • C.P)) _ at hc
  rw [h.weight] at hc
  apply hc.rewrite <;> push_cast <;> simp only [← Int.cast_smul_eq_zsmul ℝ] <;> module

structure Result (p : ℕ) (M : Prime X) (i j : ℤ) (f : X.F) where
  T : Target B.setup
  Q : Divisor T.T
  Λ : Divisor T.T
  I : T.T.S.IdealSheafData
  G : Divisor T.T
  valid : (B.side T Q Λ I).Valid
  sectionEq : OtherDivisor (B.side T Q Λ I) i j f G
  effective : 0 ≤ G
  compared : ComparedBoundary T D.B B.a Λ
  shifted : Shifted T M.divisor (D.κ-B.a) G
  graph : B.Graph T M Λ G
  split : ∀ x, Splits p T.K Λ x → x ∉ I.support

include h in
theorem compare [CharP k p] (hp : p.Prime) (hd : InRange p X)
    (T : Target B.setup) (hc : FullComparison p T) :
    Nonempty (B.Result p M i j f) := by
  obtain ⟨Λ,hΛ,hk⟩ := hc.1 D.B B.a B.testInput
  obtain ⟨Q,hQ,_⟩ := hc.2.1 B.shift
  obtain ⟨G,hG,he,_⟩ := hc.2.1 (B.other h)
  obtain ⟨I,hi,hs⟩ := B.valid T hc Q Λ hQ hΛ hk
  obtain ⟨g⟩ := B.graph T hp hd h.orig h.ne hΛ hk hG (he (primeEffective _))
  exact ⟨⟨T,Q,Λ,I,G,hi,B.sectionOrder h T hG hQ,he (primeEffective _),hΛ,hG,g,hs⟩⟩

end Base
end BCHM.Comparison.FloorInput
end
