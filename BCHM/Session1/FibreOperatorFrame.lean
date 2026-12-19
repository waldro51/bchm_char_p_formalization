module

public import BCHM.Session1.FibreSharp
import BCHM.Session1.SharpFrame

/-! The two local properties of the operator of a differential frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Transport
open BCHM.Generic

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}

open Comparison Comparison.Frobenius

theorem standard [IsAlgClosed k] {p : ℕ} [CharP k p] [Fact p.Prime]
    (hx : IsNormal X.S) (P : Prime X) (K : Divisor X) (hk : IsCanonical K) :
    ∃ φ : Operator p X.F, Respects K φ ∧ Sharp K φ := by
  obtain ⟨n,hd,w,hw,h⟩ := hk
  let V : Frame X n := ⟨hd,w,hw,K,h⟩
  have hs (Q : Prime X) : ∃ f : X.F, operator V p 1 f = 1 ∧ f ≠ 0 ∧
      ((p : ℝ)-1) * (1 + K Q) ≤ (ord Q f : ℝ) := by
    exact sharpFrame (p := p) hx V Q
  obtain ⟨u,hu,_⟩ := hs P
  let φ : Operator p X.F := ⟨operator V p 1,
    fun s t => by simpa only [pow_one] using operator_mul V p 1 s t,u,hu⟩
  refine ⟨φ,regular_of_bound (Fact.out : p.Prime).pos hx K φ ?_,hs⟩
  intro Q x hx' hz
  simpa only [pow_one] using Dilution.traceOrder (p := p) hx V Q 1 hx' hz
    (operator_trace V p 1 x)


end BCHM.Session1.Transport
end
