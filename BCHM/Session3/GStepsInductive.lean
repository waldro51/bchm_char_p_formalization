module

public import BCHM.Comparison
public import BCHM.Types.Induction
import BCHM.Session2.Envelope
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.ExDimension
import BCHM.Session4.FiniteLow

/-! Comparison for a chart using just the program in dimension strictly
below the ambient dimension. The terminal model is constructed by
extracting the finitely many low places on the normalized divisor. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]

/-- Only extraction and models on the normalized divisor enter the upper envelope. -/
theorem envelope_of_program (hp : p.Prime) {d : ℕ} (A : Setup k d)
    (hr : InRange p A.X) (P : Program k d) : Nonempty (Envelope A) := by
  obtain ⟨F,hF,hall⟩ := Session4.finiteRepresentatives (Session4.finiteLow hp A.klt)
  obtain ⟨Z,r,K,Δ,hz,hk,hpush,hcr,hex⟩ := P.extract A.R.dim A.R.K A.Δ A.klt F hF
  have hterm (w : Place Z) (hw : LowPlace K Δ w) : False := by
    obtain ⟨v,hv,he⟩ := hall _ (Session4.lowOverBase r A.klt.1 hk.1 hpush hcr w hw)
    obtain ⟨E,hE⟩ := hex.1 v hv
    apply Session4.exceptionalOrder hk.1.1 w hw.1 E
    intro t
    obtain ⟨s,rfl⟩ := r.pull.surjective t
    exact (congrFun he s).symm.trans (hE s).symm
  apply EnvelopeCore.fromTerminal hp hr r hz K Δ hk hpush hcr
  · intro Y hy a E he c hc
    exact lt_of_not_ge fun hle => hterm ⟨Y,hy,a,E⟩ ⟨he.ne',c,hc,hle⟩
  · intro B hB hb
    have hdim := (Session4.dimensionOfModification r).trans A.R.dim
    exact (P.models _ (Resolution.compose A.g r).projective hdim K B hB (.inr hb)).1

theorem comparison_of_through (hp : p.Prime) (ih : Through.{u} p (n-1))
    {d : ℕ} (A : Setup k d) (hd : d < n) (hd' : 2 ≤ d) (hr : InRange p A.X) :
    ∃ U : Target A, FullComparison p U := by
  have P : Program k d := ih k d (by omega)
  obtain ⟨U⟩ := envelope_of_program hp A hr P
  exact simultaneousComparisonOfEnvelope hp A hd' hr U

end BCHM.Graphs.SystemGap
end
