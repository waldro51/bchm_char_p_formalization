module
public import BCHM.Session3.GMainResidual
public import BCHM.Session3.GStepsLeadingPrefix
import BCHM.Session3.GStepsFloorGap

/-! Assembly of the interval and strict-case estimates.
The system thresholds and point denominators occur on the normalized
floors of dimension l, with ambient dimension l+1. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Graphs.MarkedTree
variable {k : Type u} [Field k] [IsAlgClosed k] {p l : ℕ} [CharP k p]
    {T : Variety k}

theorem lower_inputs (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = ↑(l+1)) (I : Inputs T (l+1))
    (Z : Chart T) (low : ∀ {Y : Chart T} (B : Marks Y), Lower p (l+1) B) :
    Gap T ∧ Marking.HasGap (WideTower.SystemSet.{u} p l) ∧
    WideTower.StrictInput T p l := by
  refine ⟨⟨fun {_} B => (low B).floor hp hd hn,
    fun {_} B => (low B).balance hp hd hn⟩,?_,?_⟩
  · intro r e c he hc
    obtain ⟨D,⟨f,hf⟩,hD⟩ := I.generators Z
    let B : Marks Z := ⟨r,fun _ => f,fun _ => ⟨(hD.1 hf).1,fun h => hD.2.1 (h ▸ hf)⟩,
      e,fun i => (he i).le⟩
    obtain ⟨δ,hδ,_,hgap⟩ := SystemGap.gap_below hp hd hn B hc (low B).acc
    have heq : SystemGap.weights B = e := by
      funext i
      exact if_neg (he i).ne'
    rw [heq] at hgap
    exact ⟨δ,hδ,hgap l rfl⟩
  · let B : Marks Z := ⟨0,Fin.elim0,fun i => i.elim0,Fin.elim0,fun i => i.elim0⟩
    intro Y R m u v
    exact SystemGap.strict_prefix hp hd hn I (low B) R m u v

end BCHM.Graphs.MarkedTree
end
