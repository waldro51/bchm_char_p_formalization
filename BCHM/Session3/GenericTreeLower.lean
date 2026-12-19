module
public import BCHM.Session3.GenericTreeGap
public import BCHM.Session3.GenericTreePrefix
public import BCHM.Session3.GenericMarked
public import BCHM.Session3.GenericStrict
import BCHM.Session3.GStepsFloorGap

/-! Assembly of the interval and strict-case estimates.
The system thresholds and point denominators occur on the normalized
floors of dimension l, with ambient dimension l+1. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Graphs.Generic.Tree
variable {k : Type u} [Field k] [IsAlgClosed k] {p l : ℕ} [CharP k p]
    {T : Variety k}

theorem lower_inputs (hp : p.Prime) (hd : InRange p T)
    (hn : topologicalKrullDim T.S = ↑(l+1)) {L : Chart T → Prop} (I : Inputs T (l+1) L)
    (Z : Chart T) (low : ∀ {Y : Chart T} (B : Marks Y), MarkedTree.Lower p (l+1) B) :
    Gap T ∧ Marking.HasGap (WideTower.SystemSet.{u} p l) ∧
    WideTower.StrictInput T p l := by
  refine ⟨⟨fun {Y} B => Generic.floor (Z := Y) (B := B) (low B) hp hd hn,
    fun {Y} B => Generic.balance (Z := Y) (B := B) (low B) hp hd hn⟩,?_,?_⟩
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
    exact Generic.strict_prefix hp hd hn I (low B) R m u v

end BCHM.Graphs.Generic.Tree
end
