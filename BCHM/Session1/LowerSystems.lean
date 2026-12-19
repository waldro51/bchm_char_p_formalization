module

public import BCHM.Session1.SystemsThrough
public import BCHM.Session3.GMainSystems
import BCHM.Session1.SystemsResolution

/-! The lower systems input for a prime-floor step in dimension l + 1.
No program in that dimension is used. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace BCHM.Graphs

theorem systemsOfThrough {k : Type u} [Field k] [IsAlgClosed k] {p l : ℕ} [CharP k p]
    (hp : p.Prime) (pr : Through.{u} p l) : LowerSystems k p l := by
  refine ⟨fun d hd r hl hr =>
    Bounded.systemThresholdACCOfThrough p d r hp hl hr (Bounded.upTo pr hd),
    fun d _ r => Bounded.systemThresholdBound p d r hp, ?_,
    fun hl hr => Bounded.pointDenominatorsOfThrough p l hp hl hr pr⟩
  intro X _ L Θ h r M v hv ht
  obtain ⟨n,A,hn,hA,_,hlc,_⟩ := Bounded.averageList hp h M
    (fun _ : Fin 1 => v) (fun _ => hv) (fun _ => ht) 0
  exact ⟨n,A,hn,hA,hlc 0⟩

end BCHM.Graphs
end
