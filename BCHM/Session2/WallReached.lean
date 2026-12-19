module

public import BCHM.Session2.ComparisonSides
public import BCHM.Session2.WallAdvance

/-! Propagation of the numerical state through any prescribed sequence of wall passages. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ}
variable {D : TwoFloors X W} {C : Crossing D} {F : Fan m}

theorem stateWithOrigin [IsAlgClosed k] (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    {l : Fin (m+1)} {T : FanModel F W} (ht : Reached C l T) :
    ∃ st : WallStart.State D T l, WallStart.Origin D T st.K st.B := by
  obtain ⟨R,h0,rfl,hn,ha⟩ := ht
  induction l using Fin.induction with
  | zero => exact WallStart.initialWithOrigin hr pos hc _ h0
  | succ i ih =>
    have hlt : i.castSucc < i.succ := Nat.lt_succ_self _
    obtain ⟨st,ho⟩ := ih (fun j hj => hn j (hj.trans hlt.le))
      (fun j hj => ha j (hj.trans hlt))
    obtain ⟨V,g,h,v,M,eg,eh,sg,sh,cg,ch,_,amp,pull,old,new,same,cur⟩ := ha i hlt
    let s : WallStart.Passage (R i.castSucc) (R i.succ) i :=
      ⟨hn _ hlt.le,hn _ le_rfl,V,g,h,v,M,eg,eh,sg,sh,cg,ch,amp,old,new,same,cur⟩
    obtain ⟨G⟩ := WallStart.Diagram.existsDiagram s
    obtain ⟨st',ho'⟩ := G.advanceWithOrigin pos st pull
    exact ⟨st',ho' ho⟩

theorem stateOfReached [IsAlgClosed k] (hr : RankOne D.f.f) (pos : 0 ≤ D.ρ) (hc : Retained C)
    {l : Fin (m+1)} {T : FanModel F W} (ht : Reached C l T) :
    Nonempty (WallStart.State D T l) :=
  (stateWithOrigin hr pos hc ht).nonempty

end BCHM.Comparison
end
