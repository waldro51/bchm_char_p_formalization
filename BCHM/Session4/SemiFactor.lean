module
public import BCHM.Bridge

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
  {π : X.S ⟶ U.S} {L : Divisor X}

/-- Clear the denominators in the joint system consisting of a single weight. -/
theorem semiFactor (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hl : QCartier L) (hs : SemiampleQ π L) :
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S) (q : Y.S ⟶ U.S) (m : ℕ) (H : Divisor Y),
      Contraction f ∧ ProjectiveOver q ∧ f ≫ q = π ∧ 0 < m ∧ AmpleCartier q H ∧
      RestrictsCartier f H (m • L) := by
  obtain ⟨Y,f,q,N,hf,hq,he,hN,hA⟩ := jointGenerated hπ hx 1 (fun _ => L) (fun _ => hs)
  obtain ⟨m,H,hm,hH,hres⟩ := clearOnJoint hx f q hf hq he 1 N (fun _ => L) L
    (fun i => ⟨(hN i).1,hl,(hN i).2⟩) hA hl (fun _ => 1) (fun _ => one_pos)
    (by exact ⟨0,0,0,fun i => Fin.elim0 i,by simp⟩)
  exact ⟨Y,f,q,m,H,hf,hq,he,hm,hH,hres⟩

end BCHM.Session4
end
end
