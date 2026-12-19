module
public import BCHM.Session3.GraphRelations
public import BCHM.Session3.GStepsCompletion
import BCHM.Session5.Vertices

/-! A finite list of equations for the entire auxiliary boundary of a plt
completion. This avoids a separate shrinking for each component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Comparison Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {a : Modification X W} {D : Prime W} {S : Prime X} {K B : Divisor X}

/-- A single divisor on the original base controls the bare slope on
any chart reached after the pencil reductions. -/
structure SlopeEquations (a : Modification X W) (D : Prime W) (F : Finset X.F) where
  L : Divisor W
  Θ : Divisor W
  pair : Plt L Θ
  principal : QPrincipal (L+Θ)
  local_eq : ∀ w : W.S, ∃ (V : W.S.Opens) (t : X.F) (n : ℕ),
    w ∈ V ∧ t ∈ F ∧ t ≠ 0 ∧ 0 < n ∧
      ∀ P : Prime W, P ≠ D → P.val ∈ V → (ord P (a.pull.symm t) : ℝ) = (n:ℝ)*Θ P

theorem slope_equations {p : ℕ} [CharP k p] (hp : p.Prime)
    (hw : IsAffine W.S) (ha : NegativeFloor a K S B)
    (he : a.f S.val = D.val) (hdesc : ∀ P, QCartier P → NumEq a.f P 0 → Descends a.f P)
    (F : Finset X.F) (hf : (F : Set X.F) ⊆ Complement a D) :
    ∃ G : Finset X.F, F ⊆ G ∧ (G : Set X.F) ⊆ Complement a D ∧
      Nonempty (SlopeEquations a D G) := by
  obtain ⟨M,L,Θ,_,hm,_,_,hplt,_,ht,_,m,hpos,u,hu⟩ := Completion.complete hp a hw S K B ha
  rw [sub_zero] at hu
  have hr := ratAdd (ratAdd (Session3.Zero.rat_prime S) ha.2.2.1) hm
  have eq (w : W.S) := local_floor_equation hw ha he hdesc hr ht hplt.1.1 w
  choose b t n hb ht' hc hn ho using eq
  have := W.compact
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover
    (fun w => (W.S.basicOpen (b w) : Set W.S)) (fun w => (W.S.basicOpen (b w)).isOpen)
    (fun w _ => Set.mem_iUnion.mpr ⟨w,hb w⟩)
  refine ⟨F ∪ I.image t,Finset.subset_union_left,?_,⟨⟨L,Θ,hplt,⟨m,u,hpos,hu⟩,?_⟩⟩⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hf h
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
    exact hc w
  · intro w
    obtain ⟨v,hv,hv'⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ w))
    exact ⟨_,t v,n v,hv',Finset.mem_union_right _ (Finset.mem_image_of_mem t hv),
      ht' v,hn v,(ho v).1⟩

end BCHM.Graphs
end
