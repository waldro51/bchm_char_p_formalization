module

public import BCHM.BasePointFreeStages
import BCHM.Session4.ExPullback

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X : Variety k}

private theorem piecesOfPrime {F G : Set X.S} (hF : IsClosed F) (hG : IsClosed G)
    (P : Prime X) (hsub : P.locus ⊆ F ∪ G) : P.locus ⊆ F ∨ P.locus ⊆ G := by
  have hir : IsIrreducible P.locus := isIrreducible_singleton.closure
  exact isPreirreducible_iff_isClosed_union_isClosed.mp hir.2 _ _ hF hG hsub

/-- A closed separation of a divisor support partitions its prime
components and therefore splits the divisor coefficientwise. -/
theorem splitDivisorSupport {C : Divisor X} (hC : 0 ≤ C) {F G : Set X.S}
    (hF : IsClosed F) (hG : IsClosed G) (hdis : Disjoint F G)
    (hcov : F ∪ G = support C) :
    ∃ D E : Divisor X, 0 ≤ D ∧ 0 ≤ E ∧ support D = F ∧ support E = G ∧ C = D+E := by
  let D := C.filter (fun P => P.val ∈ F)
  let E := C.filter (fun P => P.val ∈ G)
  have hsub (P : Prime X) (hP : P ∈ C.support) : P.locus ⊆ F ∨ P.locus ⊆ G :=
    piecesOfPrime hF hG P (by rw [hcov]; exact fun x hx => Set.mem_iUnion₂.mpr ⟨P,hP,hx⟩)
  have hD : 0 ≤ D := fun P => by
    simp only [Finsupp.zero_apply,D,Finsupp.filter_apply]
    split
    · exact hC P
    · exact le_rfl
  have hE : 0 ≤ E := fun P => by
    simp only [Finsupp.zero_apply,E,Finsupp.filter_apply]
    split
    · exact hC P
    · exact le_rfl
  have hs {A B : Set X.S} (ha : ∀ P ∈ C.support, P.locus ⊆ A ∨ P.locus ⊆ B)
      (hab : Disjoint A B) (hA : A ⊆ support C) :
      support (C.filter (fun P => P.val ∈ A)) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hx
      have hq := Finsupp.mem_support_iff.mp hP
      have hPr : P.val ∈ A := by by_contra hn; exact hq (by simp [Finsupp.filter_apply,hn])
      have hPC : P ∈ C.support := Finsupp.mem_support_iff.mpr (by
        simpa only [Finsupp.filter_apply,if_pos hPr] using hq)
      rcases ha P hPC with h|h
      · exact h hxP
      · exact (Set.disjoint_left.mp hab hPr (h (subset_closure rfl))).elim
    · intro hx
      obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp (hA hx)
      have hPA : P.val ∈ A := by
        rcases ha P hP with h|h
        · exact h (subset_closure rfl)
        · exact (Set.disjoint_left.mp hab hx (h hxP)).elim
      exact Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr
        (by simpa only [Finsupp.filter_apply,if_pos hPA] using Finsupp.mem_support_iff.mp hP),hxP⟩
  refine ⟨D,E,hD,hE,hs hsub hdis (hcov ▸ Set.subset_union_left),
    hs (fun P hP => (hsub P hP).symm) hdis.symm (hcov ▸ Set.subset_union_right),?_⟩
  ext P
  simp only [D,E,Finsupp.filter_apply,Finsupp.add_apply]
  by_cases hP : P ∈ C.support
  · rcases hsub P hP with h|h
    · have h' := h (subset_closure (Set.mem_singleton P.val))
      simp [h',fun h'' => Set.disjoint_left.mp hdis h' h'']
    · have h' := h (subset_closure (Set.mem_singleton P.val))
      have hh : P.val ∉ F := fun h'' => Set.disjoint_left.mp hdis h'' h'
      simp [h',hh]
  · simp [Finsupp.notMem_support_iff.mp hP]

end BCHM.BPF
end
