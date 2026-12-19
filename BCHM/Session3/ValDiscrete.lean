module

public import BCHM.ValuationsSteps
public import BCHM.Session3.ValRegular
public import BCHM.Session2.ResolutionProduct

/-! Finiteness of the discrepancy under a change of boundary. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}

private lemma boundedEquations (D : Divisor X) (hD : RCartier D) (v : X.F → ℝ) :
    ∃ C : ℝ, ∀ x : X.S, ∃ (V : X.S.Opens) (r : ℕ) (c : Fin r → ℝ) (f : Fin r → X.F),
      x ∈ V ∧ (∀ i, f i ≠ 0) ∧
      (∀ P : Prime X, P.val ∈ V → D P = ∑ i, c i * (ord P (f i) : ℝ)) ∧
      (∑ i, c i * v (f i)) ≤ C := by
  have := X.compact
  choose U r c f hu hf he using hD.localData
  obtain ⟨t,ht⟩ := finite_cover_nhds (U := fun x => (U x : Set X.S))
    (fun x => (U x).isOpen.mem_nhds (hu x))
  let g := fun x => ∑ i, c x i * v (f x i)
  obtain ⟨C,hC⟩ := (t.finite_toSet.image g).bddAbove
  refine ⟨C,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (show x ∈ ⋃ y ∈ t, (U y : Set X.S) by
    rw [ht]; exact trivial)
  exact ⟨U y,r y,c y,f y,hxy,hf y,he y,hC ⟨y,hy,rfl⟩⟩

/-- The local pullback expression for a fixed correction can be chosen
uniformly bounded above on every test, using only a finite chart cover. -/
private lemma shiftTest (K B B' : Divisor X) (v : X.F → ℝ)
    (hx : IsNormal X.S) (hdelta : RCartier (B'-B)) :
    ∃ C : ℝ, ∀ d, Test K B v d → ∃ d', Test K B' v d' ∧ d ≤ d' + C := by
  obtain ⟨C,hC⟩ := boundedEquations (B'-B) hdelta v
  refine ⟨C,?_⟩
  rintro d ⟨T,hT,a,L,G,hL,hpush,hG,x,r,t,b,hx',hdim,hs,hval,he⟩
  obtain ⟨y,V,m,u,f,hy,hV,hf,hD,hb⟩ := hval
  obtain ⟨U,n,w,g,hU,hg,hdelta',hle⟩ := hC (a.f y)
  obtain ⟨H,hH,_,_⟩ := pullbackExists hx hT.normal a _ hdelta
  have hp : PullsTo a (K+B') (G+H) := by
    simpa [add_assoc,add_sub_cancel] using pullbackLinear a _ _ _ _ hG hH 1
  let z := ∑ i, w i * v (g i)
  refine ⟨d-z,⟨T,hT,a,L,G+H,hL,hpush,hp,x,r,t,b-z,hx',hdim,hs,?_,by linarith⟩,
    by change z ≤ C at hle; linarith⟩
  refine ⟨y,V ⊓ (a.f ⁻¹ᵁ U),m+n,Fin.append u (fun i => -w i),Fin.append f (fun i => a.pull (g i)),
    hy,⟨hV,hU⟩,?_,?_,?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hf,hg]
  · intro P hP
    have eq : H P = ∑ i, w i * (ord P (a.pull (g i)) : ℝ) :=
      (hH P).unique ⟨U,n,w,g,hP.2,hg,hdelta',rfl⟩ hx
    rw [← sub_sub, Finsupp.sub_apply, hD P hP.1, eq, Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  · rw [hb,Fin.sum_univ_add]
    simp [z,sub_eq_add_neg, Finset.sum_neg_distrib]

lemma PairDiscrepancy.test_exists {K B : Divisor X} {v : X.F → ℝ} {d : ℝ}
    (h : PairDiscrepancy K B v d) : ∃ d', Test K B v d' := by
  by_contra! he
  have hle : d ≤ d-1 := h.2.2.2 (show d-1 ∈ upperBounds {s | Test K B v s} from
    fun s hs => (he s hs).elim)
  linarith

lemma PairDiscrepancy.ordinary_exists {K B : Divisor X} {v : X.F → ℝ} {d : ℝ}
    (h : PairDiscrepancy K B v d) (hr : Regular X) : ∃ d', Discrepancy X v d' := by
  obtain ⟨C,hC⟩ := shiftTest K 0 B v h.1.1 (hr.realCartier _)
  obtain ⟨_,hC'⟩ := shiftTest K B 0 v h.1.1 (hr.realCartier _)
  let S := {s | Test K 0 v s}
  have hne : S.Nonempty := by
    obtain ⟨s,hs⟩ := h.test_exists
    obtain ⟨s',hs',_⟩ := hC' s hs
    exact ⟨s',hs'⟩
  have hbd : BddAbove S := by
    refine ⟨d+C,?_⟩
    intro s hs
    obtain ⟨r,hr',hle⟩ := hC s hs
    exact hle.trans (add_le_add_left (h.2.2.1 hr') _)
  exact ⟨sSup S,K,⟨h.1.1,h.1.2.1,hr.realCartier _⟩,h.2.1,isLUB_csSup hne hbd⟩

lemma Divisorial.downstairs (a : Modification W X) {v : X.F → ℝ}
    (h : Divisorial W (v ∘ a.pull.symm)) : Divisorial X v := by
  obtain ⟨T,hT,b,P,r,hr,hb⟩ := h
  refine ⟨T,hT,Resolution.compose a b,P,r,hr,fun f => ?_⟩
  have he := hb (a.pull f)
  rw [Function.comp_apply, RingEquiv.symm_apply_apply] at he
  exact he

end BCHM.Graphs
end
end
