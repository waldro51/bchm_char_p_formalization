module

public import BCHM.Session4.ReplaceGraph
public import BCHM.Session4.PatchOrder
public import BCHM.Session3.FlipOpen

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session3.Open
variable {k : Type u} [Field k] {X Y U W Z O : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}
    {T : LocalReplacement A}

theorem cartierFrameFromOpen (t : W.S ⟶ Y.S) [IsOpenImmersion t] {D : Divisor Y}
    (h : Cartier (divisor t D)) (x : W.S) :
    ∃ (B : Y.S.Opens) (f : Y.F), t x ∈ B ∧ EquationOn D B f := by
  obtain ⟨V,f,hV,hf,he⟩ := h x
  let B : Y.S.Opens := ⟨t '' (V : Set W.S),t.isOpenEmbedding.isOpenMap _ V.isOpen⟩
  refine ⟨B,(fieldPull t).symm f,⟨x,hV,rfl⟩,(map_ne_zero _).mpr hf,fun Q hQ => ?_⟩
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ V, t y = Q.val := hQ
  obtain ⟨P,hP⟩ := primePreimage t Q ⟨y,hy'⟩
  have heq : prime t P = Q := Subtype.ext hP
  have h' := he P (show P.val ∈ V from (t.isOpenEmbedding.injective (hP.trans hy'.symm)).symm ▸ hy)
  rw [coeff,heq] at h'
  have ho := orderOnOpen t P ((fieldPull t).symm f)
  rw [(fieldPull t).apply_symm_apply,hP] at ho
  rw [h',ho]
  rfl

/-- Extend the divisor by zero. Its entire support is disjoint from
the old chart, including the specializations of every generic point. -/
theorem extendSupport (t : W.S ⟶ Y.S) [IsOpenImmersion t] {D : Divisor W}
    (hd : 0 ≤ D) (hc : QCartier D)
    {B : Set Y.S} (hb : IsClosed B) (ht : B ⊆ Set.range t)
    (he : ∀ x, t x ∈ B ↔ x ∈ support D) :
    ∃ S : Divisor Y, 0 ≤ S ∧ QCartier S ∧ support S = B ∧ divisor t S = D := by
  let S := D.embDomain (prime t)
  have hst : divisor t S = D := by ext; simp [S]
  have hs (P : Prime Y) (hP : P ∈ S.support) : P.val ∈ B := by
    have hm := Finsupp.mem_support_iff.mp hP
    by_cases hi : P ∈ Set.range (prime t)
    · obtain ⟨Q,rfl⟩ := hi
      apply (he Q.val).mpr
      refine Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr ?_,(specializes_refl _).mem_closure⟩
      simpa only [S,Finsupp.embDomain_apply_self] using hm
    exact (hm (Finsupp.embDomain_of_notMem_range _ _ _ hi)).elim
  refine ⟨S,?_,?_,?_,hst⟩
  · intro P
    by_cases hi : P ∈ Set.range (prime t)
    · obtain ⟨Q,rfl⟩ := hi
      simpa only [S,Finsupp.embDomain_apply_self,Finsupp.zero_apply] using hd Q
    exact le_of_eq (Finsupp.embDomain_of_notMem_range _ _ _ hi).symm
  · obtain ⟨m,hm,hM⟩ := hc
    refine ⟨m,hm,fun y => ?_⟩
    by_cases hy : y ∈ B
    · obtain ⟨x,rfl⟩ := ht hy
      refine cartierFrameFromOpen t ?_ x
      rw [show divisor t (m • S) = m • divisor t S by ext; rfl,hst]
      exact hM
    · refine ⟨⟨Bᶜ,hb.isOpen_compl⟩,1,hy,one_ne_zero,fun Q hQ => ?_⟩
      have hz := Finsupp.notMem_support_iff.mp (mt (hs Q) hQ)
      simp [hz,ord]
  · apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨P,hP,hpy⟩ := Set.mem_iUnion₂.mp hy
      exact (specializes_iff_mem_closure.mpr hpy).mem_closed hb (hs P hP)
    · intro y hy
      obtain ⟨x,rfl⟩ := ht hy
      obtain ⟨Q,hQ,hqx⟩ := Set.mem_iUnion₂.mp ((he x).mp hy)
      refine Set.mem_iUnion₂.mpr ⟨prime t Q,Finsupp.mem_support_iff.mpr ?_,
        ((specializes_iff_mem_closure.mpr hqx).map t.continuous).mem_closure⟩
      simpa only [S,Finsupp.embDomain_apply_self] using Finsupp.mem_support_iff.mp hQ

theorem onTarget (G : Gluing T) (hn : IsNormal G.Y) (hp : IsHProjective G.v)
    (a : Modification Z R.W) (b : Modification Z (target G hn hp))
    (hc : ∀ (z : Z.S) (x : G.O.S), R.a.f (a.f z) = G.i x ↔ b.f z = G.j x) :
    let t : T.T.S ⟶ (target G hn hp).S := G.t
    letI : IsOpenImmersion t := G.openMaps.2.2
    ∃ S : Divisor (target G hn hp), 0 ≤ S ∧ QCartier S ∧ Set.range G.j = (support S)ᶜ ∧
      b.f ⁻¹' support S = (a.f ≫ R.b) ⁻¹' {R.z} ∧ divisor t S = T.S := by
  let t : T.T.S ⟶ (target G hn hp).S := G.t
  have : IsOpenImmersion t := G.openMaps.2.2
  have : IsOpenImmersion G.j := G.openMaps.2.1
  have ht : (Set.range G.j)ᶜ ⊆ Set.range G.t := by
    intro y hy
    exact (G.cover.symm.subset (Set.mem_univ y)).resolve_left hy
  obtain ⟨S,hs,hq,he,hd⟩ := extendSupport t T.fibre.2.1 T.fibre.1
    G.j.isOpenEmbedding.isOpen_range.isClosed_compl ht (outsideIff G)
  refine ⟨S,hs,hq,by rw [he]; ext y; exact not_not.symm,?_,hd⟩
  ext z
  rw [he]
  change b.f z ∉ Set.range G.j ↔ R.b (a.f z) = R.z
  rw [← centrePull]
  have hi : R.a.f (a.f z) ∈ Set.range G.i ↔ b.f z ∈ Set.range G.j :=
    exists_congr fun x => Iff.trans eq_comm ((hc z x).trans eq_comm)
  rw [← hi,G.original]
  exact not_not

end BCHM.BPF.Patch
end
