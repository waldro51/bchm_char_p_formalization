module

public import BCHM.Session5.NullOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! One stratum of an integral incidence correspondence suffices outside
a proper closed subset. The excluded subset lies in the total space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Null
open NV
variable {k : Type u} [Field k] {X W B T Y : Variety k}

theorem excluded (a : Modification W T) (f : W.S ⟶ B.S) (hf : Contraction f)
    (V : B.S.Opens) (hv : genericPoint B.S ∈ V) :
    ∃ D : Set T.S, IsClosed D ∧ D ≠ Set.univ ∧
      ∀ t ∉ D, ∃ w : W.S, a.f w = t ∧ IsoAt a.f t ∧ f w ∈ V := by
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  obtain ⟨O,ho,hi⟩ := isoOpenOfBirational a.f a.birational
  let D := (O : Set T.S)ᶜ ∪ a.f '' ((f ⁻¹ᵁ V) : Set W.S)ᶜ
  refine ⟨D,O.isOpen.isClosed_compl.union
    (a.f.isClosedMap _ (f ⁻¹ᵁ V).isOpen.isClosed_compl),?_,fun t ht => ?_⟩
  · intro e
    let w := genericPoint W.S
    obtain ⟨x,hx⟩ := ho
    obtain ⟨u,rfl⟩ := Resolution.surjective a x
    obtain ⟨v,hv'⟩ := hf.2.2.1 (genericPoint B.S)
    have hO : a.f w ∈ O := ((genericPoint_specializes u).map a.f.continuous).mem_open O.isOpen hx
    have hV : f w ∈ V := ((genericPoint_specializes v).map f.continuous).mem_open V.isOpen
      (hv'.symm ▸ hv)
    obtain ⟨x,hx,hx'⟩ := (e.ge (Set.mem_univ (a.f w))).resolve_left (fun h => h hO)
    exact hx ((pointUnique (a := a.f) ⟨O,hO,hi⟩ hx').symm ▸ hV)
  · obtain ⟨w,rfl⟩ := Resolution.surjective a t
    exact ⟨w,rfl,⟨O,by_contra fun h => ht (.inl h),hi⟩,
      by_contra fun h => ht (.inr ⟨w,h,rfl⟩)⟩

theorem stratum [IsAlgClosed k] (hn : IsNormal X.S) {L : Divisor X} (hl : AbsNef L)
    (slice : Slicing k) (g : T.S ⟶ Y.S) (hg : ProjectiveOver g) (hy : IsHProjective Y.toSpec)
    (h : T.S ⟶ X.S) (hk : h ≫ X.toSpec = T.toSpec)
    (hi : ∀ y, IsClosed ({y} : Set Y.S) → Set.InjOn h (g ⁻¹' {y})) :
    ∃ (D : Set T.S) (F : Set (NullIncidence L)), IsClosed D ∧ D ≠ Set.univ ∧ F.Countable ∧
      ∀ (C : Curve X), degree C L = 0 → ∀ y, IsClosed ({y} : Set Y.S) →
        Member g h C y → ¬ g ⁻¹' {y} ⊆ D → ∃ Z ∈ F, Represents Z C := by
  obtain ⟨W,a,hw,hfin⟩ := Resolution.normalization T
  have hq : ProjectiveOver (a.f ≫ g) := ⟨IsProjectiveMorphism.comp a.projective.1 hg.1,
    by rw [Category.assoc,hg.2,a.projective.2]⟩
  obtain ⟨B,f,v,hf,hv,hfin',he⟩ := Applications.projectiveStein _ hq hw
  have hb : IsHProjective B.toSpec := by
    rw [← hv.2]
    exact IsProjectiveMorphism.comp hv.1 hy
  obtain ⟨V,hV,hflat,hir,hd⟩ := uniform f hf hw
  obtain ⟨D,hD,hne,ho⟩ := excluded a f hf V hV
  let e := a.f ≫ h
  have he' : e ≫ X.toSpec = W.toSpec := by rw [Category.assoc,hk,a.projective.2]
  have lifts (C : Curve X) (y : Y.S) (hc : IsClosed ({y} : Set Y.S))
      (hm : Member g h C y) (hsub : ¬ g ⁻¹' {y} ⊆ D) :
      ∃ b ∈ V, IsClosed ({b} : Set B.S) ∧ Member f e C b := by
    obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp hsub
    obtain ⟨w,rfl,⟨O,hO,hiso⟩,hw⟩ := ho t ht'
    have heq : v (f w) = y := (congrArg (fun q : W.S ⟶ Y.S => q w) he).trans ht
    obtain ⟨j,hj,hj'⟩ := hm
    have hj'' : Set.range j = g ⁻¹' {v (f w)} := by rw [heq,hj]
    obtain ⟨l,hl,hl'⟩ := liftSteinMember a g h hk f v he O (f w) w rfl hO
      (hir _ hw) C j hj'' hj'
    exact ⟨f w,hw,Spread.closedOverFinite (g := v) _ (heq.symm ▸ hc),l,hl,
      by change l ≫ a.f ≫ h = _; rw [← Category.assoc,hl',hj']⟩
  by_cases h0 : ∃ (C : Curve X) (b : B.S), b ∈ V ∧ IsClosed ({b} : Set B.S) ∧
      Member f e C b ∧ degree C L = 0
  · obtain ⟨C,b,hb',hc,hm,hz⟩ := h0
    obtain ⟨Z,hZ⟩ := allMembers hn hl slice f hf hb hw e he'
      (nonconstant g h hi a f v hv he) V hflat hir hd b hb' hc C hm hz
    refine ⟨D,{Z},hD,hne,Set.countable_singleton _,fun A _ y hy hA hs => ?_⟩
    obtain ⟨x,hx,hc,hl⟩ := lifts A y hy hA hs
    exact ⟨Z,rfl,hZ A x hx hc hl⟩
  · refine ⟨D,∅,hD,hne,Set.countable_empty,fun A hz y hy hA hs => ?_⟩
    obtain ⟨x,hx,hc,hl⟩ := lifts A y hy hA hs
    exact (h0 ⟨A,x,hx,hc,hl,hz⟩).elim

end BCHM.NR.Null
end
