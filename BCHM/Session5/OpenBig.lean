module

public import BCHM.Session5.OpenPair
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap

/-! Transport nonvanishing charts of ample divisors over an open base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X W U V : Variety k}
variable {π : X.S ⟶ U.S} {g : W.S ⟶ V.S}

theorem primeOnOpen (i : W.S ⟶ X.S) [IsOpenImmersion i] (P : Prime X)
    (h : P.val ∈ Set.range i) : ∃ Q, primeInclusion i Q = P := by
  obtain ⟨y,hy⟩ := h
  have hc : Order.coheight y = 1 := by
    rw [← coheight_eq_of_isOpenImmersion i,hy,P.property]
  exact ⟨⟨y,hc⟩,Subtype.ext hy⟩

theorem generatesOpen (i : W.S ⟶ X.S) [IsOpenImmersion i] [IsDominant i]
    (D : Divisor X) (m : ℕ) (f : X.F) (x : W.S) :
    GeneratesAt (openDiv i D) m (dominantFunctionFieldMap i f) x ↔
      GeneratesAt D m f (i x) := by
  constructor
  · rintro ⟨hne,A,hx,h⟩
    refine ⟨(map_ne_zero_iff _ (dominantFunctionFieldMap i).injective).mp hne,
      i ''ᵁ A,⟨_,hx,rfl⟩,?_⟩
    rintro P ⟨y,hy,he⟩
    obtain ⟨Q,rfl⟩ := primeOnOpen i P ⟨y,he⟩
    have hh := h Q ((i.isOpenEmbedding.injective he) ▸ hy)
    rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion] at hh
    exact hh
  · rintro ⟨hne,A,hx,h⟩
    refine ⟨(map_ne_zero _).mpr hne,i ⁻¹ᵁ A,hx,fun P hP => ?_⟩
    rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact h (primeInclusion i P) hP

theorem ampleChartOpen (i : W.S ⟶ X.S) (j : V.S ⟶ U.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ π = g ≫ j)
    (hs : π ⁻¹' Set.range j ⊆ Set.range i)
    {D : Divisor X} (ha : AmpleCartier π D) : AmpleCartier g (openDiv i D) := by
  have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty i)⟩
  refine ⟨(openCartier i ha.1).2.1,?_⟩
  intro A x hx
  let B := j ''ᵁ A.1
  have h (y : W.S) : π (i y) ∈ B ↔ g y ∈ A.1 := by
    change (i ≫ π) y ∈ B ↔ _
    rw [he]
    change g y ∈ j ⁻¹ᵁ j ''ᵁ A.1 ↔ _
    rw [j.preimage_image_eq]
  obtain ⟨m,f,O,hm,hf,hx',ho,hgen⟩ :=
    ha.2 ⟨B,A.property.image_of_isOpenImmersion j⟩ _ ((h x).mpr hx)
  have hsub : O ≤ i.opensRange := by
    intro y hy
    apply hs
    obtain ⟨z,_,hz⟩ := (hgen y).mp hy |>.1
    exact ⟨z,hz⟩
  refine ⟨m,dominantFunctionFieldMap i f,i ⁻¹ᵁ O,hm,?_,hx',
    ho.preimage_of_isOpenImmersion i hsub,fun y => ?_⟩
  · rcases hf with rfl|hf
    · exact Or.inl (map_zero _)
    refine Or.inr fun P hP => ?_
    rw [ord,ord_dominantFunctionFieldMap_of_isOpenImmersion]
    exact hf (primeInclusion i P) ((h _).mpr hP)
  · change i y ∈ O ↔ _
    rw [hgen,h,generatesOpen]

theorem bigOpen (i : W.S ⟶ X.S) (j : V.S ⟶ U.S)
    [IsOpenImmersion i] [IsOpenImmersion j] (he : i ≫ π = g ≫ j)
    (hs : π ⁻¹' Set.range j ⊆ Set.range i)
    {D : Divisor X} (hb : Big π D) : Big g (openDiv i D) := by
  obtain ⟨A,⟨n,c,L,hl,rfl⟩,hle⟩ := hb
  refine ⟨_,⟨n,c,fun t => openDiv i (L t),fun t =>
    ⟨(hl t).1,ampleChartOpen i j he hs (hl t).2⟩,rfl⟩,fun Q => ?_⟩
  simpa only [openDiv_apply,Finset.sum_apply',Finsupp.smul_apply] using hle (primeInclusion i Q)

end BCHM.NV
end
