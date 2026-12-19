module

public import BCHM.Session5.NullData

/-! Noetherian induction on the closed correspondence. At a reducible
stage the whole image of the parametrized curve lies on one side. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR.Null
variable {k : Type u} [Field k] {X Y : Variety k} {P : Scheme.{u}}

theorem inductionLocus [AlgebraicGeometry.IsNoetherian P] (p : P ⟶ X.S) (q : P ⟶ Y.S)
    (L : Divisor X)
    (step : ∀ Z : Closeds P, IsIrreducible (Z : Set P) →
      ∃ (D : Closeds P) (F : Set (NullIncidence L)), D < Z ∧ F.Countable ∧
        ∀ (C : Curve X), degree C L = 0 → ∀ y, IsClosed ({y} : Set Y.S) →
          ∀ j : C.T.S ⟶ P, Set.range j = (Z : Set P) ∩ q ⁻¹' {y} → j ≫ p = C.f →
            ¬ Set.range j ⊆ D → ∃ A ∈ F, Represents A C)
    (Z : Closeds P) :
    ∃ F : Set (NullIncidence L), F.Countable ∧
      ∀ (C : Curve X), degree C L = 0 → ∀ y, IsClosed ({y} : Set Y.S) →
        ∀ j : C.T.S ⟶ P, Set.range j = (Z : Set P) ∩ q ⁻¹' {y} → j ≫ p = C.f →
          ∃ A ∈ F, Represents A C := by
  apply wellFounded_lt.induction Z
  clear Z
  intro Z ih
  have narrow (D : Closeds P) (hle : D ≤ Z) (C : Curve X) (y : Y.S)
      (j : C.T.S ⟶ P) (he : Set.range j = (Z : Set P) ∩ q ⁻¹' {y}) (h : Set.range j ⊆ D) :
      Set.range j = (D : Set P) ∩ q ⁻¹' {y} :=
    Set.Subset.antisymm (fun t ht => ⟨h ht,(he.le ht).2⟩)
      (fun t ht => he.ge ⟨hle ht.1,ht.2⟩)
  by_cases hem : (Z : Set P).Nonempty
  · by_cases hi : IsPreirreducible (Z : Set P)
    · obtain ⟨D,F,hlt,hf,hstep⟩ := step Z ⟨hem,hi⟩
      obtain ⟨G,hg,hG⟩ := ih D hlt
      refine ⟨F ∪ G,hf.union hg,fun C hz y hy j he hj => ?_⟩
      by_cases h : Set.range j ⊆ D
      · obtain ⟨A,hA,ha⟩ := hG C hz y hy j (narrow D hlt.le C y j he h) hj
        exact ⟨A,.inr hA,ha⟩
      obtain ⟨A,hA,ha⟩ := hstep C hz y hy j he hj h
      exact ⟨A,.inl hA,ha⟩
    simp only [isPreirreducible_iff_isClosed_union_isClosed,not_forall,not_or] at hi
    obtain ⟨A,B,ha,hb,hu,ha',hb'⟩ := hi
    lift A to Closeds P using ha
    lift B to Closeds P using hb
    obtain ⟨F,hf,hF⟩ := ih (Z ⊓ A) (inf_lt_left.mpr ha')
    obtain ⟨G,hg,hG⟩ := ih (Z ⊓ B) (inf_lt_left.mpr hb')
    refine ⟨F ∪ G,hf.union hg,fun C hz y hy j he hj => ?_⟩
    have hz' : Set.range j ⊆ Z := he.le.trans Set.inter_subset_left
    have hj' : IsIrreducible (Set.range j) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hj'.2 _ _ A.isClosed B.isClosed
        (hz'.trans hu) with h|h
    · obtain ⟨R,hR,hr⟩ := hF C hz y hy j
        (narrow _ inf_le_left C y j he (fun _ ht => ⟨hz' ht,h ht⟩)) hj
      exact ⟨R,.inl hR,hr⟩
    · obtain ⟨R,hR,hr⟩ := hG C hz y hy j
        (narrow _ inf_le_left C y j he (fun _ ht => ⟨hz' ht,h ht⟩)) hj
      exact ⟨R,.inr hR,hr⟩
  · refine ⟨∅,Set.countable_empty,fun C _ _ _ j he _ => ?_⟩
    exact (hem ⟨_,(he.le (Set.mem_range_self (genericPoint C.T.S))).1⟩).elim

end BCHM.NR.Null
end
