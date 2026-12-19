module

public import BCHM.Session2.ResolutionProduct

/-! Simultaneous domination of finitely many models over their common isomorphism locus. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Resolution
variable {k : Type u} [Field k] {X Y W T : Variety k}

def identity (X : Variety k) : Modification X X where
  f := 𝟙 X.S
  projective := ⟨finiteProjective (X := X) (𝟙 X.S), Category.id_comp _⟩
  pull := RingEquiv.refl _
  generic := by
    change _ = Spec.map (𝟙 X.S.functionField) ≫ _
    rw [Category.comp_id, Spec.map_id, Category.id_comp]

theorem restrict_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (V : C.Opens)
    (hf : IsIso (f ∣_ g ⁻¹ᵁ V)) (hg : IsIso (g ∣_ V)) :
    IsIso ((f ≫ g) ∣_ V) := by
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' hf hg

private theorem restrict_projection {A B C : Scheme.{u}} (f : A ⟶ C) (g : B ⟶ C) (V : C.Opens)
    (hg : IsIso (g ∣_ V)) : IsIso (pullback.fst f g ∣_ f ⁻¹ᵁ V) := by
  have h := (isPullback_morphismRestrict (pullback.fst f g) (f ⁻¹ᵁ V)).paste_vert
    (IsPullback.of_hasPullback f g)
  rw [← morphismRestrict_ι] at h
  exact (h.of_bot' (isPullback_morphismRestrict g V)).isIso_fst_of_isIso hg

theorem restrict_graph (a : Modification W X) (b : Modification Y X)
    (c : Modification T W) (d : Modification T Y)
    (h : c.f ≫ a.f = d.f ≫ b.f) (hi : IsClosedImmersion (pullback.lift c.f d.f h))
    (V : X.S.Opens) (hb : IsIso (b.f ∣_ V)) : IsIso (c.f ∣_ a.f ⁻¹ᵁ V) := by
  let U := a.f ⁻¹ᵁ V
  have hp : IsIso (pullback.fst a.f b.f ∣_ U) := restrict_projection a.f b.f V hb
  have : IsClosedImmersion (c.f ∣_ U) := by
    have e : c.f = pullback.lift c.f d.f h ≫ pullback.fst a.f b.f :=
      (pullback.lift_fst _ _ h).symm
    rw [e, morphismRestrict_comp]
    have hι : IsClosedImmersion (pullback.lift c.f d.f h ∣_ pullback.fst a.f b.f ⁻¹ᵁ U) :=
      IsZariskiLocalAtTarget.restrict hi _
    exact @IsClosedImmersion.comp _ _ _ _ _ hι
      (inferInstanceAs (IsClosedImmersion (pullback.fst a.f b.f ∣_ U)))
  have : Surjective c.f := ⟨surjective c⟩
  have : Surjective (c.f ∣_ U) := IsZariskiLocalAtTarget.restrict ‹Surjective c.f› _
  have := isReduced_of_isOpenImmersion U.ι
  exact isIso_of_isClosedImmersion_of_surjective (c.f ∣_ U)

theorem finite_graph (u : Modification Y X)
    (F : Finset (Σ A : Variety k, Modification A X)) (V : X.S.Opens)
    (hu : IsIso (u.f ∣_ V)) (hF : ∀ A ∈ F, IsIso (A.2.f ∣_ V)) :
    ∃ (T : Variety k) (b : Modification T Y), IsIso ((b.f ≫ u.f) ∣_ V) ∧
      ∀ A ∈ F, ∃ g : Modification T A.1, g.f ≫ A.2.f = b.f ≫ u.f := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨Y, identity Y, ?_, by simp⟩
    change IsIso ((𝟙 _ ≫ u.f) ∣_ V)
    rw [Category.id_comp]
    exact hu
  | @insert A F hAF ih =>
    obtain ⟨Z, b, hb, hZ⟩ := ih fun B hB => hF B (Finset.mem_insert_of_mem hB)
    obtain ⟨T, c, d, h, hi⟩ := graph (compose u b) A.2
    have hc := restrict_graph (compose u b) A.2 c d h hi V
      (hF A (Finset.mem_insert_self _ _))
    refine ⟨T, compose b c, ?_, ?_⟩
    · change IsIso (((c.f ≫ b.f) ≫ u.f) ∣_ V)
      rw [Category.assoc]
      exact restrict_comp _ _ _ hc hb
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · refine ⟨d, ?_⟩
        change d.f ≫ B.2.f = (c.f ≫ b.f) ≫ u.f
        rw [Category.assoc]
        exact h.symm
      · obtain ⟨g, hg⟩ := hZ B hB
        refine ⟨compose g c, ?_⟩
        change (c.f ≫ g.f) ≫ B.2.f = (c.f ≫ b.f) ≫ u.f
        rw [Category.assoc, hg, Category.assoc]

end BCHM.Resolution
end
end

