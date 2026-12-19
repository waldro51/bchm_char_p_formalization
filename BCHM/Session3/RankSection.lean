module
public import BCHM.Session3.RankLocus
public import BCHM.Session3.RankAlternative
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The closed fibres of a constant family. A point rational over the
ground field identifies that fibre with the original morphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Ample Stacks.RelativeVeryAmple Stacks.RelativeAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open Stacks.RelativeAmpleBaseChange (pullbackModuleCompIso pullbackModuleCongr)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
variable {k : Type u} [Field k] [IsAlgClosed k]
  {X Y V W T : Scheme.{u}} {f : X ⟶ Y} {g : V ⟶ W}
  {i : V ⟶ X} {j : W ⟶ Y} {q : W ⟶ T} {s : Y ⟶ Spec (.of k)} {d : T ⟶ Spec (.of k)}

theorem closed_section [LocallyOfFiniteType d] (sq : IsPullback j q s d)
    (t : T) (ht : IsClosed ({t} : Set T)) :
    ∃ b : Y ⟶ W, b ≫ j = 𝟙 Y ∧
      ∀ w : W, q w = t → (W.fromSpecResidueField w ≫ j) ≫ b = W.fromSpecResidueField w := by
  let u := pointOfClosedPoint d t ht
  let b := sq.lift (𝟙 Y) (s ≫ u) (by simp [u])
  have bj : b ≫ j = 𝟙 Y := by simp [b]
  have bq : b ≫ q = s ≫ u := by simp [b]
  refine ⟨b,bj,fun w hw => ?_⟩
  apply sq.hom_ext
  · rw [Category.assoc,bj,Category.comp_id]
  · have hu : T.fromSpecResidueField t ≫ d ≫ u = T.fromSpecResidueField t := by
      rw [← Category.assoc,← SpecMap_residueFieldIsoBase_inv d t ht]
      simp only [u,pointOfClosedPoint,← Category.assoc,← Spec.map_comp,Iso.hom_inv_id,
        Spec.map_id,Category.id_comp]
    have hu' : ∀ v : T, v = t → T.fromSpecResidueField v ≫ d ≫ u =
        T.fromSpecResidueField v := by rintro v rfl;exact hu
    rw [Category.assoc,bq,Category.assoc,← Category.assoc j,sq.w,Category.assoc,
      ← Category.assoc,← q.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc,hu' _ hw]

theorem section_pair (h : IsPullback i g f j) (b : Y ⟶ W) (hb : b ≫ j = 𝟙 _) :
    ∃ a : X ⟶ V, a ≫ i = 𝟙 X ∧ IsPullback a f g b := by
  let a := h.lift (𝟙 X) (f ≫ b) (by simp [hb])
  have hi : a ≫ i = 𝟙 X := by simp [a]
  have hg : a ≫ g = f ≫ b := by simp [a]
  refine ⟨a,hi,IsPullback.of_right ?_ hg h⟩
  rw [hi,hb]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

theorem section_alternative {H : X.Modules} (h : Alternative f H)
    (a : X ⟶ V) (ha : a ≫ i = 𝟙 X) (M N : V.Modules)
    [IsInvertibleModule V M] [IsInvertibleModule V N]
    (e : tensorModules V M N ≅ pullbackModule i H) :
    IsRelativelyAmple f (pullbackModule a M) ∨ IsRelativelyAmple f (pullbackModule a N) := by
  have eH : pullbackModule a (pullbackModule i H) ≅ H :=
    (pullbackModuleCompIso a i H).symm ≪≫ pullbackModuleCongr ha H ≪≫
      (Scheme.Modules.pullbackId X).app H
  exact h _ _ (complement_baseChange a e (Iso.refl _) eH)

/-- The test over the parameter scheme uses only the relative morphism
over W. Its two open loci need not have disjoint images in T. -/
theorem alternative_in_family [LocallyOfFiniteType d] [LocallyOfFiniteType q]
    [JacobsonSpace T] (sq : IsPullback j q s d) (hi : IsPullback i g f j)
    {H : X.Modules} (ha : Alternative f H)
    (M N : V.Modules) [IsInvertibleModule V M] [IsInvertibleModule V N]
    (e : tensorModules V M N ≅ pullbackModule i H)
    (hopen : ∀ (L : V.Modules) [IsInvertibleModule V L] (w : W),
      IsAmple (g.fiber w) (pullbackModule (g.fiberι w) L) → w ∈ ampleLocus g L)
    (t : T) :
    q ⁻¹' {t} ⊆ ampleLocus g M ∨ q ⁻¹' {t} ⊆ ampleLocus g N := by
  refine all_fibres q _ _ (open_ampleLocus g M) (open_ampleLocus g N) (fun y hy => ?_) t
  obtain ⟨b,hb,hb'⟩ := closed_section sq y hy
  obtain ⟨a,hai,haf⟩ := section_pair hi b hb
  have lift (L : V.Modules) [IsInvertibleModule V L]
      (hL : IsRelativelyAmple f (pullbackModule a L)) : q ⁻¹' {y} ⊆ ampleLocus g L := by
    intro w hw
    exact hopen L w (fibre_of_factor haf w _ (hb' w hw) L hL)
  exact (section_alternative ha a hai M N e).imp (lift M) (lift N)

end BCHM.Session3.Rank
end
