module

public import BCHM.Types.BasePointFree
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u

namespace BCHM.BPF
variable {X Y Z T X' Y' : Scheme.{u}}

private theorem preconnectedOfImage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : IsClosedMap f) (F : Set A) (hF : IsClosed F)
    (hc : ∀ y, IsPreconnected (F ∩ f ⁻¹' {y}))
    (h : IsPreconnected (f '' F)) : IsPreconnected F := by
  apply isPreconnected_closed_iff.mpr
  rintro S T hS hT hcov ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
  have him : f '' F ⊆ f '' (F ∩ S) ∪ f '' (F ∩ T) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcov hx with hu | hu
    · exact Or.inl ⟨x, ⟨hx, hu⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hu⟩, rfl⟩
  obtain ⟨y, _, ⟨a, ⟨ha, ha'⟩, hay⟩, ⟨b, ⟨hb, hb'⟩, hby⟩⟩ :=
    isPreconnected_closed_iff.mp h _ _ (hf _ (hF.inter hS)) (hf _ (hF.inter hT)) him
      ⟨f s, ⟨s, hs, rfl⟩, ⟨s, ⟨hs, hs'⟩, rfl⟩⟩ ⟨f t, ⟨t, ht, rfl⟩, ⟨t, ⟨ht, ht'⟩, rfl⟩⟩
  obtain ⟨z, ⟨hz, _⟩, hu⟩ := isPreconnected_closed_iff.mp (hc y) S T hS hT
    (fun _ hx => hcov hx.1) ⟨a, ⟨ha, hay⟩, ha'⟩ ⟨b, ⟨hb, hby⟩, hb'⟩
  exact ⟨z, hz, hu⟩

theorem ConnectedOver.baseChange {g : X ⟶ Y} {g' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y}
    {F : Set X} (hc : ConnectedOver g F) (hp : IsPullback i g' g j) :
    ConnectedOver g' (i ⁻¹' F) := by
  intro K _ _ a
  have hb := (IsPullback.of_hasPullback g' a).paste_horiz hp
  have eq : ((pullback.fst g' a) ⁻¹' i ⁻¹' F) =
      hb.isoPullback.hom ⁻¹' ((pullback.fst g (a ≫ j)) ⁻¹' F) := by
    rw [← Set.preimage_comp, ← Set.preimage_comp, ← TopCat.coe_comp, ← TopCat.coe_comp,
      ← Scheme.Hom.comp_base, ← Scheme.Hom.comp_base, hb.isoPullback_hom_fst]
  rw [eq]
  exact (hc K (a ≫ j)).preimage_of_isClosedMap hb.isoPullback.hom.isOpenEmbedding.injective
    hb.isoPullback.hom.isClosedMap (by
      rw [Set.range_eq_univ.mpr hb.isoPullback.hom.surjective]
      exact Set.subset_univ _)

theorem ConnectedOver.fibre {g : X ⟶ Y} {F : Set X} (hc : ConnectedOver g F) (y : Y) :
    IsPreconnected (F ∩ g ⁻¹' {y}) := by
  let K := AlgebraicClosure (Y.residueField y)
  let t : Spec (CommRingCat.of K) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫ Y.fromSpecResidueField y
  have hr : Set.range t = {y} := by
    have ht (z) : t z = y := by
      rw [show t = _ ≫ Y.fromSpecResidueField y from rfl, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply _ _
    exact Set.ext fun x => ⟨fun ⟨z, hz⟩ => hz.symm.trans (ht z),
      fun h => ⟨genericPoint (Spec (CommRingCat.of K)), (ht _).trans (Eq.symm h)⟩⟩
  have hi := (hc K t).image (pullback.fst g t) (pullback.fst g t).continuous.continuousOn
  rw [Set.image_preimage_eq_inter_range, Scheme.Pullback.range_fst, hr] at hi
  exact hi

private theorem square (g : X ⟶ Y) (v : Y ⟶ Z) (t : T ⟶ Z) :
    ∃ b : pullback (g ≫ v) t ⟶ pullback v t,
      IsPullback (pullback.fst (g ≫ v) t) b g (pullback.fst v t) := by
  let b := pullback.lift (pullback.fst (g ≫ v) t ≫ g) (pullback.snd (g ≫ v) t)
    (show _ ≫ v = _ ≫ t by rw [Category.assoc, pullback.condition])
  refine ⟨b, IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback v t)⟩
  dsimp only [b]
  rw [pullback.lift_snd]
  exact IsPullback.of_hasPullback _ _

theorem ConnectedOver.backward {W : Scheme.{u}} {g : X ⟶ Y} {h : W ⟶ Y} {v : Y ⟶ Z}
    (hg : IsProper g) {F : Set X} {G : Set W} (hf : IsClosed F) (he : g '' F = h '' G)
    (hc : ConnectedOver g F) (hn : ConnectedOver (h ≫ v) G) : ConnectedOver (g ≫ v) F := by
  intro K _ _ t
  obtain ⟨a, ha⟩ := square g v t
  obtain ⟨b, hb⟩ := square h v t
  have : IsProper a := MorphismProperty.of_isPullback ha hg
  apply preconnectedOfImage a a.isClosedMap _ (hf.preimage (pullback.fst (g ≫ v) t).continuous)
    (hc.baseChange ha).fibre
  have hi := (hn K t).image b b.continuous.continuousOn
  rw [Scheme.image_preimage_eq_of_isPullback hb] at hi
  rw [Scheme.image_preimage_eq_of_isPullback ha, he]
  exact hi

/-- A proper map out of a Jacobson scheme detects saturation of a closed set
on its closed fibres. -/
theorem ConnectedOver.saturated [JacobsonSpace X] {g : X ⟶ Y}
    (hg : IsProper g) (hc : ConnectedOver g Set.univ) {F : Set X} (hf : IsClosed F)
    (hs : ∀ y : Y, IsClosed ({y} : Set Y) → _root_.IsConnected (g ⁻¹' {y}) →
      (g ⁻¹' {y} ∩ F).Nonempty → g ⁻¹' {y} ⊆ F) :
    g ⁻¹' (g '' F) ⊆ F := by
  intro a ha
  by_contra h
  have hn : ((g ⁻¹' (g '' F)) ∩ Fᶜ).Nonempty := ⟨a, ha, h⟩
  have hl := ((g.isClosedMap F hf).preimage g.continuous).isLocallyClosed.inter
    hf.isOpen_compl.isLocallyClosed
  obtain ⟨x, ⟨⟨w, hw, he⟩, hx⟩, hxc⟩ := nonempty_inter_closedPoints hn hl
  have hy : IsClosed ({g x} : Set Y) := by
    rw [← Set.image_singleton]
    exact g.isClosedMap _ hxc
  have hconn : _root_.IsConnected (g ⁻¹' {g x}) :=
    ⟨⟨x, rfl⟩, by simpa using hc.fibre (g x)⟩
  exact hx (hs (g x) hy hconn ⟨w, he, hw⟩ (show x ∈ g ⁻¹' {g x} from rfl))

/-- A proper map out of a Jacobson scheme detects saturation of a closed set
on its closed fibres. The assertion then survives geometric base change. -/
theorem ConnectedOver.ofClosedFibres [JacobsonSpace X] {g : X ⟶ Y}
    (hg : IsProper g) (hc : ConnectedOver g Set.univ) {F : Set X} (hf : IsClosed F)
    (hs : ∀ y : Y, IsClosed ({y} : Set Y) → _root_.IsConnected (g ⁻¹' {y}) →
      (g ⁻¹' {y} ∩ F).Nonempty → g ⁻¹' {y} ⊆ F) :
    ConnectedOver g F := by
  have hsat := hc.saturated hg hf hs
  intro K _ _ t
  rcases ((pullback.fst g t) ⁻¹' F).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he]
    exact isPreconnected_empty
  have htotal : (pullback.fst g t) ⁻¹' F = Set.univ := by
    refine Set.eq_univ_of_forall fun b => hsat ⟨pullback.fst g t a, ha, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
    exact congrArg (fun x => t x) (Subsingleton.elim (pullback.snd g t a) (pullback.snd g t b))
  rw [htotal]
  simpa using hc K t

end BCHM.BPF
end
end
