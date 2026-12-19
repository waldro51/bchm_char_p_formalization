module
public import BCHM.Session3.RankDegrees
import BCHM.Session3.NormalBase
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.StageFibreCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A line bundle ample over the original base on every closed parameter
fibre stays ample over the base after extending constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Stacks.Ample Stacks.RelativeAmple Stacks.RelativeVeryAmple
open Stacks.AmpleLocallyClosed (pullbackModule)
open Stacks.RelativeAmpleBaseChange (pullbackModuleCompIso pullbackModuleCongr)
open scoped Classical
universe u
namespace BCHM.Session3.Rank
open Session1 Foundations.Rational
variable {k K : Type u} [Field k] [Field K] {X W : Variety k} {Y Z : Variety K}
  {π : X.S ⟶ W.S} {ρ : Y.S ⟶ Z.S}

variable [IsAlgClosed k]

attribute [local instance] LineStage.finite

theorem factors_at_closed {V T : Scheme.{u}} {p : V ⟶ W.S} {q : V ⟶ T}
    {d : T ⟶ Spec (.of k)} [LocallyOfFiniteType d] (sq : IsPullback p q W.toSpec d)
    (y : closedPoints T) (w : V) (hw : q w = y.val) :
    (V.fromSpecResidueField w ≫ p) ≫ sectionAt sq y = V.fromSpecResidueField w := by
  apply sq.hom_ext
  · rw [Category.assoc,sectionAt_fst,Category.comp_id]
  · let u := pointOfClosedPoint d y.val (show IsClosed {y.val} from y.property)
    have hu : T.fromSpecResidueField y.val ≫ d ≫ u = T.fromSpecResidueField y.val := by
      rw [← Category.assoc,← SpecMap_residueFieldIsoBase_inv d y.val (show IsClosed {y.val} from y.property)]
      simp only [u,pointOfClosedPoint,← Category.assoc,← Spec.map_comp,Iso.hom_inv_id,
        Spec.map_id,Category.id_comp]
    have hu' : ∀ v : T, v = y.val → T.fromSpecResidueField v ≫ d ≫ u =
        T.fromSpecResidueField v := by rintro v rfl;exact hu
    rw [Category.assoc,sectionAt_snd,Category.assoc,← Category.assoc p,sq.w,Category.assoc,
      ← Category.assoc,← q.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc,hu' _ hw]

set_option maxHeartbeats 800000 in
theorem spread_relative (hopen : FibreOpen.{u}) (hπ : ProjectiveOver π)
    (e : k →+* K) (i : Y.S ⟶ X.S) (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ)
    {L : Y.S.Modules} (R : LineStage e i L) (M : R.V.Modules) [IsInvertibleModule R.V M]
    (hs : ∀ y : closedPoints R.T,
      IsRelativelyAmple π (pullbackModule (sectionAt R.square y) M)) :
    IsRelativelyAmple ρ (pullbackModule R.a M) := by
  have := R.finite
  have := R.compact
  have := LocallyOfFiniteType.jacobsonSpace R.d
  have := LocallyOfFiniteType.isLocallyNoetherian R.d
  have : AlgebraicGeometry.IsNoetherian R.T := {}
  let B := pullback W.toSpec R.d
  let w : B ⟶ W.S := pullback.fst _ _
  let q : B ⟶ R.T := pullback.snd _ _
  have sq : IsPullback w q W.toSpec R.d := IsPullback.of_hasPullback _ _
  have := W.locallyFiniteType
  have : LocallyOfFiniteType q := inferInstanceAs (LocallyOfFiniteType (pullback.snd W.toSpec R.d))
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian q
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  have : QuasiCompact W.toSpec := quasiCompact_of_compactSpace _
  have : QuasiCompact q := inferInstanceAs (QuasiCompact (pullback.snd W.toSpec R.d))
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace q
  have : AlgebraicGeometry.IsNoetherian B := {}
  let g : R.V ⟶ B := sq.lift (R.p ≫ π) R.t (by rw [Category.assoc,hπ.2,R.square.w])
  have gw : g ≫ w = R.p ≫ π := by simp [g]
  have gq : g ≫ q = R.t := by simp [g]
  have sg : IsPullback R.p g π w := by
    apply IsPullback.of_bot _ gw.symm sq
    rw [gq,hπ.2]
    exact R.square
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sg
    (isProper_of_isProjectiveMorphism π hπ.1)
  let b : Z.S ⟶ B := sq.lift j (Z.toSpec ≫ R.u) (by rw [Category.assoc,R.under,hj.w])
  have bw : b ≫ w = j := by simp [b]
  have bq : b ≫ q = Z.toSpec ≫ R.u := by simp [b]
  have sc : IsPullback R.a ρ g b := by
    have hc : R.a ≫ g = ρ ≫ b := by
      apply sq.hom_ext
      · rw [Category.assoc,gw,← Category.assoc,R.fst,he,Category.assoc,bw]
      · rw [Category.assoc,gq,R.snd,Category.assoc,bq,← Category.assoc,hp.2]
    apply IsPullback.of_right _ hc sg
    rw [R.fst,bw]
    apply IsPullback.of_bot _ he hj
    rw [hp.2,hπ.2]
    exact hi
  have : IsProper ρ := isProper_of_isProjectiveMorphism _ hp.1
  apply relative_of_image sc inferInstance M
  have := LocallyOfFiniteType.jacobsonSpace q
  intro x
  by_contra hn
  obtain ⟨z,hz,hcl⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty (b x)).closure isClosed_closure.isLocallyClosed
  let y : closedPoints R.T := ⟨q z,q.closedPoints_subset_preimage_closedPoints hcl⟩
  have hinner : sectionAt R.square y ≫ g = π ≫ sectionAt sq y := by
    apply sq.hom_ext
    · simp [gw]
    · rw [Category.assoc,gq,sectionAt_snd,Category.assoc,sectionAt_snd,
        ← Category.assoc,hπ.2]
  have hpb : IsPullback (sectionAt R.square y) π g (sectionAt sq y) := by
    apply IsPullback.of_right _ hinner sg
    rw [sectionAt_fst,sectionAt_fst]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hm := hopen g M z (fibre_of_factor hpb _ _ (factors_at_closed sq y z rfl) M (hs y))
  exact hn ((specializes_iff_mem_closure.mpr hz).mem_open (open_ampleLocus g M) hm)

end BCHM.Session3.Rank
end
