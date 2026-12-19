module

public import BCHM.Session2.ResolutionBlowup
public import BCHM.Session2.ResolutionStalk
public import BCHM.Session4.FibreDimensions
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.InverseImageCentre

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X U T B Y : Variety k}

theorem flatPullbackProjection (f : T.S ⟶ B.S) [Flat f]
    (q : Modification Y B) (V : B.S.Opens) (hi : IsIso (q.f ∣_ V))
    (ht : (f ⁻¹ᵁ V : Set T.S).Nonempty) :
    AlgebraicGeometry.IsIntegral (pullback f q.f) ∧
      IsIso (pullback.fst f q.f ∣_ f ⁻¹ᵁ V) ∧ IsBirational (pullback.fst f q.f) := by
  let p := pullback.fst f q.f
  let g := pullback.snd f q.f
  let D := f ⁻¹ᵁ V
  have hp : IsIso (p ∣_ D) := by
    have h := (isPullback_morphismRestrict p D).paste_vert (IsPullback.of_hasPullback f q.f)
    unfold D at h
    rw [← morphismRestrict_ι] at h
    exact (h.of_bot' (isPullback_morphismRestrict q.f V)).isIso_fst_of_isIso hi
  have : Nonempty D.toScheme := Set.nonempty_coe_sort.mpr ht
  have := isIntegral_of_isOpenImmersion D.ι
  let A := p ⁻¹ᵁ D
  have : Nonempty A.toScheme := ⟨(inv (p ∣_ D)) (Classical.arbitrary D.toScheme)⟩
  have : AlgebraicGeometry.IsIntegral A.toScheme := isIntegral_of_isOpenImmersion (p ∣_ D)
  let O := q.f ⁻¹ᵁ V
  have ho : A = g ⁻¹ᵁ O := by
    unfold A D O p g
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
  have hO : (O : Set Y.S).Nonempty := by
    obtain ⟨z,hz⟩ := ht
    obtain ⟨y,hy⟩ := Resolution.surjective q (f z)
    exact ⟨y,by change q.f y ∈ V; rwa [hy]⟩
  have : IsDominant O.ι := ⟨by rw [DenseRange,O.range_ι];exact O.isOpen.dense hO⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant O.ι
  have := Y.compact
  have : AlgebraicGeometry.IsNoetherian Y.S := {}
  have : NoetherianSpace O.toScheme := NoetherianSpace.set (O : Set Y.S)
  have : QuasiCompact O.ι := quasiCompact_of_compactSpace _
  have hd : IsSchemeTheoreticallyDominant A.ι := by
    rw [ho]
    exact IsSchemeTheoreticallyDominant.of_isPullback (isPullback_morphismRestrict g O)
  have := isProper_of_isProjectiveMorphism _ q.projective.1
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := T.compact
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : AlgebraicGeometry.IsNoetherian (pullback f q.f) := {}
  have : NoetherianSpace A.toScheme := NoetherianSpace.set (A : Set ↥(pullback f q.f))
  have : QuasiCompact A.ι := quasiCompact_of_compactSpace _
  have := IsSchemeTheoreticallyDominant.isReduced A.ι
  have : IrreducibleSpace ↥(pullback f q.f) := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set ↥(pullback f q.f))
    rw [← A.ι.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ A.toScheme).image A.ι A.ι.continuous.continuousOn).closure
  have := isIntegral_of_irreducibleSpace_of_isReduced (pullback f q.f)
  refine ⟨this,hp,?_⟩
  apply isBirational_of_isIso_morphismRestrict p D hp
  · rw [genericPoints_eq_singleton]
    rintro _ (rfl : _ = genericPoint _)
    exact (genericPoint_specializes (Classical.arbitrary A.toScheme).val).mem_open A.isOpen
      (Classical.arbitrary A.toScheme).property
  · rw [genericPoints_eq_singleton]
    rintro _ (rfl : _ = genericPoint _)
    exact (genericPoint_specializes (Classical.arbitrary D.toScheme).val).mem_open D.isOpen
      (Classical.arbitrary D.toScheme).property

theorem baseChangeGraph {X U B Y T : Scheme.{u}}
    (π : X ⟶ U) (b : B ⟶ U) (a : T ⟶ X) (f : T ⟶ B) (h : a ≫ π = f ≫ b)
    (hi : IsClosedImmersion (pullback.lift a f h)) (q : Y ⟶ B) :
    ∃ e : (pullback.fst f q ≫ a) ≫ π = pullback.snd f q ≫ q ≫ b,
      IsClosedImmersion (pullback.lift (pullback.fst f q ≫ a) (pullback.snd f q) e) := by
  have e : (pullback.fst f q ≫ a) ≫ π = pullback.snd f q ≫ q ≫ b := by
    rw [Category.assoc,h,← Category.assoc,pullback.condition,Category.assoc]
  let m := pullback.lift a f h
  let m' := pullback.lift (pullback.fst f q ≫ a) (pullback.snd f q) e
  let d := pullback.lift (pullback.fst π (q ≫ b)) (pullback.snd π (q ≫ b) ≫ q)
    (show pullback.fst π (q ≫ b) ≫ π = (pullback.snd π (q ≫ b) ≫ q) ≫ b by
      rw [Category.assoc,pullback.condition])
  have hd : IsPullback (pullback.snd π (q ≫ b)) d q (pullback.snd π b) := by
    refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
      (IsPullback.of_hasPullback π b).flip
    dsimp only [d]
    rw [pullback.lift_fst]
    exact (IsPullback.of_hasPullback _ _).flip
  have hh : IsPullback (pullback.fst f q) m' m d := by
    refine IsPullback.of_bot ?_ ?_ hd.flip
    · dsimp only [m,m']
      rw [pullback.lift_snd,pullback.lift_snd]
      exact IsPullback.of_hasPullback _ _
    · apply pullback.hom_ext
      · simp [m,m',d]
      · simp [m,m',d,pullback.condition]
  exact ⟨e,MorphismProperty.of_isPullback hh hi⟩

end BCHM.Session4
end
end
