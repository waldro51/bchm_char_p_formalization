module
public import BCHM.Session3.RankSection
import BCHM.Session3.NormalBase
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.StageFibreCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Passage of the rank-one alternative from the ground field to the
geometric generic fibre of an affine finite type parameter scheme. -/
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

structure LineStage (e : k →+* K) (i : Y.S ⟶ X.S) (L : Y.S.Modules) where
  T : Scheme.{u}
  d : T ⟶ Spec (.of k)
  finite : LocallyOfFiniteType d
  compact : CompactSpace T
  irreducible : IrreducibleSpace T
  V : Scheme.{u}
  p : V ⟶ X.S
  t : V ⟶ T
  square : IsPullback p t X.toSpec d
  u : Spec (.of K) ⟶ T
  under : u ≫ d = Spec.map (CommRingCat.ofHom e)
  a : Y.S ⟶ V
  fst : a ≫ p = i
  snd : a ≫ t = Y.toSpec ≫ u
  M : V.Modules
  line : IsInvertibleModule V M
  iso : pullbackModule a M ≅ L

variable [IsAlgClosed k]

def FibreOpen : Prop :=
  ∀ {A B : Scheme.{u}} (g : A ⟶ B) [IsProper g] [AlgebraicGeometry.IsNoetherian B]
    (L : A.Modules) [IsInvertibleModule A L] (w : B),
    IsAmple (g.fiber w) (pullbackModule (g.fiberι w) L) → w ∈ ampleLocus g L

set_option maxHeartbeats 800000 in
theorem spread_alternative (hopen : FibreOpen.{u}) (hπ : ProjectiveOver π)
    (e : k →+* K) (i : Y.S ⟶ X.S) (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ)
    (desc : ∀ L : Y.S.Modules, IsInvertibleModule Y.S L → Nonempty (LineStage e i L))
    (H : X.S.Modules) [IsInvertibleModule X.S H] (ha : Alternative π H) :
    Alternative ρ (pullbackModule i H) := by
  intro L J hL hJ hprod
  obtain ⟨R⟩ := desc L hL
  have := R.line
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
  obtain ⟨N,hN,⟨eN⟩⟩ := complement_exists R.M (pullbackModule R.p H)
  let t := R.u (IsLocalRing.closedPoint K)
  have ht (x : Z.S) : b x ∈ q ⁻¹' ({t} : Set R.T) := by
    change (b ≫ q) x = t
    rw [bq]
    exact congrArg R.u.base (Subsingleton.elim _ _)
  have : IsProper ρ := isProper_of_isProjectiveMorphism _ hp.1
  have pull (M : R.V.Modules) [IsInvertibleModule R.V M] (h : q ⁻¹' {t} ⊆ ampleLocus g M) :
      IsRelativelyAmple ρ (pullbackModule R.a M) :=
    relative_of_image sc inferInstance M (fun x => h (ht x))
  rcases alternative_in_family sq sg ha R.M N eN (hopen g) t with h|h
  · exact .inl ((isRelativelyAmple_congr _ _ _ R.iso).mp (pull R.M h))
  · have eH := (pullbackModuleCompIso R.a R.p H).symm ≪≫ pullbackModuleCongr R.fst H
    have eJ : pullbackModule R.a N ≅ J := cancel_tensor
      (M := L) (complement_baseChange R.a eN R.iso eH ≪≫ hprod.symm)
    exact .inr ((isRelativelyAmple_congr _ _ _ eJ).mp (pull N h))

theorem rank_of_spread [IsAlgClosed K] (hopen : FibreOpen.{u}) (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hr : RankOne π)
    (e : k →+* K) (i : Y.S ⟶ X.S) (j : Z.S ⟶ W.S)
    (hi : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hj : IsPullback j Z.toSpec W.toSpec (Spec.map (CommRingCat.ofHom e)))
    (he : i ≫ π = ρ ≫ j) (hp : ProjectiveOver ρ)
    (desc : ∀ L : Y.S.Modules, IsInvertibleModule Y.S L → Nonempty (LineStage e i L)) :
    RankOne ρ := by
  obtain ⟨H,hH,_⟩ := effectiveAmple hx hπ
  have : IsInvertibleModule X.S (sheaf hx H) :=
    (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible _ _ _).mp
      (invertible hx H hH.1)
  have h := spread_alternative hopen hπ e i j hi hj he hp desc _ (alternative hx hπ hr hH)
  have hy := Specialization.normal_base e i hi hx
  have : IsInvertibleModule Y.S (pullbackModule i (sheaf hx H)) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback i (sheaf hx H)
  exact rank hy hp (vertical hπ hr e i j hi hj he hp)
    (proportional_of_no_mixed hy (no_mixed_of_alternative hy hp _ h))

end BCHM.Session3.Rank
end
