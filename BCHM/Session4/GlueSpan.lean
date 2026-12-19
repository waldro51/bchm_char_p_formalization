module
public import BCHM.Session4.GlueUnique
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.SpanOverBaseSeparated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
open Session3.Open
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
    {R : Quotient π L} {A : LocalStart R} {T : LocalReplacement A}

theorem normalChart {M N : Scheme.{u}} (f : M ⟶ N) [IsOpenImmersion f]
    (hn : IsNormal M) (x : M) : ∃ _h : IsDomain (N.presheaf.stalk (f x)),
      IsIntegrallyClosed (N.presheaf.stalk (f x)) := by
  have : IsIso (f.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.mp
    (inferInstance : IsOpenImmersion f)).2 x
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsDomain (N.presheaf.stalk (f x)) :=
    Function.Injective.isDomain e e.injective
  exact ⟨inferInstance,@IsIntegrallyClosed.of_equiv _ _ _ _ e.symm (hn.stalk_normal x)⟩

/-- Glue the two open immersions along the prescribed puncture. The lift
of the puncture into the old complement is itself open. -/
theorem glueOverMarked (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (T : LocalReplacement A) (agree : A.i ≫ π = A.f ≫ A.j ≫ R.v) :
    ∃ G : Gluing T, IsNormal G.Y ∧ IsProper G.v ∧ G.i ≫ X.toSpec = G.O.toSpec := by
  have := A.openSource.1
  have := A.openBase.1
  have := T.puncture.1
  have := T.puncture.2.1
  let D : X.S.Opens := ⟨(R.I.support : Set X.S)ᶜ,R.I.support.isClosed.isOpen_compl⟩
  have hd : (D : Set X.S).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty T.O.S)
    exact ⟨_,punctureImage T (Set.mem_range_self x)⟩
  let O := openPart X D hd
  let i : O.S ⟶ X.S := D.ι
  have hi : Set.range i = (R.I.support : Set X.S)ᶜ := D.range_ι
  have hsub : Set.range (T.i ≫ A.i) ⊆ Set.range i := by rw [hi]; exact punctureImage T
  let u := IsOpenImmersion.lift i (T.i ≫ A.i) hsub
  have hu : u ≫ i = T.i ≫ A.i := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (u ≫ i) := by rw [hu]; infer_instance
  have : IsOpenImmersion u := IsOpenImmersion.of_comp u i
  let Y := SpanGlue.glued u T.j
  let j := SpanGlue.ι₁ u T.j
  let t := SpanGlue.ι₂ u T.j
  have he : u ≫ i ≫ π = T.j ≫ T.v ≫ A.j ≫ R.v := by
    rw [← Category.assoc,hu,Category.assoc,agree,← Category.assoc T.i,
      T.puncture.2.2.1,Category.assoc]
  let v : Y ⟶ U.S := SpanGlue.desc u T.j (i ≫ π) (T.v ≫ A.j ≫ R.v) he
  have hv : Set.range j ∪ Set.range t = Set.univ :=
    Set.eq_univ_of_forall (SpanGlue.ι_jointly_surjective u T.j)
  let G : Gluing T := ⟨Y,v,O,i,j,t,⟨inferInstance,inferInstance,inferInstance⟩,
    ⟨(SpanGlue.ι₁_desc u T.j _ _ he).symm,SpanGlue.ι₂_desc u T.j _ _ he⟩,
    hv,hi,u,hu,SpanGlue.isPullback_ι u T.j⟩
  refine ⟨G,?_,?_,rfl⟩
  · apply (isNormal_iff_stalk_normal Y).mpr
    intro y
    rcases SpanGlue.ι_jointly_surjective u T.j y with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact normalChart j (normalOpenPart X hx D) x
    · exact normalChart t T.pair.1.1.1 x
  · have := isProper_of_isProjectiveMorphism _ hπ.1
    have := isProper_of_isProjectiveMorphism _ R.projective.1
    have := isProper_of_isProjectiveMorphism _ T.proper.1.1
    have : LocallyOfFiniteType v := SpanGlue.locallyOfFiniteType_desc u T.j _ _ he
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian v
    have := O.compact
    have := T.T.compact
    have : CompactSpace Y := SpanGlue.compactSpace_glued u T.j
    have : AlgebraicGeometry.IsNoetherian Y := {}
    exact IsProper.of_valuativeCriterion v
      (ValuativeCriterion.iff.mpr ⟨existence G hπ agree,uniqueness G hπ agree⟩)

theorem glueOver (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (T : LocalReplacement A) (agree : A.i ≫ π = A.f ≫ A.j ≫ R.v) :
    ∃ G : Gluing T, IsNormal G.Y ∧ IsProper G.v := by
  obtain ⟨G,hn,hp,_⟩ := glueOverMarked hx hπ T agree
  exact ⟨G,hn,hp⟩

end BCHM.BPF.Patch
end
