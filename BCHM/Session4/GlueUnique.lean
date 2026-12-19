module
public import BCHM.Session4.GlueExist

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
    {R : Quotient π L} {A : LocalStart R} {T : LocalReplacement A}
    (G : Gluing T) (V F : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F]

theorem cross (hπ : ProjectiveOver π)
    (agree : A.i ≫ π = A.f ≫ A.j ≫ R.v)
    (a : Spec (CommRingCat.of V) ⟶ G.O.S) (b : Spec (CommRingCat.of V) ⟶ T.T.S)
    (he : genericInclusion V F ≫ a ≫ G.j = genericInclusion V F ≫ b ≫ G.t)
    (hf : a ≫ G.j ≫ G.v = b ≫ G.t ≫ G.v) : a ≫ G.j = b ≫ G.t := by
  have := isProper_of_isProjectiveMorphism _ hπ.1
  have := isProper_of_isProjectiveMorphism _ T.proper.1.1
  have := isProper_of_isProjectiveMorphism _ A.original.1.1.1
  have := G.openMaps.1
  have := A.openSource.1
  have := T.puncture.1
  obtain ⟨u,hu,hs⟩ := G.overlap
  let η := genericInclusion V F
  let c := hs.lift (η ≫ a) (η ≫ b) (by rw [Category.assoc,Category.assoc]; exact he)
  have ha : c ≫ u = η ≫ a := hs.lift_fst _ _ _
  have hb : c ≫ T.j = η ≫ b := hs.lift_snd _ _ _
  obtain ⟨d,hd,hd'⟩ := extend V F A.f (c ≫ T.i) (b ≫ T.v)
    (by rw [Category.assoc,T.puncture.2.2.1,← Category.assoc,hb,Category.assoc])
  have hi : d ≫ A.i = a ≫ G.i := by
    apply unique V F π
    · rw [← Category.assoc,hd,Category.assoc,← hu,← Category.assoc,ha,Category.assoc]
    · rw [Category.assoc,agree,← Category.assoc,hd',Category.assoc,
        ← G.maps.2,← hf,← G.maps.1,Category.assoc]
  obtain ⟨e,he'⟩ := liftComplement G d (by
    rw [hi]
    rintro _ ⟨y,rfl⟩
    exact ⟨a y,rfl⟩)
  have hm : e ≫ u = a := by rw [← cancel_mono G.i,Category.assoc,hu,← Category.assoc,he',hi]
  have hn : e ≫ T.j = b := by
    apply unique V F T.v
    · have hh : η ≫ e = c := by rw [← cancel_mono T.i,Category.assoc,he',hd]
      rw [← Category.assoc,hh,hb]
    · rw [Category.assoc,← T.puncture.2.2.1,← Category.assoc,he',hd']
  rw [← hm,← hn,Category.assoc,Category.assoc,hs.w]

theorem factorTrait (a : Spec (CommRingCat.of V) ⟶ G.Y) :
    (∃ g, g ≫ G.j = a) ∨ (∃ g, g ≫ G.t = a) := by
  have := G.openMaps.2.1
  have := G.openMaps.2.2
  have h : a (IsLocalRing.closedPoint V) ∈ Set.range G.j ∪ Set.range G.t :=
    G.cover.symm ▸ Set.mem_univ _
  exact h.imp (intoChart V G.j a) (intoChart V G.t a)

theorem uniqueness (hπ : ProjectiveOver π)
    (agree : A.i ≫ π = A.f ≫ A.j ≫ R.v) : ValuativeCriterion.Uniqueness G.v := by
  intro S
  have := isProper_of_isProjectiveMorphism _ hπ.1
  have := isProper_of_isProjectiveMorphism _ R.projective.1
  have := isProper_of_isProjectiveMorphism _ T.proper.1.1
  have := A.openBase.1
  have := G.openMaps.1
  have := G.openMaps.2.1
  have := G.openMaps.2.2
  have : IsSeparated (G.j ≫ G.v) := by rw [← G.maps.1]; infer_instance
  have : IsSeparated (G.t ≫ G.v) := by rw [G.maps.2]; infer_instance
  constructor
  rintro ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
  ext : 1
  have he := ha.trans hb.symm
  have hf := ha'.trans hb'.symm
  rcases factorTrait G S.R a with ⟨c,rfl⟩|⟨c,rfl⟩ <;>
    rcases factorTrait G S.R b with ⟨d,rfl⟩|⟨d,rfl⟩ <;>
    rw [Category.assoc,Category.assoc] at hf
  · have : c = d := unique S.R S.K (G.j ≫ G.v) c d (by
      rw [← Category.assoc,← Category.assoc] at he
      exact (cancel_mono G.j).mp he) hf
    exact congrArg (· ≫ G.j) this
  · exact cross G S.R S.K hπ agree c d he hf
  · exact (cross G S.R S.K hπ agree d c he.symm hf.symm).symm
  · have : c = d := unique S.R S.K (G.t ≫ G.v) c d (by
      rw [← Category.assoc,← Category.assoc] at he
      exact (cancel_mono G.t).mp he) hf
    exact congrArg (· ≫ G.t) this

end BCHM.BPF.Patch
end
