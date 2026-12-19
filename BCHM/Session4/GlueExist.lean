module
public import BCHM.Session4.GlueLift

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S} {L : Divisor X}
    {R : Quotient π L} {A : LocalStart R} {T : LocalReplacement A}
    (G : Gluing T) (V F : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F]

theorem liftComplement {S : Scheme.{u}} (g : S ⟶ A.X₀.S)
    (h : Set.range (g ≫ A.i) ⊆ Set.range G.i) : ∃ a, a ≫ T.i = g := by
  have := T.puncture.1
  have hi : Set.range g ⊆ Set.range T.i := by
    rw [T.puncture.2.2.2.1]
    rintro _ ⟨x,rfl⟩
    have h' := h (Set.mem_range_self x)
    rw [G.original] at h'
    exact fun he => h' ((centreIff A _).mpr he)
  exact ⟨_,IsOpenImmersion.lift_fac T.i g hi⟩

/-- If the generic point is in the old complement, first specialize on
the original proper variety. When the limit is in the centre, the whole
trait is in the local chart and the new proper model gives the lift. -/
theorem extendOriginal (hπ : ProjectiveOver π)
    (agree : A.i ≫ π = A.f ≫ A.j ≫ R.v)
    (g : Spec (CommRingCat.of F) ⟶ G.O.S) (b : Spec (CommRingCat.of V) ⟶ U.S)
    (he : g ≫ G.j ≫ G.v = genericInclusion V F ≫ b) :
    ∃ c, genericInclusion V F ≫ c = g ≫ G.j ∧ c ≫ G.v = b := by
  have := isProper_of_isProjectiveMorphism _ hπ.1
  have := G.openMaps.1
  have := A.openSource.1
  have := isProper_of_isProjectiveMorphism _ T.proper.1.1
  obtain ⟨a,ha,ha'⟩ := extend V F π (g ≫ G.i) b (by rw [Category.assoc,G.maps.1,he])
  by_cases hc : a (IsLocalRing.closedPoint V) ∈ R.I.support
  · obtain ⟨d,rfl⟩ := intoChart V A.i a (centreOpen A hc)
    have hx : Set.range ((genericInclusion V F ≫ d) ≫ A.i) ⊆ Set.range G.i := by
      rw [Category.assoc,ha]
      rintro _ ⟨x,rfl⟩
      exact ⟨g x,rfl⟩
    obtain ⟨u,hu⟩ := liftComplement G (genericInclusion V F ≫ d) hx
    obtain ⟨e,he'₁,he'₂⟩ := extend V F T.v (u ≫ T.j) (d ≫ A.f) (by
      rw [Category.assoc,← T.puncture.2.2.1,← Category.assoc,hu,Category.assoc])
    obtain ⟨m,hm,hs⟩ := G.overlap
    have hmg : u ≫ m = g := by
      rw [← cancel_mono G.i,Category.assoc,hm,← Category.assoc,hu,Category.assoc,ha]
    refine ⟨e ≫ G.t,?_,?_⟩
    · rw [← Category.assoc,he'₁,Category.assoc,← hs.w,← Category.assoc,hmg]
    · rw [Category.assoc,G.maps.2,← Category.assoc,he'₂,Category.assoc,← agree,
        ← Category.assoc,ha']
  · obtain ⟨d,rfl⟩ := intoChart V G.i a (by rw [G.original]; exact hc)
    refine ⟨d ≫ G.j,?_,?_⟩
    · rw [← Category.assoc] at ha ⊢
      rw [(cancel_mono G.i).mp ha]
    · rw [Category.assoc,← G.maps.1,← Category.assoc,ha']

/-- A generic point on the new special fibre stays there on the old
proper base. Every other generic point lies on the identified puncture. -/
theorem existence (hπ : ProjectiveOver π)
    (agree : A.i ≫ π = A.f ≫ A.j ≫ R.v) : ValuativeCriterion.Existence G.v := by
  intro S
  let x := IsLocalRing.closedPoint S.K
  have := G.openMaps.2.1
  have := G.openMaps.2.2
  have := A.openBase.1
  have := T.puncture.2.1
  have := isProper_of_isProjectiveMorphism _ T.proper.1.1
  have := isProper_of_isProjectiveMorphism _ R.projective.1
  have horig (h : S.i₁ x ∈ Set.range G.j) : S.commSq.HasLift := by
    obtain ⟨g,hg⟩ := fieldChart S.K G.j S.i₁ h
    obtain ⟨a,ha,ha'⟩ := extendOriginal G S.R S.K hπ agree g S.i₂
      (by rw [← Category.assoc,hg]; exact S.commSq.w)
    exact ⟨⟨⟨a,ha.trans hg,ha'⟩⟩⟩
  have hcov : S.i₁ x ∈ Set.range G.j ∪ Set.range G.t := G.cover.symm ▸ Set.mem_univ _
  rcases hcov with ho|ht
  · exact horig ho
  obtain ⟨g,hg⟩ := fieldChart S.K G.t S.i₁ ht
  by_cases hm : g x ∈ Set.range T.j
  · apply horig
    obtain ⟨w,hw⟩ := hm
    obtain ⟨u,_,hu⟩ := G.overlap
    refine ⟨u w,?_⟩
    rw [← Scheme.Hom.comp_apply,hu.w,Scheme.Hom.comp_apply,hw]
    change (g ≫ G.t) x = _
    rw [hg]
  rw [T.puncture.2.2.2.2,T.fibre.2.2.1,Set.notMem_compl_iff] at hm
  have hz : T.v (g x) = A.z := hm
  obtain ⟨a,ha,ha'⟩ := extend S.R S.K R.v (g ≫ T.v ≫ A.j) S.i₂
    (by rw [Category.assoc,Category.assoc,← G.maps.2,← Category.assoc,hg]; exact S.commSq.w)
  have hclosed : a (IsLocalRing.closedPoint S.R) = R.z := by
    let y := genericInclusion S.R S.K x
    have hy : y ⤳ IsLocalRing.closedPoint S.R :=
      (PrimeSpectrum.le_iff_specializes _ _).mp (IsLocalRing.le_maximalIdeal y.isPrime.ne_top)
    exact (hy.map a.continuous).mem_closed R.closed (by
      change (genericInclusion S.R S.K ≫ a) x = R.z
      rw [ha]
      change A.j (T.v (g x)) = R.z
      rw [hz,A.centre])
  obtain ⟨d,rfl⟩ := intoChart S.R A.j a ⟨A.z,A.centre.trans hclosed.symm⟩
  obtain ⟨e,he,he'⟩ := extend S.R S.K T.v g d (by
    rw [← cancel_mono A.j,Category.assoc,Category.assoc,ha])
  refine ⟨⟨⟨e ≫ G.t,?_,?_⟩⟩⟩
  · rw [← Category.assoc,he,hg]
  · rw [Category.assoc,G.maps.2,← Category.assoc,he',← Category.assoc,ha']

end BCHM.BPF.Patch
end
