module

public import BCHM.Session4.PatchGeneric

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X U W : Variety k}
    {π : X.S ⟶ U.S} {L : Divisor X} {R : Quotient π L} {A : LocalStart R}

set_option maxHeartbeats 650000 in
/-- The divisorial valuations above the old fibre have centres on the
new fibre. This uses properness over the local base. -/
theorem newCentre (T : LocalReplacement A) (r : Modification W X) (hw : IsNormal W.S)
    (P : Prime W) (hp : r.f P.val ∈ R.I.support) :
    ∃ y ∈ support T.S, Centre (across T r) P y := by
  let D := W.S.presheaf.stalk P.val
  let x : Spec D := IsLocalRing.closedPoint D
  have hdomain : IsDomain D := inferInstanceAs (IsDomain (W.S.presheaf.stalk P.val))
  have hdvr : IsDiscreteValuationRing D := primeStalkDVR hw P
  have := A.openSource.1
  have : IsProper T.v := isProper_of_isProjectiveMorphism _ T.proper.1.1
  let g := W.S.fromSpecStalk P.val ≫ r.f
  have hg : g x = r.f P.val := by
    unfold g
    rw [Scheme.Hom.comp_apply]
    erw [Scheme.fromSpecStalk_closedPoint]
  obtain ⟨a,ha⟩ := liftLocal A.i g (show g x ∈ Set.range A.i from hg.symm ▸ centreOpen A hp)
  have hc : A.f (a x) = A.z := by
    apply (centreIff A _).mp
    rw [← Scheme.Hom.comp_apply,ha,hg]
    exact hp
  have hgen : genericInclusion D W.F ≫ a = genericMap A.X₀ (localField A r.pull) := by
    rw [← cancel_mono A.i,Category.assoc,ha,genericSource]
    unfold g
    rw [← Category.assoc,genericMap_stalk,genericMap_refl]
    exact r.generic
  have he : genericMap T.T (across T r) ≫ T.v = genericInclusion D W.F ≫ a ≫ A.f := by
    rw [← Category.assoc,hgen,genericOverlap T]
    rfl
  obtain ⟨b,hb,hb'⟩ := extend D W.F T.v _ _ he
  refine ⟨b x,?_,centreOfMap _ _ b hb⟩
  rw [T.fibre.2.2.1]
  change T.v (b x) = A.z
  rw [← Scheme.Hom.comp_apply,hb',Scheme.Hom.comp_apply,hc]

set_option maxHeartbeats 650000 in
/-- In the reverse direction a prime of the new fibre first lifts to
the old source, then to the normalized blowup. -/
theorem oldCentre (T : LocalReplacement A) (r : Modification W X)
    (P : Prime T.T) (hp : P.val ∈ support T.S) :
    ∃ (w : W.S) (x : A.X₀.S), r.f w = A.i x ∧ A.f x = A.z ∧
      Centre (across T r).symm P w := by
  let D := T.T.S.presheaf.stalk P.val
  let z : Spec D := IsLocalRing.closedPoint D
  have hdomain : IsDomain D := inferInstanceAs (IsDomain (T.T.S.presheaf.stalk P.val))
  have hdvr : IsDiscreteValuationRing D := primeStalkDVR T.pair.1.1.1 P
  have : IsProper A.f := isProper_of_isProjectiveMorphism _ A.original.1.1.1
  have : IsProper r.f := isProper_of_isProjectiveMorphism _ r.projective.1
  let g := T.T.S.fromSpecStalk P.val ≫ T.v
  have hg : g z = A.z := by
    unfold g
    rw [Scheme.Hom.comp_apply]
    erw [Scheme.fromSpecStalk_closedPoint]
    exact (show P.val ∈ T.v ⁻¹' {A.z} from T.fibre.2.2.1 ▸ hp)
  have he : genericMap A.X₀ (localField A (identify T)) ≫ A.f = genericInclusion D T.T.F ≫ g := by
    unfold g
    rw [genericOverlap T,← Category.assoc,genericMap_stalk,
      RingEquiv.symm_trans_self]
  obtain ⟨a,ha,ha'⟩ := extend D T.T.F A.f _ _ he
  have he' : genericMap W (across T r).symm ≫ r.f = genericInclusion D T.T.F ≫ a ≫ A.i := by
    rw [← Category.assoc,ha,genericSource]
    exact genericMap_comp r.f r.pull r.generic _ _ (across_inverse T r)
  obtain ⟨b,hb,hb'⟩ := extend D T.T.F r.f _ _ he'
  refine ⟨b z,a z,?_,?_,centreOfMap _ _ b hb⟩
  · rw [← Scheme.Hom.comp_apply,hb',Scheme.Hom.comp_apply]
  · rw [← Scheme.Hom.comp_apply,ha',hg]

end BCHM.BPF.Patch
end
