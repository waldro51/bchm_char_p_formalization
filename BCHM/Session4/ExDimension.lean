module

public import BCHM.Divisors
public import BCHM.Session2.ResolutionStalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
universe u

namespace BCHM.Session4
variable {k : Type u} [Field k] {X Y W : Variety k}

theorem dimensionOfModification (a : Modification Y X) :
    topologicalKrullDim Y.S = topologicalKrullDim X.S := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism a.f a.projective.1
  exact a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap

/-- The marking of a composite uses the corresponding composition of the
two function field isomorphisms. -/
def composeModification (a : Modification W Y) (b : Modification Y X) : Modification W X where
  f := a.f ≫ b.f
  projective :=
    ⟨IsProjectiveMorphism.comp a.projective.1 b.projective.1,
      by rw [Category.assoc, b.projective.2, a.projective.2]⟩
  pull := b.pull.trans a.pull
  generic := by
    rw [← Category.assoc, a.generic, Category.assoc, b.generic,
      ← Category.assoc, ← Spec.map_comp]
    rfl

theorem modificationEqOfMap (a b : Modification Y X) (h : a.f = b.f) : a = b := by
  have he : CommRingCat.ofHom a.pull.toRingHom = CommRingCat.ofHom b.pull.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [← a.generic, ← b.generic, h]
  have he' : a.pull.toRingHom = b.pull.toRingHom := congrArg CommRingCat.Hom.hom he
  have hp : a.pull = b.pull := by
    ext z
    exact congrArg (fun f : X.F →+* Y.F => f z) he'
  cases a
  cases b
  dsimp only at h hp
  subst_vars
  rfl

theorem pushesComposite (a : Modification W Y) (b : Modification Y X)
    (hx : IsNormal X.S) {M : Divisor W} {N : Divisor Y} {L : Divisor X}
    (hM : PushesTo a M N) (hN : PushesTo b N L) : PushesTo (composeModification a b) M L := by
  intro P Q hQP
  have hcenter : b.f (a.f Q.val) = P.val := hQP
  let R : Prime Y := ⟨a.f Q.val, Resolution.coheight_one b hx _ (by rw [hcenter]; exact P.property)⟩
  exact (hM R Q rfl).trans (hN P R hcenter)

end BCHM.Session4
end
end
