module

public import BCHM.Session4.PatchGeneric
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper
import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.Patch
variable {k : Type u} [Field k] {X Y W O : Variety k}

theorem separatedVariety (X : Variety k) : X.S.IsSeparated := by
  obtain ⟨n,a,_,ha,eq⟩ := X.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [Scheme.isSeparated_iff,← terminal.comp_from X.toSpec,← eq]
  infer_instance

private theorem stalkDominant (x : W.S) :
    IsDominant (genericInclusion (W.S.presheaf.stalk x) W.F) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (algebraMap (W.S.presheaf.stalk x) W.F))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot (algebraMap (W.S.presheaf.stalk x) W.F)).mp
      (FaithfulSMul.algebraMap_injective _ _)]
  exact bot_le

/-- The graph of a birational identification agrees with it at every
point over its domain. Checking the maps on each local scheme avoids
a choice of projective compactification of the common open. -/
theorem agreeOnChart (i : O.S ⟶ X.S) (j : O.S ⟶ Y.S) [IsOpenImmersion i]
    (a : W.S ⟶ X.S) (b : W.S ⟶ Y.S) (e : Spec W.S.functionField ⟶ O.S)
    (he : e ≫ i = W.S.fromSpecStalk (genericPoint W.S) ≫ a)
    (hf : e ≫ j = W.S.fromSpecStalk (genericPoint W.S) ≫ b)
    (w : W.S) (x : O.S) (hw : a w = i x) : b w = j x := by
  have := separatedVariety Y
  let D := W.S.presheaf.stalk w
  let z : Spec D := IsLocalRing.closedPoint D
  let g := W.S.fromSpecStalk w
  have hg : g z = w := Scheme.fromSpecStalk_closedPoint
  obtain ⟨l,hl⟩ := liftLocal i (g ≫ a) ⟨x,by change i x = (g ≫ a) z; rw [Scheme.Hom.comp_apply,hg,hw]⟩
  have hz : l z = x := by
    apply i.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,hl,Scheme.Hom.comp_apply,hg,hw]
  let v := genericInclusion D W.F
  have hv : v ≫ g = W.S.fromSpecStalk (genericPoint W.S) :=
    (genericMap_stalk W w).trans (genericMap_refl W)
  have heq : v ≫ l = e := by
    rw [← cancel_mono i,Category.assoc,hl,← Category.assoc,hv,he]
  have hdom : IsDominant v := stalkDominant (W := W) w
  have hb : g ≫ b = l ≫ j := by
    apply ext_of_isDominant v
    rw [← Category.assoc,hv,← Category.assoc,heq,hf]
  have h := congrArg (fun u : Spec D ⟶ Y.S => u z) hb
  rwa [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hg,hz] at h

end BCHM.BPF.Patch
end
