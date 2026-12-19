module

public import BCHM.Session1.DualChange
public import BCHM.Session1.Ordinary
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The new target is the pullback of the smooth projection target.
It is irreducible by surjectivity from the new variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Duality
variable {k : Type u} [Field k] {X P : Variety k}


open BB.Line
variable {L : Type u} [Field L] [Algebra k L] {Y T : Variety L}

namespace Projection
theorem projective (r : Projection X P) (hp : IsHProjective X.toSpec) :
    IsHProjective P.toSpec := by
  have : IsProper X.toSpec := isProper_of_isProjectiveMorphism _ hp
  have : Surjective r.f := ⟨r.surj⟩
  have := P.locallyFiniteType
  have := P.quasiProjective.isSeparated
  have : UniversallyClosed (r.f ≫ P.toSpec) := by rw [r.over]; infer_instance
  have := UniversallyClosed.of_comp_surjective r.f P.toSpec
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr
    ⟨P.quasiProjective,(isProper_iff _).2 ⟨inferInstance,inferInstance,inferInstance⟩⟩
end Projection

theorem surj_generic {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B]
    (f : A ⟶ B) [Surjective f] : f (genericPoint A) = genericPoint B := by
  obtain ⟨x,hx⟩ := f.surjective (genericPoint B)
  have ht := (genericPoint_specializes x).map f.continuous
  rw [hx] at ht
  exact (ht.antisymm (genericPoint_specializes _)).eq

namespace Change
variable (a : Change X Y) (r : Projection X P)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 850000 in
theorem target (hp : IsHProjective X.toSpec) :
    ∃ (T : Variety L) (C : Extension P T) (s : Projection Y T), s.f ≫ C.f = a.f ≫ r.f := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let V := pullback P.toSpec q
  let f := pullback.fst P.toSpec q
  let g := pullback.snd P.toSpec q
  have h : IsPullback f g P.toSpec q := IsPullback.of_hasPullback _ _
  have hs : IsPullback a.b a.c (r.f ≫ P.toSpec) q := by rw [r.over]; exact a.square
  let d := h.lift (a.b ≫ r.f) a.c (by rw [Category.assoc,r.over]; exact a.square.w)
  have hd : IsPullback a.b d r.f f := hs.of_bot' h
  have hh := r.finite
  have hr : Surjective r.f := ⟨r.surj⟩
  have : AlgebraicGeometry.IsFinite d := MorphismProperty.of_isPullback hd hh
  have : Surjective d := MorphismProperty.of_isPullback hd hr
  have := a.finite
  have : Surjective a.j := ⟨a.surj⟩
  have hsu : Surjective (a.j ≫ d) := inferInstance
  have hsm : Smooth g := MorphismProperty.of_isPullback h r.smooth
  have : IrreducibleSpace V := Function.Surjective.irreducibleSpace (a.j ≫ d).continuous
    (a.j ≫ d).surjective
  have : ∀ x : V, _root_.IsReduced (V.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (V.presheaf.stalk x) :=
      isRegularLocalRing_stalk_of_smooth_over_field g x
    have := IsRegularLocalRing.isDomain (V.presheaf.stalk x)
    infer_instance
  have : AlgebraicGeometry.IsReduced V := isReduced_of_isReduced_stalk V
  have : AlgebraicGeometry.IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced V
  have hg : IsProjectiveMorphism g := IsProjectiveMorphism.baseChange (r.projective hp) q
  have : IsProper g := isProper_of_isProjectiveMorphism _ hg
  have : LocallyOfFiniteType g := IsProper.toLocallyOfFiniteType
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  let T : Variety L := ⟨V,g,hg.isHQuasiProjective⟩
  have : Surjective q := ⟨fun x => ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩⟩
  have : Surjective f := MorphismProperty.of_isPullback h.flip (inferInstance : Surjective q)
  obtain ⟨i,hi⟩ := field_map_of_generic (X := P) (Y := T) f (surj_generic f)
  obtain ⟨e,he⟩ := field_map_of_generic (X := T) (Y := Y) (a.j ≫ d)
    (surj_generic (a.j ≫ d))
  refine ⟨T,⟨f,i,normal_smooth r.smooth,normal_smooth (P := T) hsm,hg,h,hi⟩,
    ⟨a.j ≫ d,e,inferInstance,(a.j ≫ d).surjective,?_,he,hsm,a.normal⟩,?_⟩
  · change (a.j ≫ d) ≫ g = Y.toSpec
    rw [Category.assoc,show d ≫ g = a.c from h.lift_snd _ _ _,a.over]
  · change (a.j ≫ d) ≫ f = a.f ≫ r.f
    rw [Category.assoc,show d ≫ f = _ from h.lift_fst _ _ _,← Category.assoc,a.proj]

theorem fields (C : Extension P T) (s : Projection Y T) (h : s.f ≫ C.f = a.f ≫ r.f)
    (z : P.F) : s.i (C.i z) = a.i (r.i z) := by
  have e : CommRingCat.ofHom C.i ≫ CommRingCat.ofHom s.i =
      CommRingCat.ofHom r.i ≫ CommRingCat.ofHom a.i := by
    apply Spec.map_injective
    apply (cancel_mono (P.S.fromSpecStalk (genericPoint P.S))).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,
      ← show T.S.fromSpecStalk (genericPoint T.S) ≫ C.f = _ from C.generic,
      ← show X.S.fromSpecStalk (genericPoint X.S) ≫ r.f = _ from r.generic,
      ← Category.assoc,← Category.assoc,
      ← show Y.S.fromSpecStalk (genericPoint Y.S) ≫ s.f = _ from s.generic,
      ← show Y.S.fromSpecStalk (genericPoint Y.S) ≫ a.f = _ from a.generic,
      Category.assoc,Category.assoc,h]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) z

end Change

end BCHM.Session1.Duality
end
