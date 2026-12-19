module

public import BCHM.Session5.FamilyBoundary
public import BCHM.Session5.IncidenceOpen
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Take the projective graph of the classifying map on the regular locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR.Family
open Completion NV
variable {k : Type u} [Field k] {X Y : Variety k}

theorem regularOpen (hn : IsNormal X.S) :
    ∃ (U : X.S.Opens) (hu : (U : Set X.S).Nonempty), Regular (openPart X U hu) ∧
      ∀ P : Prime X, P.val ∈ Set.range U.ι := by
  have := varietyFiniteType X
  let U : X.S.Opens := ⟨AlgebraicGeometry.regularLocus X.S,
    (Scheme.isJ2_of_locallyOfFiniteType_over_field k X.toSpec).isOpen_regularLocus (𝟙 X.S)⟩
  have h : genericPoint X.S ∈ U :=
    show IsRegularLocalRing (X.S.presheaf.stalk (genericPoint X.S)) from
      inferInstanceAs (IsRegularLocalRing X.S.functionField)
  refine ⟨U,⟨_,h⟩,fun x => ?_,fun P => ?_⟩
  · have : IsRegularLocalRing (X.S.presheaf.stalk (U.ι x)) := x.property
    exact IsRegularLocalRing.of_ringEquiv (asIso (U.ι.stalkMap x)).commRingCatIsoToRingEquiv
  · have := primeStalkDVR hn P
    exact ⟨⟨P.val,show IsRegularLocalRing (X.S.presheaf.stalk P.val) from inferInstance⟩,rfl⟩

theorem graph (U : X.S.Opens) (hu : (U : Set X.S).Nonempty)
    (f : U.toScheme ⟶ Y.S) (hf : f ≫ Y.toSpec = U.ι ≫ X.toSpec)
    (hp : IsHProjective Y.toSpec) :
    ∃ (W : Variety k) (a : Modification W X) (g : W.S ⟶ Y.S) (j : U.toScheme ⟶ W.S),
      g ≫ Y.toSpec = W.toSpec ∧ j ≫ a.f = U.ι ∧ j ≫ g = f ∧
      Set.range j = a.f ⁻¹' (U : Set X.S) := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have := isProper_of_isProjectiveMorphism Y.toSpec hp
  have : NoetherianSpace U.toScheme := NoetherianSpace.set (U : Set X.S)
  let p := OpenGraphClosure.projection X.toSpec Y.toSpec U f hf
  let g := OpenGraphClosure.secondProjection X.toSpec Y.toSpec U f hf
  let j := OpenGraphClosure.inclusion X.toSpec Y.toSpec U f hf
  have := OpenGraphClosure.isIntegral_closure X.toSpec Y.toSpec U f hf (U.isOpen.dense hu)
  have := OpenGraphClosure.isIso_projection_restrict X.toSpec Y.toSpec U f hf
  have hi : IsIso (p ∣_ U) := by unfold p morphismRestrict; infer_instance
  have hb : IsBirational p := by
    have hη : genericPoint X.S ∈ U := (genericPoint_specializes hu.choose).mem_open U.isOpen hu.choose_spec
    apply isBirational_of_isIso_morphismRestrict p U hi
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      obtain ⟨t,_⟩ := (p ∣_ U).homeomorph.surjective ⟨_,hη⟩
      exact (genericPoint_specializes t.val).mem_open (p ⁻¹ᵁ U).isOpen t.property
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      exact hη
  have hfst : IsProjectiveMorphism (pullback.fst X.toSpec Y.toSpec) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry Y.toSpec X.toSpec) (Iso.refl X.S) (by simp)
      (IsProjectiveMorphism.baseChange hp X.toSpec)
  have hpr : IsProjectiveMorphism p :=
    IsHProjective.comp_isClosedImmersion (OpenGraphClosure.closureι X.toSpec Y.toSpec U f hf) hfst
  have := isProper_of_isProjectiveMorphism p hpr
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let W : Variety k := ⟨OpenGraphClosure.closure X.toSpec Y.toSpec U f hf,p ≫ X.toSpec,
    Resolution.quasiProjective_comp (X := X) p hpr⟩
  obtain ⟨a,ha⟩ := Resolution.modification_of_birational (T := W) (X := X) p ⟨hpr,rfl⟩ hb
  refine ⟨W,a,g,j,?_,?_,OpenGraphClosure.inclusion_comp_secondProjection _ _ _ _ _,?_⟩
  · change g ≫ Y.toSpec = p ≫ X.toSpec
    unfold g p OpenGraphClosure.secondProjection OpenGraphClosure.projection
    rw [Category.assoc,Category.assoc,pullback.condition]
  · rw [ha]; exact OpenGraphClosure.inclusion_comp_projection _ _ _ _ _
  · rw [ha]; exact OpenGraphClosure.range_inclusion _ _ _ _ _

theorem constantOnOpen [Uncountable k] (f : X.S ⟶ Y.S) (hf : f ≫ Y.toSpec = X.toSpec)
    (O : X.S.Opens) (ho : (O : Set X.S).Nonempty)
    (h : (f '' {x : X.S | x ∈ O ∧ IsClosed ({x} : Set X.S)}).Countable) :
    ∀ x y : X.S, f x = f y := by
  let S := f '' {x : X.S | x ∈ O ∧ IsClosed ({x} : Set X.S)}
  have : Countable S := h.to_subtype
  let Z (s : S) := f ⁻¹' {s.val}
  have hz (s : S) : IsClosed (Z s) := by
    obtain ⟨_,x,⟨_,hx⟩,rfl⟩ := s
    exact (NR.closedImage f hf x hx).preimage f.continuous
  obtain ⟨s,hs⟩ : ∃ s : S, Z s = Set.univ := by
    by_contra! h
    obtain ⟨x,hx,hc,ha⟩ := avoidClosed Z (fun s => ⟨hz s,h s⟩) O ho
    exact ha ⟨_,x,⟨hx,hc⟩,rfl⟩ rfl
  have h' (x : X.S) : f x = s.val := show x ∈ Z s from hs.ge (Set.mem_univ _)
  exact fun x y => (h' x).trans (h' y).symm

end BCHM.NR.Family
end
