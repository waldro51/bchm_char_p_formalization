module

public import BCHM.Session5.MovField
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Tower
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

/-- A single generic point suffices here. Flatness lifts its specializations
after extension of the base field, so the image remains dense. -/
theorem geometricOfPoint {S Z T : Scheme.{u}} (f : Z ⟶ S) (b : T ⟶ Z)
    (h : GeometricallyIrreducible (b ≫ f)) (u : T) (hu : ∀ z, b u ⤳ z)
    [Subsingleton S] [IsIntegral S] : GeometricallyIrreducible f := by
  constructor
  intro K _ t W i j hw
  have hi : Flat i := MorphismProperty.of_isPullback hw.flip (inferInstance : Flat t)
  have hpb := (IsPullback.of_hasPullback b i).paste_vert hw
  have hir : IrreducibleSpace (pullback b i : Scheme.{u}) :=
    h.geometrically_irreducibleSpace t _ _ hpb
  let q := pullback.snd b i
  have hd : DenseRange q := by
    intro w
    obtain ⟨w', hsp, he⟩ := Flat.generalizingMap i (hu (i w))
    obtain ⟨r, _, hr⟩ := Scheme.Pullback.exists_preimage_pullback u w' he.symm
    exact hsp.mem_closed isClosed_closure (subset_closure ⟨r,hr⟩)
  have hr := (IrreducibleSpace.isIrreducible_univ _).image q q.continuous.continuousOn
  rw [Set.image_univ] at hr
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set W)
  rw [← hd.closure_range]
  exact hr.closure

variable {k : Type u} [Field k] {X U : Variety k}
attribute [local instance] Variety.scalars

theorem genericFibre (π : X.S ⟶ U.S) (hc : Contraction π) (hx : IsNormal X.S) :
    GeometricallyIrreducible (pullback.snd π (U.S.fromSpecStalk (genericPoint U.S))) := by
  obtain ⟨e, he⟩ := NR.genericFieldMap hc.1.2 hc.2.2.1.denseRange
  let : Algebra U.F X.F := e.toRingHom.toAlgebra
  have hcl : algebraicClosure U.F X.F = ⊥ := by
    refine bot_unique fun z hz => ?_
    have hi : _root_.IsIntegral U.F z := mem_algebraicClosure_iff'.mp hz
    let : Algebra U.F e.fieldRange := e.equivFieldRange.toAlgHom.toRingHom.toAlgebra
    have : IsScalarTower U.F e.fieldRange X.F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨x, hxe⟩ := NR.FieldMap.algebraic_mem he hc hx z
      (show _root_.IsIntegral e.fieldRange z from hi.tower_top).isAlgebraic
    exact IntermediateField.mem_bot.mpr ⟨x,hxe⟩
  have hgeo := Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot U.F X.F hcl
  let g := U.S.fromSpecStalk (genericPoint U.S)
  let i := X.S.fromSpecStalk (genericPoint X.S)
  let m := Spec.map (CommRingCat.ofHom e.toRingHom)
  let b := pullback.lift i m (show i ≫ π = m ≫ g from he)
  let u : Spec (X.S.presheaf.stalk (genericPoint X.S)) := IsLocalRing.closedPoint (X.S.presheaf.stalk (genericPoint X.S))
  have hbg : GeometricallyIrreducible (b ≫ pullback.snd π g) := by
    rw [show b ≫ pullback.snd π g = m from pullback.lift_snd _ _ _]
    exact hgeo
  have : Subsingleton (Spec (U.S.presheaf.stalk (genericPoint U.S))) :=
    inferInstanceAs (Subsingleton (Spec (CommRingCat.of U.F)))
  have : AlgebraicGeometry.IsIntegral (Spec (U.S.presheaf.stalk (genericPoint U.S))) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of U.F)))
  refine geometricOfPoint _ b hbg u fun z => ?_
  apply (pullback.fst π g).isEmbedding.isInducing.specializes_iff.mp
  rw [← Scheme.Hom.comp_apply, show b ≫ pullback.fst π g = i from pullback.lift_fst _ _ _]
  change X.S.fromSpecStalk _ (IsLocalRing.closedPoint _) ⤳ _
  rw [Scheme.fromSpecStalk_closedPoint]
  exact genericPoint_specializes _

end BCHM.Session4
end
end
