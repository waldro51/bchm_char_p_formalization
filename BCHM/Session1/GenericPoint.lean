module

public import BCHM.Session1.Ordinary
import BCHM.Divisors
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Tower
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Geometric irreducibility over the generic point, following the arguments
of Session5.MovField and Session4.Generic at the level of field extensions.
No hypotheses on the cardinality or perfection of the ground field are needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X Y U : Variety k}

section
variable {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

private theorem fieldRestriction (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    {O : X.S.Opens} [Nonempty O] [Nonempty (f ⁻¹ᵁ O)] (s : Γ(X.S,O)) :
    e (X.S.germToFunctionField O s) = Y.S.germToFunctionField _ (f.app O s) := by
  obtain ⟨y,hy⟩ := Classical.arbitrary (f ⁻¹ᵁ O)
  let φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom e
  have h : X.S.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫ φ =
      f.stalkMap y ≫ Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (f y))).mp
    simp only [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact he.symm
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (x := f y) (U := O) hy,
    ← Y.S.algebraMap_germ_eq_germToFunctionField hy,← f.germ_stalkMap_apply O y hy]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) (X.S.presheaf.germ O _ hy s)


private theorem integral_on_horizontal [Algebra X.F Y.F]
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap X.F Y.F)) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hy : IsNormal Y.S) {t : Y.F} (ht : _root_.IsIntegral X.F t)
    (P : Prime Y) (hP : f P.val = genericPoint X.S) : 0 ≤ ord P t := by
  let φ := X.S.presheaf.stalkSpecializes (specializes_of_eq hP) ≫ f.stalkMap P.val
  let ι := Y.S.presheaf.stalkSpecializes (genericPoint_specializes P.val)
  have h : φ ≫ ι = CommRingCat.ofHom (algebraMap X.F Y.F) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    unfold φ ι
    simp only [Spec.map_comp,Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact he
  have := primeStalkDVR hy P
  let : Algebra X.F (Y.S.presheaf.stalk P.val) := φ.hom.toAlgebra
  have : IsScalarTower X.F (Y.S.presheaf.stalk P.val) Y.F :=
    IsScalarTower.of_algebraMap_eq fun x =>
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x).symm
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) t).mp
    (IsIntegrallyClosed.isIntegral_iff.mp ht.tower_top)

private theorem integral_descends [Algebra X.F Y.F]
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap X.F Y.F)) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hc : Contraction f) (hy : IsNormal Y.S) (t : Y.F) (ht : _root_.IsIntegral X.F t) :
    t ∈ Set.range (algebraMap X.F Y.F) := by
  let D := {P : Prime Y | ord P t < 0}
  have hd : D.Finite := (finiteOrderSupport t).subset fun P hp => ne_of_lt hp
  let E := ⋃ P ∈ D, closure ({f P.val} : Set X.S)
  have hE : IsClosed E := hd.isClosed_biUnion fun _ _ => isClosed_closure
  let O : X.S.Opens := ⟨Eᶜ,hE.isOpen_compl⟩
  have ho : genericPoint X.S ∈ O := by
    intro h
    obtain ⟨P,hP,hg⟩ := Set.mem_iUnion₂.mp h
    have hp : f P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hg).antisymm (genericPoint_specializes _)).eq
    exact (integral_on_horizontal he hy ht P hp).not_gt hP
  have : Nonempty O := ⟨⟨_,ho⟩⟩
  obtain ⟨x,hx⟩ := hc.2.2.1 (genericPoint X.S)
  have : Nonempty (f ⁻¹ᵁ O) := ⟨⟨x,show f x ∈ O from hx.symm ▸ ho⟩⟩
  have hb (P : Prime Y) (hP : P.val ∈ f ⁻¹ᵁ O) : 0 ≤ ord P t := by
    by_contra! hn
    exact hP (Set.mem_iUnion₂.mpr ⟨P,hn,subset_closure (Set.mem_singleton _)⟩)
  obtain ⟨u,hu,-⟩ := regularInCodimensionOne hy _ _ hb
  obtain ⟨s,hs⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hc.2.2.2 O)).surjective u
  refine ⟨X.S.germToFunctionField O s,?_⟩
  exact (fieldRestriction he s).trans (by rw [hs,hu])

end

/-- A single generic point suffices here. Flatness lifts its specializations
after extension of the base field, so the image remains dense. -/
private theorem geometricOfPoint {S Z T : Scheme.{u}} (f : Z ⟶ S) (b : T ⟶ Z)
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

theorem geometric_contraction (π : X.S ⟶ U.S) (hc : Contraction π) (hx : IsNormal X.S) :
    GeometricallyIrreducible (pullback.snd π (U.S.fromSpecStalk (genericPoint U.S))) := by
  have : Surjective π := ⟨hc.2.2.1⟩
  obtain ⟨e, he⟩ := field_map_of_generic π (map_genericPoint_of_isDominant π)
  let : Algebra U.F X.F := e.toAlgebra
  have hcl : algebraicClosure U.F X.F = ⊥ :=
    bot_unique fun z hz => IntermediateField.mem_bot.mpr
      (integral_descends he hc hx z (mem_algebraicClosure_iff'.mp hz))
  have hgeo := Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot U.F X.F hcl
  let g := U.S.fromSpecStalk (genericPoint U.S)
  let i := X.S.fromSpecStalk (genericPoint X.S)
  let m := Spec.map (CommRingCat.ofHom e)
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
  change (b ≫ pullback.fst π g) _ ⤳ _
  rw [show b ≫ pullback.fst π g = i from pullback.lift_fst _ _ _]
  change X.S.fromSpecStalk _ (IsLocalRing.closedPoint _) ⤳ _
  rw [Scheme.fromSpecStalk_closedPoint]
  exact genericPoint_specializes _

end BCHM.Session1
end
