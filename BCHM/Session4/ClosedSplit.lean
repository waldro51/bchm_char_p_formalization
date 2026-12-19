module

public import BCHM.Session4.FibreDimensions
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FibreConnectedComponents.Constructible
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyConnectedFibres
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparablyClosed
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Connected.Clopen

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology IsLocalRing
open scoped Classical
universe u
namespace BCHM.Session4.Separate

theorem locallyConstantOnPiece {T : Type*} [TopologicalSpace T] {S : Set T}
    (h : IsConstructible S) (x : T) :
    ∃ W : Set T, IsLocallyClosed W ∧ x ∈ W ∧ ∀ y ∈ W, y ∈ S ↔ x ∈ S := by
  induction h using IsConstructible.empty_union_induction with
  | open_retrocompact U ho _ =>
    by_cases hx : x ∈ U
    · exact ⟨U,ho.isLocallyClosed,hx,fun _ h => iff_of_true h hx⟩
    exact ⟨Uᶜ,ho.isClosed_compl.isLocallyClosed,hx,fun _ h => iff_of_false h hx⟩
  | union S hS T hT ih jh =>
    obtain ⟨W,hw,hx,he⟩ := ih
    obtain ⟨V,hv,hy,hf⟩ := jh
    exact ⟨W ∩ V,hw.inter hv,⟨hx,hy⟩,fun y h => or_congr (he y h.1) (hf y h.2)⟩
  | compl S _ ih =>
    obtain ⟨W,hw,hx,he⟩ := ih
    exact ⟨W,hw,hx,fun y h => not_congr (he y h)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k} {S X : Scheme.{u}}

theorem geometricAt (f : S ⟶ U.S) [IsProper f]
    (h : ∀ y ∈ Set.range f, IsClosed ({y} : Set U.S) → ConnectedSpace (f.fiber y))
    (y : U.S) (hy : y ∈ Set.range f) :
    GeometricallyConnected (f.fiberToSpecResidueField y) := by
  have := finiteTypeStructure U
  have := U.compact
  have := LocallyOfFiniteType.jacobsonSpace U.toSpec
  have := LocallyOfFiniteType.isLocallyNoetherian U.toSpec
  have := U.quasiProjective.isSeparated
  have hp : AlgebraicGeometry.FinitePresentation f := ⟨inferInstance,inferInstance,inferInstance⟩
  have hc := (isLocallyConstructible_numGeometricConnectedComponents f hp
    (numGeometricConnectedComponents f y)).isConstructible
  obtain ⟨W,hw,hy',he⟩ := locallyConstantOnPiece hc y
  obtain ⟨z,⟨hz,hz'⟩,hcl⟩ := nonempty_inter_closedPoints (Z := W ∩ Set.range f)
    ⟨y,hy',hy⟩ (hw.inter f.isClosedMap.isClosed_range.isLocallyClosed)
  have : IsAlgClosed (U.S.residueField z) := IsAlgClosed.of_ringEquiv (k := k) _
    (residueFieldIsoBase U.toSpec z hcl).symm.commRingCatIsoToRingEquiv
  have hconn := (geometricallyConnected_iff_connectedSpace (U.S.residueField z)
    (f.fiberToSpecResidueField z)).mpr (h z hz' hcl)
  rw [geometricallyConnected_iff_numGeometricConnectedComponents_eq_one] at hconn ⊢
  exact ((show numGeometricConnectedComponents f z = numGeometricConnectedComponents f y
    from (he z hz).mpr rfl).symm.trans hconn)

theorem total (f : S ⟶ U.S) [IsProper f]
    (h : ∀ y ∈ Set.range f, IsClosed ({y} : Set U.S) → ConnectedSpace (f.fiber y)) :
    BPF.ConnectedOver f Set.univ := by
  intro K _ _ a
  rw [Set.preimage_univ]
  by_cases he : IsEmpty ↥(pullback f a)
  · rw [Set.univ_eq_empty_iff.mpr he]
    exact isPreconnected_empty
  obtain ⟨p⟩ := not_isEmpty_iff.mp he
  let y := a (closedPoint K)
  have hy : y ∈ Set.range f := by
    refine ⟨pullback.fst f a p,?_⟩
    rw [← Scheme.Hom.comp_apply,pullback.condition,Scheme.Hom.comp_apply]
    exact congrArg a (Subsingleton.elim _ _)
  have hg := geometricAt f h y hy
  let i := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo a))
  let g := U.S.fromSpecResidueField y
  have eq : i ≫ g = a := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K U.S a
  rw [← eq]
  have : GeometricallyConnected (pullback.snd f g) := hg
  have := GeometricallyConnected.connectedSpace_of_subsingleton
    (pullback.snd (pullback.snd f g) i)
  let e := pullbackLeftPullbackSndIso f g i
  have hc := isPreconnected_univ.image e.hom e.hom.continuous.continuousOn
  rwa [Set.image_univ,e.hom.surjective.range_eq] at hc

theorem disconnectedClosed (i : S ⟶ X) [IsClosedImmersion i] (π : X ⟶ U.S) [IsProper π]
    (hn : ¬ BPF.ConnectedOver π (Set.range i)) :
    ∃ (y : U.S) (C : ((i ≫ π).fiber y).Opens), IsClosed ({y} : Set U.S) ∧
      IsClosed (C : Set ((i ≫ π).fiber y)) ∧
      (C : Set ((i ≫ π).fiber y)).Nonempty ∧ ((C : Set ((i ≫ π).fiber y))ᶜ).Nonempty := by
  have h : ¬ BPF.ConnectedOver (i ≫ π) Set.univ := by
    intro hh
    apply hn
    intro K _ _ a
    let b := pullback.lift (pullback.fst (i ≫ π) a ≫ i) (pullback.snd (i ≫ π) a)
      (show _ ≫ π = _ ≫ a by rw [Category.assoc,pullback.condition])
    have hb : IsPullback (pullback.fst (i ≫ π) a) b i (pullback.fst π a) := by
      refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback π a)
      dsimp only [b]
      rw [pullback.lift_snd]
      exact IsPullback.of_hasPullback _ _
    have hi := (hh K a).image b b.continuous.continuousOn
    rwa [Scheme.image_preimage_eq_of_isPullback hb,Set.image_univ] at hi
  have hd := mt (total (i ≫ π)) h
  push Not at hd
  obtain ⟨y,hy,hcl,hdis⟩ := hd
  have hne : Nonempty ((i ≫ π).fiber y) := by
    obtain ⟨x,hx⟩ := hy
    have hh : x ∈ Set.range ((i ≫ π).fiberι y) := by rw [Scheme.Hom.range_fiberι]; exact hx
    exact ⟨hh.choose⟩
  rw [connectedSpace_iff_clopen] at hdis
  have hbad := not_and.mp hdis hne
  push Not at hbad
  obtain ⟨C,hC,hC',hC''⟩ := hbad
  have hcompl : Cᶜ.Nonempty := by rw [Set.nonempty_compl]; exact hC''
  exact ⟨y,⟨C,hC.2⟩,hcl,hC.1,hC',hcompl⟩

end BCHM.Session4.Separate
end
