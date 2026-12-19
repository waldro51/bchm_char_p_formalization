module

public import BCHM.Session4.StageCurve
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Artinian
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : BCHM.Variety k} {π : X.S ⟶ U.S}

theorem locallyOfFiniteTypeOfVariety (V : BCHM.Variety k) : LocallyOfFiniteType V.toSpec := by
  obtain ⟨n, i, hi, _, h⟩ := V.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [← h]
  infer_instance

/-- A connected closed fibre meeting both a closed subset and its complement contains
an integral curve meeting both. -/
theorem exists_curve_in_closed_fibre_crossing [IsAlgClosed k] (hc : Contraction π)
    (y : U.S) (hy : IsClosed ({y} : Set U.S)) (F : Set X.S) (hF : IsClosed F)
    (hconnected : _root_.IsConnected (π ⁻¹' {y}))
    (hm : (π ⁻¹' {y} ∩ F).Nonempty) (hn : ((π ⁻¹' {y}) \ F).Nonempty) :
    ∃ C : Curve X, (∀ t : C.T.S, π (C.f t) = y) ∧ (Set.range (⇑C.f) ∩ F).Nonempty ∧
      ¬ Set.range (⇑C.f) ⊆ F := by
  have : IsProper π := isProper_of_isProjectiveMorphism _ hc.1.1
  have : PreconnectedSpace (π ⁻¹' ({y} : Set U.S)) := Subtype.preconnectedSpace hconnected.isPreconnected
  let S := π.fiber y
  have : PreconnectedSpace S := (π.fiberHomeo y).symm.surjective.denseRange.preconnectedSpace
    (π.fiberHomeo y).symm.continuous
  let i := π.fiberι y
  let D := i ⁻¹' F
  have hD : IsClosed D := hF.preimage i.continuous
  have hrange : Set.range i = π ⁻¹' {y} := π.range_fiberι y
  have hDne : D.Nonempty := by
    obtain ⟨z, hz, hzF⟩ := hm
    obtain ⟨w, rfl⟩ : z ∈ Set.range i := hrange.symm ▸ hz
    exact ⟨w, hzF⟩
  have hDpr : D ≠ Set.univ := by
    obtain ⟨z, hz, hzF⟩ := hn
    obtain ⟨w, rfl⟩ : z ∈ Set.range i := hrange.symm ▸ hz
    exact fun e => hzF (show w ∈ D from e.symm ▸ Set.mem_univ w)
  have hp : IsProjectiveMorphism (π.fiberToSpecResidueField y) :=
    IsProjectiveMorphism.baseChange hc.1.1 (U.S.fromSpecResidueField y)
  have : IsProper (π.fiberToSpecResidueField y) := isProper_of_isProjectiveMorphism _ hp
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (π.fiberToSpecResidueField y)
  have : IsNoetherian S := ⟨⟩
  obtain ⟨Z, hZ, hmeet, hout⟩ := exists_component_crossing D hD hDne hDpr
  let Zc : Closeds S := ⟨Z, isClosed_of_mem_irreducibleComponents _ hZ⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Zc
  let j := I.subschemeι
  have hj : Set.range j = Z := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Zc
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ (hj.symm ▸ hZ.1)
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace j
  have : IsNoetherian I.subscheme := ⟨⟩
  let O : I.subscheme.Opens := ⟨(j ⁻¹' D)ᶜ, (hD.preimage j.continuous).isOpen_compl⟩
  have hOn : (O : Set I.subscheme).Nonempty := by
    obtain ⟨z, hz, hzD⟩ := hout
    obtain ⟨w, rfl⟩ : z ∈ Set.range j := hj.symm ▸ hz
    exact ⟨w, hzD⟩
  obtain ⟨z, hzD, hzc⟩ := nonempty_inter_closedPoints hmeet
    ((isClosed_of_mem_irreducibleComponents _ hZ).inter hD).isLocallyClosed
  obtain ⟨w, hw⟩ : z ∈ Set.range j := hj.symm ▸ hzD.1
  have hwD : j w ∈ D := hw.symm ▸ hzD.2
  have hwc : IsClosed ({w} : Set I.subscheme) := by
    have hc' : IsClosed ({z} : Set S) := hzc
    convert hc'.preimage j.continuous using 1
    ext v
    change v = w ↔ j v = z
    rw [← hw]
    exact j.isClosedEmbedding.injective.eq_iff.symm
  have hdim : 0 < topologicalKrullDim I.subscheme := by
    by_contra! hdim
    have : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
    have : DiscreteTopology I.subscheme := inferInstance
    have htop : ({genericPoint I.subscheme} : Set I.subscheme) = Set.univ :=
      (isClosed_discrete _).closure_eq.symm.trans (genericPoint_closure _)
    have hs : Subsingleton I.subscheme := ⟨fun a b =>
      (Set.mem_singleton_iff.mp (htop ▸ Set.mem_univ a)).trans
        (Set.mem_singleton_iff.mp (htop ▸ Set.mem_univ b)).symm⟩
    obtain ⟨v, hv⟩ := hOn
    exact hv (Subsingleton.elim w v ▸ hwD)
  have : LocallyOfFiniteType U.toSpec := locallyOfFiniteTypeOfVariety U
  let e := U.S.fromSpecResidueField y ≫ U.toSpec
  have : IsIso e := by rw [show e = _ from (SpecMap_residueFieldIsoBase_inv U.toSpec y hy).symm]; infer_instance
  have hep : IsProjectiveMorphism e :=
    ⟨0, e ≫ (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance, by simp [Category.assoc]⟩
  let p := j ≫ π.fiberToSpecResidueField y ≫ e
  have hproj : IsHProjective p := Stacks.HProjective.IsHProjective.comp_isClosedImmersion
    j (IsProjectiveMorphism.comp hp hep)
  obtain ⟨C, c, hC, hCd, hCp, hcoe, _, hcw, hCmeet⟩ :=
    exists_normal_projective_curve_meets p hproj w hwc hdim O hOn
  let g := c ≫ j ≫ i
  have hcomp : g ≫ X.toSpec = C.toSpec := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc, ← hc.1.2, ← Category.assoc i,
      π.fiber_fac, Category.assoc, ← Category.assoc c]
    simpa only [p, e, Category.assoc] using hcoe
  have hvert (v : C.S) : π (g v) = y := by
    have hv : i (j (c v)) ∈ Set.range i := ⟨_, rfl⟩
    rwa [hrange] at hv
  obtain ⟨v, hv⟩ := hcw
  obtain ⟨w', ⟨v', rfl⟩, hv'⟩ := hCmeet
  have hvF : g v ∈ F := by change j (c v) ∈ D; rwa [hv]
  have hv'F : g v' ∉ F := hv'
  have hne : g v ≠ g v' := fun eq => hv'F (eq ▸ hvF)
  let B : Curve X := ⟨C, hC, hCd, hCp, g, hcomp, v, v', hne⟩
  exact ⟨B, hvert, ⟨g v, ⟨v, rfl⟩, hvF⟩,
    fun h => hv'F (h ⟨v', rfl⟩)⟩

/-- A connected closed fibre meeting both a closed subset and its complement contains
an integral vertical curve meeting both. -/
theorem exists_verticalCurve_crossing_of_connected [IsAlgClosed k] (hc : Contraction π)
    (y : U.S) (hy : IsClosed ({y} : Set U.S)) (F : Set X.S) (hF : IsClosed F)
    (hconnected : _root_.IsConnected (π ⁻¹' {y}))
    (hm : (π ⁻¹' {y} ∩ F).Nonempty) (hn : ((π ⁻¹' {y}) \ F).Nonempty) :
    ∃ C : Curve X, C.Vertical π ∧ (Set.range (⇑C.f) ∩ F).Nonempty ∧
      ¬ Set.range (⇑C.f) ⊆ F := by
  obtain ⟨C,hC,hm',hn'⟩ := exists_curve_in_closed_fibre_crossing hc y hy F hF hconnected hm hn
  exact ⟨C,fun a b => (hC a).trans (hC b).symm,hm',hn'⟩

end BCHM.BPF
end
end
