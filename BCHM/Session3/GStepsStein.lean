module

public import BCHM.Session4.StageCurve
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Artinian
import StacksFrontier.AlgebraicGeometry.AmpleAffineAvoidance.AmpleFiniteSet
import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-!
For descent through a contraction it suffices to put the image of each fibre
in a single affine open. The image of a closed fibre is finite as soon as
each of its curves is contracted. This avoids a connectedness argument.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W : Variety k}

theorem affine_for_finite (W : Variety k) {E : Set W.S} (he : E.Finite) :
    ∃ V : W.S.Opens, IsAffineOpen V ∧ E ⊆ (V : Set W.S) := by
  obtain ⟨n, i, hi, hqc, _⟩ := W.quasiProjective
  have : IsOpenImmersion i.toImage := isOpenImmersion_toImage i (.inl hqc)
  let L := Stacks.AmpleLocallyClosed.pullbackModule i.imageι
    (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of k)))
  have : Stacks.Ample.IsInvertibleModule _ L := inferInstance
  have hl : Stacks.Ample.IsAmple _ L :=
    Stacks.AmplePullback.isAmple_modulePullback_of_isClosedImmersion _ _
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf n (Spec (.of k)))
  obtain ⟨U, hu, hs, hle⟩ :=
    Stacks.AmpleAffineAvoidance.exists_affineOpen_containing_finite_le_of_ample L hl
      (he.image i.toImage) i.toImage.opensRange (Set.image_subset_range _ _)
  exact ⟨_, hu.preimage_of_isOpenImmersion i.toImage hle, fun x hx => hs ⟨x, hx, rfl⟩⟩

private theorem finiteType_variety (W : Variety k) : LocallyOfFiniteType W.toSpec := by
  obtain ⟨n, i, hi, _, h⟩ := W.quasiProjective
  have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
  rw [← h]
  infer_instance

-- We apply the curve construction of Session 4 separately on each irreducible
-- component. Over a closed point the fibre is projective over the ground field.
theorem finite_fibre_image [IsAlgClosed k] (a : Modification X Y) (b : Modification X W)
    (hc : ∀ C : Curve X, C.Vertical a.f → C.Vertical b.f)
    (y : Y.S) (hy : IsClosed ({y} : Set Y.S)) :
    (b.f '' (a.f ⁻¹' {y})).Finite := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have : IsProper b.f := isProper_of_isProjectiveMorphism _ b.projective.1
  let S := a.f.fiber y
  let i := a.f.fiberι y
  have : IsClosedImmersion (Y.S.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsClosedImmersion i := by
    change IsClosedImmersion (CategoryTheory.Limits.pullback.fst a.f (Y.S.fromSpecResidueField y))
    infer_instance
  have hp : IsProjectiveMorphism (a.f.fiberToSpecResidueField y) :=
    IsProjectiveMorphism.baseChange a.projective.1 (Y.S.fromSpecResidueField y)
  have : IsProper (a.f.fiberToSpecResidueField y) := isProper_of_isProjectiveMorphism _ hp
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (a.f.fiberToSpecResidueField y)
  have : IsNoetherian S := ⟨⟩
  have : LocallyOfFiniteType Y.toSpec := finiteType_variety Y
  let e := Y.S.fromSpecResidueField y ≫ Y.toSpec
  have : IsIso e := by
    rw [show e = _ from (SpecMap_residueFieldIsoBase_inv Y.toSpec y hy).symm]
    infer_instance
  have hep : IsProjectiveMorphism e :=
    ⟨0, e ≫ (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance, by simp [Category.assoc]⟩
  have hvert (v : S) : a.f (i v) = y := by
    have hv : i v ∈ Set.range i := ⟨v, rfl⟩
    rwa [show Set.range i = a.f ⁻¹' {y} from a.f.range_fiberι y] at hv
  have hcomp (Z : Set S) (hZ : Z ∈ irreducibleComponents S) :
      ((fun z => b.f (i z)) '' Z).Finite := by
    let Zc : Closeds S := ⟨Z, isClosed_of_mem_irreducibleComponents _ hZ⟩
    let I := Scheme.IdealSheafData.vanishingIdeal Zc
    let j := I.subschemeι
    have hj : Set.range j = Z := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Zc
    have : IrreducibleSpace I.subscheme :=
      Scheme.IdealSheafData.irreducibleSpace_subscheme _ _ (hj.symm ▸ hZ.1)
    have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
    have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian j
    have : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace j
    have : IsNoetherian I.subscheme := ⟨⟩
    let p := j ≫ a.f.fiberToSpecResidueField y ≫ e
    have hproj : IsHProjective p := Stacks.HProjective.IsHProjective.comp_isClosedImmersion
      j (IsProjectiveMorphism.comp hp hep)
    have : IsProper p := isProper_of_isProjectiveMorphism _ hproj
    have := LocallyOfFiniteType.jacobsonSpace p
    obtain ⟨w, _, hw⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty (α := I.subscheme)) isClosed_univ.isLocallyClosed
    have hwc : IsClosed ({w} : Set I.subscheme) := hw
    let q := j ≫ i ≫ b.f
    have hqw : IsClosed ({q w} : Set W.S) := by
      simpa using q.isClosedMap _ hwc
    refine (Set.finite_singleton (q w)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨u, rfl⟩ : z ∈ Set.range j := hj.symm ▸ hz
    change q u = q w
    by_contra hne
    have hdim : 0 < topologicalKrullDim I.subscheme := by
      by_contra! hd
      have : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
      have : DiscreteTopology I.subscheme := inferInstance
      have htop : ({genericPoint I.subscheme} : Set I.subscheme) = Set.univ :=
        (isClosed_discrete _).closure_eq.symm.trans (genericPoint_closure _)
      have eq (v : I.subscheme) : v = genericPoint I.subscheme :=
        Set.mem_singleton_iff.mp (htop ▸ Set.mem_univ v)
      exact hne (congrArg q ((eq u).trans (eq w).symm))
    let O : I.subscheme.Opens := ⟨(q ⁻¹' {q w})ᶜ, (hqw.preimage q.continuous).isOpen_compl⟩
    obtain ⟨C, c, hC, hCd, hCp, hcoe, _, hcw, hCmeet⟩ :=
      BPF.exists_normal_projective_curve_meets p hproj w hwc hdim O ⟨u, hne⟩
    let g := c ≫ j ≫ i
    have hkg : g ≫ X.toSpec = C.toSpec := by
      dsimp only [g]
      rw [Category.assoc, Category.assoc, ← a.projective.2, ← Category.assoc i,
        a.f.fiber_fac, Category.assoc, ← Category.assoc c]
      simpa only [p, e, Category.assoc] using hcoe
    obtain ⟨v, hv⟩ := hcw
    obtain ⟨_, ⟨v', rfl⟩, hv'⟩ := hCmeet
    have hne' : b.f (g v') ≠ b.f (g v) := by
      change q (c v') ≠ q (c v)
      rw [hv]
      exact hv'
    let B : Curve X := ⟨C, hC, hCd, hCp, g, hkg, v', v,
      fun eq => hne' (congrArg b.f eq)⟩
    exact hne' (hc B (fun v w => (hvert _).trans (hvert _).symm) v' v)
  refine (NoetherianSpace.finite_irreducibleComponents.biUnion hcomp).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, rfl⟩ : x ∈ Set.range i := (a.f.range_fiberι y).symm ▸ hx
  exact Set.mem_iUnion₂.mpr ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z,
    z, mem_irreducibleComponent, rfl⟩

theorem affine_charts_of_contracted_curves [IsAlgClosed k] (a : Modification X Y)
    (b : Modification X W) (hc : ∀ C : Curve X, C.Vertical a.f → C.Vertical b.f)
    (y : Y.S) : ∃ (U : Y.S.Opens) (V : W.S.Opens), y ∈ U ∧
      IsAffineOpen V ∧ a.f ⁻¹ᵁ U ≤ b.f ⁻¹ᵁ V := by
  have : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have : LocallyOfFiniteType Y.toSpec := finiteType_variety Y
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty y).closure isClosed_closure.isLocallyClosed
  obtain ⟨V, hv, hs⟩ := affine_for_finite W (finite_fibre_image a b hc z hzc)
  let F := b.f ⁻¹' (V : Set W.S)ᶜ
  have hf : IsClosed F := V.isOpen.isClosed_compl.preimage b.f.continuous
  let U : Y.S.Opens := ⟨(a.f '' F)ᶜ, (a.f.isClosedMap F hf).isOpen_compl⟩
  have hzu : z ∈ U := by
    rintro ⟨x, hx, hxz⟩
    exact hx (hs ⟨x, hxz, rfl⟩)
  refine ⟨U, V, (specializes_iff_mem_closure.mpr hz).mem_open U.isOpen hzu, hv, ?_⟩
  intro x hx
  exact by_contra fun h => hx ⟨x, h, rfl⟩

end BCHM.Graphs
end
end
