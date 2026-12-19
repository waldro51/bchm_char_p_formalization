module

public import BCHM.Session4.StageFibreCurve
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X Y W : Variety k}

/-- The component argument of Graphs.finite_fibre_image works for arbitrary
projective maps. In each reduced fibre component a nonconstant map is
nonconstant on some curve through a fixed closed point. -/
theorem finiteImage [IsAlgClosed k] {a : X.S ⟶ Y.S} {b : X.S ⟶ W.S}
    (ha : ProjectiveOver a) (hb : ProjectiveOver b)
    (hc : ∀ C : Curve X, C.Vertical a → C.Vertical b)
    (y : Y.S) (hy : IsClosed ({y} : Set Y.S)) :
    (b '' (a ⁻¹' {y})).Finite := by
  have : IsProper a := isProper_of_isProjectiveMorphism _ ha.1
  have : IsProper b := isProper_of_isProjectiveMorphism _ hb.1
  let S := a.fiber y
  let i := a.fiberι y
  have : IsClosedImmersion (Y.S.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsClosedImmersion i := by
    change IsClosedImmersion (CategoryTheory.Limits.pullback.fst a (Y.S.fromSpecResidueField y))
    infer_instance
  have hp : IsProjectiveMorphism (a.fiberToSpecResidueField y) :=
    IsProjectiveMorphism.baseChange ha.1 (Y.S.fromSpecResidueField y)
  have : IsProper (a.fiberToSpecResidueField y) := isProper_of_isProjectiveMorphism _ hp
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (a.fiberToSpecResidueField y)
  have : IsNoetherian S := ⟨⟩
  have : LocallyOfFiniteType Y.toSpec := BPF.locallyOfFiniteTypeOfVariety Y
  let e := Y.S.fromSpecResidueField y ≫ Y.toSpec
  have : IsIso e := by
    rw [show e = _ from (SpecMap_residueFieldIsoBase_inv Y.toSpec y hy).symm]
    infer_instance
  have hep : IsProjectiveMorphism e :=
    ⟨0, e ≫ (projectiveSpaceOver.zeroIsoBase _).inv, inferInstance, by simp [Category.assoc]⟩
  have hvert (v : S) : a (i v) = y := by
    have hv : i v ∈ Set.range i := ⟨v, rfl⟩
    rwa [show Set.range i = a ⁻¹' {y} from a.range_fiberι y] at hv
  have hcomp (Z : Set S) (hZ : Z ∈ irreducibleComponents S) :
      ((fun z => b (i z)) '' Z).Finite := by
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
    let p := j ≫ a.fiberToSpecResidueField y ≫ e
    have hproj : IsHProjective p := Stacks.HProjective.IsHProjective.comp_isClosedImmersion
      j (IsProjectiveMorphism.comp hp hep)
    have : IsProper p := isProper_of_isProjectiveMorphism _ hproj
    have := LocallyOfFiniteType.jacobsonSpace p
    obtain ⟨w, _, hw⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty (α := I.subscheme)) isClosed_univ.isLocallyClosed
    have hwc : IsClosed ({w} : Set I.subscheme) := hw
    let q := j ≫ i ≫ b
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
      rw [Category.assoc, Category.assoc, ← ha.2, ← Category.assoc i,
        a.fiber_fac, Category.assoc, ← Category.assoc c]
      simpa only [p, e, Category.assoc] using hcoe
    obtain ⟨v, hv⟩ := hcw
    obtain ⟨_, ⟨v', rfl⟩, hv'⟩ := hCmeet
    have hne' : b (g v') ≠ b (g v) := by
      change q (c v') ≠ q (c v)
      rw [hv]
      exact hv'
    let B : Curve X := ⟨C, hC, hCd, hCp, g, hkg, v', v,
      fun eq => hne' (congrArg b eq)⟩
    exact hne' (hc B (fun v w => (hvert _).trans (hvert _).symm) v' v)
  refine (NoetherianSpace.finite_irreducibleComponents.biUnion hcomp).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, rfl⟩ : x ∈ Set.range i := (a.range_fiberι y).symm ▸ hx
  exact Set.mem_iUnion₂.mpr ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z,
    z, mem_irreducibleComponent, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A contraction through which a second contraction factors has the same
target if each curve contracted by the composite was already contracted.
The intermediate morphism is finite locally on the base, and its map on
rings of sections is an isomorphism by cancellation. -/
theorem isoOfVertical [IsAlgClosed k] {a : X.S ⟶ Y.S} {b : X.S ⟶ W.S} {q : W.S ⟶ Y.S}
    (ha : Contraction a) (hb : Contraction b) (hq : ProjectiveOver q) (he : b ≫ q = a)
    (hc : ∀ C : Curve X, C.Vertical a → C.Vertical b) : IsIso q := by
  have := isProper_of_isProjectiveMorphism _ hq.1
  have := BPF.locallyOfFiniteTypeOfVariety Y
  have := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun y => ?_
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty y).closure isClosed_closure.isLocallyClosed
  have hf : (q ⁻¹' {z}).Finite := by
    apply (finiteImage ha.1 hb.1 hc z hzc).subset
    intro w hw
    obtain ⟨x,rfl⟩ := hb.2.2.1 w
    exact ⟨x,by rw [← he]; exact hw,rfl⟩
  obtain ⟨O,ho,hh⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton q z hf
  obtain ⟨V,hv,hzV,hvo⟩ := exists_isAffineOpen_mem_and_subset ho
  have hfin : AlgebraicGeometry.IsFinite (q ∣_ V) := by
    have h := IsZariskiLocalAtTarget.restrict (P := @AlgebraicGeometry.IsFinite)
      hh (O.ι ⁻¹ᵁ V)
    rw [MorphismProperty.arrow_mk_iso_iff (P := @AlgebraicGeometry.IsFinite)
      (morphismRestrictRestrict _ _ _),Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι,show O ⊓ V = V from inf_eq_right.mpr hvo] at h
    exact h
  have hi : IsIso (q.app V) := by
    have h := ha.2.2.2 V
    rw [← he,Scheme.Hom.comp_app] at h
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (q.app V) (b.app _)
      (hb.2.2.2 (q ⁻¹ᵁ V)) h
  refine ⟨V,(specializes_iff_mem_closure.mpr hz).mem_open V.isOpen hzV,?_⟩
  have : IsAffine V.toScheme := hv
  have hu := isAffine_of_isAffineHom (q ∣_ V)
  have hiff : IsIso (q ∣_ V) ↔ IsIso (q.app V) := by
    refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans <|
      (and_iff_right hu).trans ?_
    rw [Scheme.Hom.app_eq_appLE]
    simp only [morphismRestrict_app', TopologicalSpace.Opens.map_top]
    congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]
  exact hiff.mpr hi

end BCHM.Session4
end
end
