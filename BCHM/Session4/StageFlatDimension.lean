module

public import BCHM.Applications
public import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ClosedPointBound
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Basic
import StacksFrontier.Topology.Dimension.LocalDimensionComponents
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X Y : Variety k}

/-- Upper semicontinuity and properness propagate a fibre-dimension upper
bound from closed points to every point of the base. -/
theorem fibreDimensionOfClosed (f : X.S ⟶ Y.S) (hp : ProjectiveOver f) (n : ℕ)
    (hd : ∀ y : Y.S, IsClosed ({y} : Set Y.S) → topologicalKrullDim (f.fiber y) ≤ n) :
    ∀ y : Y.S, topologicalKrullDim (f.fiber y) ≤ n := by
  have : IsProper f := isProper_of_isProjectiveMorphism _ hp.1
  have : LocallyOfFiniteType X.toSpec := Session4.finiteTypeStructure X
  have : LocallyOfFiniteType Y.toSpec := Session4.finiteTypeStructure Y
  have : JacobsonSpace X.S := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have : JacobsonSpace Y.S := LocallyOfFiniteType.jacobsonSpace Y.toSpec
  intro y
  exact (f.fiberDimension_le_iff y n).mpr
    (fun x _ => fiberDimensionAt_le_of_isClosed_singleton_target f hd x)

theorem fibreDimensionOfEquidimensional (f : X.S ⟶ Y.S) (hp : ProjectiveOver f)
    (n : ℕ) (h : Applications.Equidimensional f n) :
    ∀ y : Y.S, topologicalKrullDim (f.fiber y) ≤ n := by
  apply fibreDimensionOfClosed f hp n
  intro y hy
  let F : Set X.S := f ⁻¹' {y}
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  letI : NoetherianSpace F := NoetherianSpace.set F
  rw [(f.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq]
  exact topologicalKrullDim_le_of_finite_isClosed_cover
    NoetherianSpace.finite_irreducibleComponents
    isClosed_of_mem_irreducibleComponents
    (fun x => ⟨irreducibleComponent x,irreducibleComponent_mem_irreducibleComponents x,
      mem_irreducibleComponent⟩)
    (fun C hC => (h y hy C hC).le)

section ClosedPoints
open CategoryTheory.Limits
variable {U B : Variety k}

set_option maxHeartbeats 1500000 in
private theorem flatPointSection [IsAlgClosed k] (B : Variety k) (b : B.S) (hb : IsClosed ({b} : Set B.S)) :
    ∃ s : Spec (.of k) ⟶ B.S, s ≫ B.toSpec = 𝟙 _ ∧ ∀ u, s u = b := by
  have := Session4.finiteTypeStructure B
  let r := B.S.fromSpecResidueField b
  have : IsIso (r ≫ B.toSpec) := by
    rw [show r ≫ B.toSpec = _ from (SpecMap_residueFieldIsoBase_inv B.toSpec b hb).symm]
    infer_instance
  exact ⟨inv (r ≫ B.toSpec) ≫ r,by rw [Category.assoc,IsIso.inv_hom_id],
    fun y => by
      rw [Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply _ _⟩

private theorem flatInjectiveOverClosed [IsAlgClosed k] (π : X.S ⟶ U.S) (β : B.S ⟶ U.S)
    (hk : β ≫ U.toSpec = B.toSpec) (b : B.S) (hb : IsClosed ({b} : Set B.S)) :
    Set.InjOn (pullback.fst π β) (pullback.snd π β ⁻¹' {b}) := by
  obtain ⟨s,hs,hb'⟩ := flatPointSection B b hb
  let f := pullback.fst π β
  let g := pullback.snd π β
  have hsec : (s ≫ β) ≫ U.toSpec = 𝟙 _ := by rw [Category.assoc,hk,hs]
  have hi := isClosedImmersion_of_comp_eq_id U.toSpec (s ≫ β) hsec
  have inj : Set.InjOn f (g ⁻¹' {b}) := by
    let i := pullback.snd s g
    have H := (IsPullback.of_hasPullback s g).paste_vert
      (IsPullback.of_hasPullback π β).flip
    have : IsClosedImmersion (i ≫ f) := MorphismProperty.of_isPullback H hi
    have hr : g ⁻¹' {b} ⊆ Set.range i := by
      intro w hw
      obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := s) (g := g) (genericPoint _) w ((hb' _).trans (show g w = b from hw).symm)
      exact ⟨z,hz⟩
    intro w hw t ht h
    obtain ⟨w,rfl⟩ := hr hw
    obtain ⟨t,rfl⟩ := hr ht
    exact congrArg i ((i ≫ f).isClosedEmbedding.injective h)
  exact inj

end ClosedPoints

section FinitePreimage
variable {W : Variety k}

private theorem flatClosedDim (I : X.S.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set X.S) :=
  (I.subschemeι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
    (Scheme.IdealSheafData.range_subschemeι I))).isHomeomorph.topologicalKrullDim_eq

private theorem flatFinitePreimage {f : X.S ⟶ W.S} [AlgebraicGeometry.IsFinite f] {C : Set W.S} (hc : IsClosed C) :
    topologicalKrullDim (f ⁻¹' C) ≤ topologicalKrullDim C := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨C,hc⟩ : Closeds W.S)
  have he : (I.support : Set W.S) = C := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have he' : ((I.comap f).support : Set X.S) = f ⁻¹' C := by
    rw [Scheme.IdealSheafData.support_comap,Closeds.coe_preimage,he]
  have h := topologicalKrullDim_le_of_isIntegralHom
    ((I.comapIso f).hom ≫ Limits.pullback.snd f I.subschemeι)
  rwa [flatClosedDim,flatClosedDim,he',he] at h

end FinitePreimage

section ResolvedFibre
open CategoryTheory.Limits
variable {T W Z : Variety k} [IsAlgClosed k]

/-- A closed fibre of the main graph over a resolution embeds into the
corresponding old fibre. Finite normalization only lowers this bound. -/
theorem resolvedFibreBound (f : X.S ⟶ Y.S) (d : Modification Z Y)
    (a : Modification T X) (g : T.S ⟶ Z.S) (ν : Modification W T)
    [AlgebraicGeometry.IsFinite ν.f] (h : a.f ≫ f = g ≫ d.f)
    [IsClosedImmersion (pullback.lift a.f g h)]
    (z : Z.S) (hz : IsClosed ({z} : Set Z.S)) :
    topologicalKrullDim ((ν.f ≫ g).fiber z) ≤ topologicalKrullDim (f.fiber (d.f z)) := by
  let F : Set T.S := g ⁻¹' {z}
  let E : Set X.S := f ⁻¹' {d.f z}
  let i := pullback.lift a.f g h
  have h₁ (t : T.S) : pullback.fst f d.f (i t) = a.f t :=
    congrArg (fun m : T.S ⟶ X.S => m t) (pullback.lift_fst _ _ h)
  have h₂ (t : T.S) : pullback.snd f d.f (i t) = g t :=
    congrArg (fun m : T.S ⟶ Z.S => m t) (pullback.lift_snd _ _ h)
  let j (t : F) : E := ⟨a.f t.val,
    (congrArg (fun m : T.S ⟶ Y.S => m t.val) h).trans (congrArg d.f t.property)⟩
  have hcont : Continuous j := (a.f.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective j := by
    intro t u hu
    apply Subtype.ext
    apply i.injective
    apply flatInjectiveOverClosed f d.f d.projective.2 z hz
    · exact (h₂ t.val).trans t.property
    · exact (h₂ u.val).trans u.property
    · rw [h₁,h₁]
      exact congrArg Subtype.val hu
  have hp : IsProper a.f := isProper_of_isProjectiveMorphism _ a.projective.1
  have hFc : IsClosed F := hz.preimage g.continuous
  have hm : IsClosedMap j := by
    intro S hS
    have hS' : IsClosed (a.f '' (Subtype.val '' S)) :=
      a.f.isClosedMap _ (hFc.isClosedEmbedding_subtypeVal.isClosedMap _ hS)
    have he : j '' S = Subtype.val ⁻¹' (a.f '' (Subtype.val '' S)) := by
      ext t
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨u.val,⟨u,hu,rfl⟩,rfl⟩
      · rintro ⟨u,⟨v,hv,rfl⟩,heq⟩
        exact ⟨v,hv,Subtype.ext heq⟩
    rw [he]
    exact hS'.preimage continuous_subtype_val
  have hFE : topologicalKrullDim F ≤ topologicalKrullDim E :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hm).isInducing.topologicalKrullDim_le
  rw [((ν.f ≫ g).fiberHomeo z).isHomeomorph.topologicalKrullDim_eq,
    (f.fiberHomeo (d.f z)).isHomeomorph.topologicalKrullDim_eq]
  exact (flatFinitePreimage (f := ν.f) hFc).trans hFE

end ResolvedFibre

end BCHM.BPF
end
