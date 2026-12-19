module

public import BCHM.Session5.FinitePair
public import BCHM.Session5.MovMulti
public import BCHM.NefReductionSteps
public import BCHM.Session5.DimCurve
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.BirationalIsIso

/-! Finite images on closed fibres and descent through a projective modification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X W Y : Variety k}

theorem finiteImageOfCountable [Uncountable k] (f : W.S ⟶ Y.S)
    (hf : f ≫ Y.toSpec = W.toSpec) (V : Set W.S) (hv : IsClosed V)
    (h : (f '' {w : W.S | w ∈ V ∧ IsClosed ({w} : Set W.S)}).Countable) :
    (f '' V).Finite := by
  let S := f '' {w : W.S | w ∈ V ∧ IsClosed ({w} : Set W.S)}
  have : Countable S := h.to_subtype
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := {}
  have : NoetherianSpace V := NoetherianSpace.set V
  have hcomp (B : Set V) (hb : B ∈ irreducibleComponents V) :
      (f '' (Subtype.val '' B)).Finite := by
    have hir : IsIrreducible (Subtype.val '' B) :=
      hb.1.image _ continuous_subtypeVal.continuousOn
    have hcl := hv.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ hb)
    obtain ⟨x,hx⟩ := QuasiSober.sober hir hcl
    obtain ⟨T,j,hj,_,he⟩ := pointClosure x
    have hr : Set.range j = Subtype.val '' B := he.trans hx.def
    let Z (s : S) := (j ≫ f) ⁻¹' {s.val}
    have hz (s : S) : IsClosed (Z s) := by
      obtain ⟨y,⟨w,⟨_,hw⟩,rfl⟩⟩ := s
      exact (closedImage f hf w hw).preimage (j ≫ f).continuous
    obtain ⟨s,hs⟩ : ∃ s : S, Z s = Set.univ := by
      by_contra! hn
      obtain ⟨t,_,ht,ht'⟩ := avoidClosed Z (fun s => ⟨hz s,hn s⟩) ⊤
        ⟨genericPoint T.S,trivial⟩
      have hm : j t ∈ V := by
        obtain ⟨v,_,he'⟩ := hr.le (Set.mem_range_self t)
        exact he' ▸ v.property
      exact ht' ⟨f (j t),j t,⟨hm,closedImage j hj.2 t ht⟩,rfl⟩ rfl
    refine (Set.finite_singleton s.val).subset ?_
    rintro _ ⟨v,hv',rfl⟩
    obtain ⟨t,rfl⟩ := hr.ge hv'
    exact (show t ∈ Z s from hs.ge (Set.mem_univ t))
  refine (NoetherianSpace.finite_irreducibleComponents.biUnion hcomp).subset ?_
  rintro _ ⟨w,hw,rfl⟩
  let z : V := ⟨w,hw⟩
  exact Set.mem_iUnion₂.mpr ⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z,
    w,⟨z,mem_irreducibleComponent,rfl⟩,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem descendFiniteImage [IsAlgClosed k] (hn : IsNormal X.S)
    (a : Modification W X) (f : W.S ⟶ Y.S) (hf : f ≫ Y.toSpec = W.toSpec)
    (hy : IsHProjective Y.toSpec)
    (h : ∀ x : X.S, IsClosed ({x} : Set X.S) → (f '' (a.f ⁻¹' {x})).Finite) :
    ∃ g : X.S ⟶ Y.S, g ≫ Y.toSpec = X.toSpec ∧ a.f ≫ g = f := by
  let i := pullback.lift a.f f (a.projective.2.trans hf.symm)
  let u := pullback.fst X.toSpec Y.toSpec
  let v := pullback.snd X.toSpec Y.toSpec
  have hu : IsProjectiveMorphism u :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry Y.toSpec X.toSpec) (Iso.refl _)
      (by simp [u]) (IsProjectiveMorphism.baseChange hy X.toSpec)
  have := isProper_of_isProjectiveMorphism u hu
  have h₁ : i ≫ u = a.f := pullback.lift_fst _ _ _
  have h₂ : i ≫ v = f := pullback.lift_snd _ _ _
  have hi := IsProjectiveMorphism.of_comp i u (by rw [h₁];exact a.projective.1)
  have := isProper_of_isProjectiveMorphism i hi
  have : IsProper (i ≫ u) := inferInstance
  have := graphImageIntegral i
  let p := i.imageι ≫ u
  let q := i.imageι ≫ v
  have he : i.toImage ≫ p = a.f := by
    unfold p
    rw [← Category.assoc, Scheme.Hom.toImage_imageι,h₁]
  have he' : i.toImage ≫ q = f := by
    unfold q
    rw [← Category.assoc, Scheme.Hom.toImage_imageι,h₂]
  have : IsProper i.toImage := by
    have : IsProper (i.toImage ≫ i.imageι) := by rw [Scheme.Hom.toImage_imageι]; infer_instance
    exact IsProper.of_comp i.toImage i.imageι
  have hs : Function.Surjective i.toImage :=
    Set.range_eq_univ.mp (i.toImage.isClosedMap.isClosed_range.closure_eq.symm.trans
      i.toImage.denseRange.closure_range)
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨w,hw⟩ := Resolution.surjective a x
    exact ⟨i.toImage w,(congrArg (fun l : W.S ⟶ X.S => l w) he).trans hw⟩
  have hb := birationalAfterSurjection i.toImage p hs hp (by rw [he]; exact a.birational)
  have := varietyFiniteType X
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have : AlgebraicGeometry.IsFinite p := by
    have : HasAffineProperty @AlgebraicGeometry.IsFinite.{u}
        (fun X _ l _ => IsAffine X ∧ RingHom.Finite (l.appTop).hom) := inferInstance
    refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := @AlgebraicGeometry.IsFinite.{u}) (f := p) ?_
    intro x
    obtain ⟨z,hz,hcl⟩ := nonempty_inter_closedPoints
      (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
    have hfin : (i '' ((i ≫ u) ⁻¹' {z})).Finite := by
      let S := Dimension.CurveTheory.point k
      have hk : X.toSpec ≫ S.toSpec = X.toSpec := Category.comp_id _
      refine (finitePairInProduct hk Y.toSpec z hcl (h z hcl)).subset ?_
      rintro _ ⟨w,hw,rfl⟩
      rw [h₁] at hw
      exact ⟨(congrArg (fun l : W.S ⟶ X.S => l w) h₁).trans hw,
        w,hw, (congrArg (fun l : W.S ⟶ Y.S => l w) h₂).symm⟩
    obtain ⟨O,ho,hO⟩ :=
      exists_finite_imageι_comp_morphismRestrict_of_finite_image_preimage i u z hfin
    exact ⟨O,(specializes_iff_mem_closure.mpr hz).mem_open O.isOpen ho,hO⟩
  have := isIso_of_isIntegralHom_of_isBirational_of_isNormal p hb
  have hcomp : p ≫ X.toSpec = q ≫ Y.toSpec := by
    unfold p q u v
    rw [Category.assoc,Category.assoc,pullback.condition]
  exact ⟨inv p ≫ q, by rw [Category.assoc,← hcomp,IsIso.inv_hom_id_assoc],
    by rw [← he,Category.assoc,IsIso.hom_inv_id_assoc,he']⟩

end BCHM.NR
end
