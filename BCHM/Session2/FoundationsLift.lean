module

public import BCHM.Session2.ResolutionProduct
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Lift a curve by cutting the projective closure of a lift of its generic
point. The point-closure and two-point curve constructions are the ones
in Session5.MovMulti and MovStrict, used here before the relative tests. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open Stacks.Algebraization.CurveThroughPoints
open scoped Classical
universe u
namespace BCHM.Foundations
variable {k : Type u} [Field k] {X Z U W : Variety k}

/-- The closure of a point of a variety, with its reduced structure. -/
theorem pointClosure (x : W.S) : ∃ (R : Variety k) (j : R.S ⟶ W.S),
    ProjectiveOver j ∧ IsClosedImmersion j ∧ Set.range j = closure {x} := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set W.S))
  let i := I.subschemeι
  have e : Set.range i = closure {x} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (e.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have hi := Resolution.finiteProjective (X := W) i
  let R : Variety k := ⟨I.subscheme, i ≫ W.toSpec, Resolution.quasiProjective_comp i hi⟩
  exact ⟨R,i,⟨hi,rfl⟩,inferInstance,e⟩

private theorem curveCoverOfNonconstant (A : Curve X) (C : Curve Z) (g : A.T.S ⟶ C.T.S)
    (h : g ≫ C.T.toSpec = A.T.toSpec)
    (hn : ∃ x y, g x ≠ g y) :
    AlgebraicGeometry.IsFinite g ∧ Function.Surjective g := by
  have := isProper_of_isProjectiveMorphism A.T.toSpec A.proper
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  have : IsVariety k A.T.toSpec := IsVariety.mk
  have : IsVariety k C.T.toSpec := IsVariety.mk
  have : IsCurve k A.T.toSpec := (isCurve_iff k A.T.toSpec).mpr ⟨inferInstance,A.dim⟩
  have : IsCurve k C.T.toSpec := (isCurve_iff k C.T.toSpec).mpr ⟨inferInstance,C.dim⟩
  have hnc : ¬ ∃ y : C.T.S, ∀ x : A.T.S, g.base x = y := by
    rintro ⟨w,hw⟩
    obtain ⟨x,y,hxy⟩ := hn
    exact hxy ((hw x).trans (hw y).symm)
  have hg := isFinite_of_not_constant k A.T.toSpec C.T.toSpec g h hnc
  have he := map_genericPoint_of_not_constant k A.T.toSpec C.T.toSpec g hnc
  have hc := g.isClosedMap _ isClosed_univ
  rw [Set.image_univ] at hc
  exact ⟨hg,fun y => (genericPoint_specializes y).mem_closed hc ⟨_,he⟩⟩

private theorem curveThroughClosedSet (X : Variety k) (hp : IsHProjective X.toSpec)
    (V : IrreducibleCloseds X.S) (hd : topologicalKrullDim (V : Set X.S) = 1)
    {p q : X.S} (h₁ : p ∈ (V : Set X.S)) (h₂ : q ∈ (V : Set X.S)) (hne : p ≠ q) :
    ∃ A : Curve X, p ∈ Set.range A.f ∧ q ∈ Set.range A.f ∧ Set.range A.f = (V : Set X.S) := by
  obtain ⟨x,hx⟩ := QuasiSober.sober V.isIrreducible' V.isClosed'
  obtain ⟨Y,j,hj,hi,he⟩ := pointClosure x
  obtain ⟨W,a,hw,_⟩ := Resolution.normalization Y
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have he' : Set.range j = (V : Set X.S) := he.trans hx.def
  have he'' : Set.range (a.f ≫ j) = (V : Set X.S) := by
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective a),Set.image_univ,he']
  have hdim : topologicalKrullDim W.S = 1 := by
    rw [(Resolution.birational a).topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap]
    exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr he')).isHomeomorph.topologicalKrullDim_eq.trans hd
  have hproj : IsHProjective W.toSpec := by
    rw [← a.projective.2,← hj.2]
    exact IsProjectiveMorphism.comp a.projective.1 (IsProjectiveMorphism.comp hj.1 hp)
  have hm : p ∈ Set.range (a.f ≫ j) := he''.ge h₁
  have hm' : q ∈ Set.range (a.f ≫ j) := he''.ge h₂
  refine ⟨⟨W,hw,hdim,hproj,a.f ≫ j,by rw [Category.assoc,hj.2,a.projective.2],?_⟩,hm,hm',he''⟩
  obtain ⟨x,rfl⟩ := hm
  obtain ⟨y,rfl⟩ := hm'
  exact ⟨x,y,hne⟩

private theorem throughPair (X : Variety k) (hp : IsHProjective X.toSpec)
    {x y : X.S} (hx : IsClosed ({x} : Set X.S)) (hy : IsClosed ({y} : Set X.S))
    (hne : x ≠ y) : ∃ C : Curve X, x ∈ Set.range C.f ∧ y ∈ Set.range C.f := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let V : IrreducibleCloseds X.S := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  obtain ⟨A,hd,h₁,h₂⟩ := exists_dim_one_of_mem X.toSpec V (Set.mem_univ x) (Set.mem_univ y) hx hy hne
  obtain ⟨C,hx,hy,_⟩ := curveThroughClosedSet X hp A hd h₁ h₂ hne
  exact ⟨C,hx,hy⟩

private theorem component {f : X.S ⟶ Z.S} (hp : ProjectiveOver f)
    (C : Curve Z) (hs : C.f (genericPoint C.T.S) ∈ Set.range f) :
    ∃ (Y : Variety k) (a : Y.S ⟶ X.S) (b : Y.S ⟶ C.T.S) (p q : Y.S),
      IsHProjective Y.toSpec ∧ a ≫ X.toSpec = Y.toSpec ∧ b ≫ C.T.toSpec = Y.toSpec ∧
      a ≫ f = b ≫ C.f ∧ IsClosed ({p} : Set Y.S) ∧ IsClosed ({q} : Set Y.S) ∧
      f (a p) ≠ f (a q) := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := C.f) x _ hx
  let i := pullback.fst f C.f
  let g := pullback.snd f C.f
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({w} : Set (pullback f C.f : Scheme.{u})))
  let c := I.subschemeι
  have ec : Set.range c = closure {w} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (ec.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let b := c ≫ g
  have hb : IsHProjective b := IsHProjective.comp_isClosedImmersion c
    (IsProjectiveMorphism.baseChange hp.1 C.f)
  have hy : IsHProjective (b ≫ C.T.toSpec) := IsProjectiveMorphism.comp hb C.proper
  have := isProper_of_isProjectiveMorphism (b ≫ C.T.toSpec) hy
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (b ≫ C.T.toSpec)
  let Y : Variety k := ⟨I.subscheme,b ≫ C.T.toSpec,hy.isHQuasiProjective⟩
  let a : Y.S ⟶ X.S := c ≫ i
  have hcomp : a ≫ f = b ≫ C.f := by
    unfold a b i g
    rw [Category.assoc,Category.assoc,pullback.condition]
  have ha : a ≫ X.toSpec = Y.toSpec := by
    rw [← hp.2,← Category.assoc,hcomp,Category.assoc,C.overK]
  have := LocallyOfFiniteType.jacobsonSpace (b ≫ C.T.toSpec)
  obtain ⟨p,_,hpc⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := Y.S))
    isClosed_univ.isLocallyClosed
  have hz : IsClosed ({f (a p)} : Set Z.S) := by
    have : LocallyOfFiniteType Z.toSpec := by
      obtain ⟨n, j, _, _, he⟩ := Z.quasiProjective
      have := isProper_projectiveSpaceOver n (Spec (CommRingCat.of k))
      rw [← he]
      infer_instance
    have := LocallyOfFiniteType.jacobsonSpace Z.toSpec
    have : LocallyOfFiniteType ((a ≫ f) ≫ Z.toSpec) := by
      rw [Category.assoc,hp.2,ha]
      exact inferInstanceAs (LocallyOfFiniteType (b ≫ C.T.toSpec))
    have := locallyOfFiniteType_of_comp (a ≫ f) Z.toSpec
    exact (a ≫ f).closedPoints_subset_preimage_closedPoints hpc
  have hq' : ((a ≫ f) ⁻¹' ({f (a p)} : Set Z.S)ᶜ).Nonempty := by
    obtain ⟨q,hq⟩ := show w ∈ Set.range c from ec.ge (subset_closure (Set.mem_singleton _))
    refine ⟨q,?_⟩
    have hηq : b q = genericPoint C.T.S := by
      change g (c q) = _
      rw [hq]
      exact hw
    change (a ≫ f) q ≠ f (a p)
    rw [hcomp,Scheme.Hom.comp_apply,hηq]
    intro h
    have hh (z : C.T.S) : C.f z = f (a p) :=
      ((genericPoint_specializes z).map C.f.continuous).mem_closed hz h
    obtain ⟨x,y,hne⟩ := C.nonconstant
    exact hne ((hh x).trans (hh y).symm)
  obtain ⟨q,hq,hqc⟩ := nonempty_inter_closedPoints hq'
    (hz.isOpen_compl.preimage (a ≫ f).continuous).isLocallyClosed
  exact ⟨Y,a,b,p,q,hy,ha,rfl,hcomp,hpc,hqc,Ne.symm hq⟩

/-- A projective map only needs to hit the generic point of the given
curve to lift it after passing to a finite cover. -/
theorem coverLiftAt (f : X.S ⟶ Z.S) (hp : ProjectiveOver f)
    (C : Curve Z) (hs : C.f (genericPoint C.T.S) ∈ Set.range f) :
    ∃ (A : Curve X) (g : A.T.S ⟶ C.T.S), AlgebraicGeometry.IsFinite g ∧
      Function.Surjective g ∧ g ≫ C.f = A.f ≫ f := by
  obtain ⟨Y,a,b,p,q,hY,ha,hb,he,hp',hq',hne⟩ := component hp C hs
  have hn : a p ≠ a q := fun h => hne (congrArg f h)
  obtain ⟨L,⟨u,hu⟩,⟨v,hv⟩⟩ := throughPair Y hY hp' hq' (fun h => hn (congrArg a h))
  have h₁ : (L.f ≫ a) u = a p := congrArg a hu
  have h₂ : (L.f ≫ a) v = a q := congrArg a hv
  let A : Curve X := ⟨L.T,L.normal,L.dim,L.proper,L.f ≫ a,by rw [Category.assoc,ha,L.overK],
    ⟨u,v,by rw [h₁,h₂]; exact hn⟩⟩
  let g : A.T.S ⟶ C.T.S := L.f ≫ b
  have hg : g ≫ C.f = A.f ≫ f := by
    change (L.f ≫ b) ≫ C.f = (L.f ≫ a) ≫ f
    rw [Category.assoc,Category.assoc,he]
  have hn' : f (A.f u) ≠ f (A.f v) := by
    change f ((L.f ≫ a) u) ≠ f ((L.f ≫ a) v)
    rw [h₁,h₂]
    exact hne
  have hng : g u ≠ g v := by
    change (A.f ≫ f) u ≠ (A.f ≫ f) v at hn'
    rw [← hg] at hn'
    exact fun e => hn' (congrArg C.f e)
  have hk : g ≫ C.T.toSpec = A.T.toSpec := by
    rw [← C.overK,← Category.assoc,hg,Category.assoc,hp.2,A.overK]
  obtain ⟨hi,hs⟩ := curveCoverOfNonconstant A C g hk ⟨u,v,hng⟩
  exact ⟨A,g,hi,hs,hg⟩

theorem coverLift (f : X.S ⟶ Z.S) (hp : ProjectiveOver f) (hs : Function.Surjective f)
    (C : Curve Z) :
    ∃ (A : Curve X) (g : A.T.S ⟶ C.T.S), AlgebraicGeometry.IsFinite g ∧
      Function.Surjective g ∧ g ≫ C.f = A.f ≫ f :=
  coverLiftAt f hp C (hs _)

end BCHM.Foundations
end
