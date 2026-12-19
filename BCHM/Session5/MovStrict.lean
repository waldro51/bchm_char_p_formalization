module

public import BCHM.Applications
public import BCHM.Session5.MovContractions
public import BCHM.Session5.MovGeneral
public import BCHM.Session5.MovHorizontal
public import BCHM.Session5.MovMulti
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Zero
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension

/-! A component through a prescribed point of the flat locus and a finite curve cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Z U W : Variety k}

theorem curveCoverOfNonconstant (A : Curve X) (C : Curve Z) (g : A.T.S ⟶ C.T.S)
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

theorem curveThroughClosedSet (X : Variety k) (hp : IsHProjective X.toSpec)
    (V : IrreducibleCloseds X.S) (hd : topologicalKrullDim (V : Set X.S) = 1)
    {p q : X.S} (h₁ : p ∈ (V : Set X.S)) (h₂ : q ∈ (V : Set X.S)) (hne : p ≠ q) :
    ∃ A : Curve X, Meets A p ∧ Meets A q ∧ Set.range A.f = (V : Set X.S) := by
  obtain ⟨x,hx⟩ := QuasiSober.sober V.isIrreducible' V.isClosed'
  obtain ⟨Y,j,hj,hi,he⟩ := pointClosure x
  obtain ⟨W,a,hw,_⟩ := Resolution.normalization Y
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have he' : Set.range j = (V : Set X.S) := he.trans hx.def
  have he'' : Set.range (a.f ≫ j) = (V : Set X.S) := by
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective a),Set.image_univ,he']
  have hdim : topologicalKrullDim W.S = 1 := by
    rw [a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap]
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

/-- Over the flat open, the base change of a parametrized curve contains
a projective component through the prescribed point dominating the curve. -/
theorem componentThroughPoint {f : X.S ⟶ Z.S} (hp : ProjectiveOver f)
    (V : Z.S.Opens) [Flat (f ∣_ V)] (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (hv : f x ∈ V) (C : Curve Z) (hc : Meets C (f x)) :
    ∃ (Y : Variety k) (a : Y.S ⟶ X.S) (b : Y.S ⟶ C.T.S) (p q : Y.S),
      IsHProjective Y.toSpec ∧ a ≫ X.toSpec = Y.toSpec ∧ b ≫ C.T.toSpec = Y.toSpec ∧
      a ≫ f = b ≫ C.f ∧ IsClosed ({p} : Set Y.S) ∧ IsClosed ({q} : Set Y.S) ∧
      a p = x ∧ f (a p) ≠ f (a q) := by
  obtain ⟨t,ht⟩ := hc
  let F := f ∣_ V
  let G := C.f ∣_ V
  let x' : f ⁻¹ᵁ V := ⟨x,hv⟩
  let t' : C.f ⁻¹ᵁ V := ⟨t,show C.f t ∈ V from ht.symm ▸ hv⟩
  have he : F x' = G t' := Subtype.ext ((morphismRestrict_base_coe f V x').trans
    (ht.symm.trans (morphismRestrict_base_coe C.f V t').symm))
  obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := F) (g := G) x' t' he
  let j := pullback.fst F G ≫ (f ⁻¹ᵁ V).ι
  let r := pullback.snd F G ≫ (C.f ⁻¹ᵁ V).ι
  have e : j ≫ f = r ≫ C.f := by
    unfold j r
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,← morphismRestrict_ι,
      ← Category.assoc,← Category.assoc, pullback.condition]
  let m := pullback.lift j r e
  let i := pullback.fst f C.f
  let g := pullback.snd f C.f
  have ei (z : (pullback F G : Scheme.{u})) : i (m z) = j z :=
    congrArg (fun u : pullback F G ⟶ X.S => u z) (pullback.lift_fst _ _ _)
  have eg (z : (pullback F G : Scheme.{u})) : g (m z) = r z :=
    congrArg (fun u : pullback F G ⟶ C.T.S => u z) (pullback.lift_snd _ _ _)
  have hη : genericPoint C.T.S ∈ C.f ⁻¹ᵁ V :=
    (genericPoint_specializes t).mem_open (C.f ⁻¹ᵁ V).isOpen t'.property
  let η : C.f ⁻¹ᵁ V := ⟨_,hη⟩
  have hh : η ⤳ pullback.snd F G w :=
    Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes _)
  obtain ⟨w',hs,he'⟩ := Flat.generalizingMap (pullback.snd F G) hh
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({m w'} : Set (pullback f C.f : Scheme.{u})))
  let c := I.subschemeι
  have ec : Set.range c = closure {m w'} := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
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
  have hx' : (a ⁻¹' {x}).Nonempty := by
    obtain ⟨p,hp⟩ := show m w ∈ Set.range c from ec.ge
      (specializes_iff_mem_closure.mp (hs.map m.continuous))
    refine ⟨p,?_⟩
    change i (c p) = x
    rw [hp,ei]
    exact congrArg Subtype.val hw
  have hxz := NR.closedImage f hp.2 x hx
  have hq' : (a ⁻¹' (f ⁻¹' ({f x} : Set Z.S)ᶜ)).Nonempty := by
    obtain ⟨q,hq⟩ := show m w' ∈ Set.range c from ec.ge (subset_closure (Set.mem_singleton _))
    refine ⟨q,?_⟩
    have hηq : b q = genericPoint C.T.S := by
      change g (c q) = _
      rw [hq,eg]
      exact congrArg Subtype.val he'
    change (a ≫ f) q ≠ f x
    rw [hcomp,Scheme.Hom.comp_apply,hηq]
    intro h
    have hh (z : C.T.S) : C.f z = f x :=
      ((genericPoint_specializes z).map C.f.continuous).mem_closed hxz h
    obtain ⟨x,y,hne⟩ := C.nonconstant
    exact hne ((hh x).trans (hh y).symm)
  have := LocallyOfFiniteType.jacobsonSpace (b ≫ C.T.toSpec)
  obtain ⟨p,hp',hc⟩ := nonempty_inter_closedPoints hx' (hx.preimage a.continuous).isLocallyClosed
  obtain ⟨q,hq,hc'⟩ := nonempty_inter_closedPoints hq'
    ((hxz.isOpen_compl.preimage f.continuous).preimage a.continuous).isLocallyClosed
  exact ⟨Y,a,b,p,q,hy,ha,rfl,hcomp,hc,hc',hp',by rw [show a p = x from hp']; exact Ne.symm hq⟩

end BCHM.NV
end

/-! Irreducibility and dimension comparison for general fibres of contractions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y W U : Variety k}

theorem projectiveOverPoint (f : X.S ⟶ Y.S) (hp : ProjectiveOver f)
    (y : Y.S) (hy : IsClosed ({y} : Set Y.S)) (hc : ∀ x, f x = y) : IsHProjective X.toSpec := by
  have := NR.varietyFiniteType Y
  have := NR.varietyFiniteType X
  have := X.quasiProjective.isSeparated
  have := isProper_of_isProjectiveMorphism f hp.1
  have := isClosed_singleton_iff_isClosedImmersion.mp hy
  have h0 : topologicalKrullDim (Spec (Y.S.residueField y)) = 0 := by
    refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
    let T := Spec (Y.S.residueField y)
    have : Nonempty (IrreducibleCloseds T) :=
      ⟨⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩⟩
    exact Order.krullDim_nonneg
  have := isFinite_of_finiteType_of_dimension_zero k (Y.S.fromSpecResidueField y ≫ Y.toSpec) h0
  have : Surjective (f.fiberι y) := by
    rw [surjective_iff,← Set.range_eq_univ,f.range_fiberι]
    exact Set.eq_univ_of_forall hc
  have h : IsProper (f.fiberι y ≫ X.toSpec) := by
    rw [← hp.2, ← Category.assoc, f.fiber_fac, Category.assoc]
    have : IsProper (f.fiberToSpecResidueField y) :=
      isProper_of_isProjectiveMorphism _ (IsProjectiveMorphism.baseChange hp.1 (Y.S.fromSpecResidueField y))
    infer_instance
  have := UniversallyClosed.of_comp_surjective (f.fiberι y) X.toSpec
  have : IsProper X.toSpec := {}
  exact isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.mpr ⟨X.quasiProjective,this⟩

theorem dimensionNat (X : Variety k) : topologicalKrullDim X.S =
    (((topologicalKrullDim X.S).unbotD 0).toNat : WithBot ℕ∞) := by
  have := NR.varietyFiniteType X
  have := X.compact
  exact eq_natCast_unbotD_toNat (fun h =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty X.S).mp h).false (genericPoint X.S))
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType k X.toSpec)

set_option backward.isDefEq.respectTransparency.types false in
theorem irreducibleOverOpen (f : X.S ⟶ Y.S) (O : Y.S.Opens)
    (hi : GeometricallyIrreducible (f ∣_ O)) (y : Y.S) (hy : y ∈ O) :
    IsIrreducible (f ⁻¹' {y}) := by
  let z : O.toScheme := ⟨y,hy⟩
  let g := f ∣_ O
  have h : IsIrreducible (g ⁻¹' {z}) := by
    rw [← g.range_fiberι,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (g.fiberι _).continuous.continuousOn
  have he : (f ⁻¹ᵁ O).ι '' (g ⁻¹' {z}) = f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (morphismRestrict_base_coe f O x).symm.trans (congrArg Subtype.val (show g x = z from hx))
    · intro hx
      let t : f ⁻¹ᵁ O := ⟨x,show f x ∈ O from (show f x = y from hx).symm ▸ hy⟩
      exact ⟨t,Subtype.ext ((morphismRestrict_base_coe f O t).trans hx),rfl⟩
  rw [← he]
  exact h.image _ (f ⁻¹ᵁ O).ι.continuous.continuousOn

theorem dimImage (f : X.S ⟶ Y.S) (hs : Function.Surjective f) :
    topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range (fun x : X.S => f x)))).subscheme =
      topologicalKrullDim Y.S := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range f))
  let j := I.subschemeι
  have he : Set.range j = Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_closure,hs.range_eq,closure_univ]
  exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr he).trans (Homeomorph.Set.univ _))).isHomeomorph.topologicalKrullDim_eq

set_option backward.isDefEq.respectTransparency.types false in
theorem genericFibreDimension (f : X.S ⟶ Y.S) (hc : Contraction f) (hx : IsNormal X.S) :
    VeryGeneral X fun x => IsIrreducible (f ⁻¹' {f x}) ∧
      topologicalKrullDim (f ⁻¹' {f x}) =
        (((topologicalKrullDim X.S).unbotD 0).toNat -
          ((topologicalKrullDim Y.S).unbotD 0).toNat : ℕ) := by
  obtain ⟨O,ho,_,hi⟩ := Applications.spreadIrreducible f hc hx
  have := NR.varietyFiniteType X
  have := NR.varietyFiniteType Y
  have := isProper_of_isProjectiveMorphism f hc.1.1
  obtain ⟨hu,hd⟩ := isOpen_and_dense_setOf_topologicalKrullDimAt_fiber_eq k
    X.toSpec Y.toSpec f hc.1.2 _ (by rw [dimImage f hc.2.2.1])
  let V := (f ⁻¹ᵁ O) ⊓ (⟨_,hu⟩ : X.S.Opens)
  have hne : (V : Set X.S).Nonempty := by
    obtain ⟨x,hx⟩ := hc.2.2.1 (genericPoint Y.S)
    exact hd.inter_open_nonempty _ (f ⁻¹ᵁ O).isOpen ⟨x,show f x ∈ O from hx.symm ▸ ho⟩
  refine ⟨fun _ => (V : Set X.S)ᶜ,fun _ => ⟨V.isOpen.isClosed_compl,?_⟩,?_⟩
  · obtain ⟨x,hx⟩ := hne
    exact fun e => e.ge (Set.mem_univ _) hx
  intro x _ h
  have hv : x ∈ V := not_not.mp (h 0)
  have hirr := irreducibleOverOpen f O hi _ hv.1
  have : IrreducibleSpace (f ⁻¹' {f x}) := Subtype.irreducibleSpace hirr
  have : IrreducibleSpace (f.fiber (f x)) :=
    (f.fiberHomeo (f x)).irreducibleSpace_iff.mpr inferInstance
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  refine ⟨hirr,?_⟩
  rw [← (f.fiberHomeo (f x)).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible (Y.S.residueField (f x)) _
      (f.fiberToSpecResidueField (f x)) (f.asFiber x)]
  exact hv.2

end BCHM.NV
end

/-! Complete curves through points on an irreducible fibre and horizontal multisections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open Stacks.Algebraization.CurveThroughPoints
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Z W Y U : Variety k}

theorem throughPair (X : Variety k) (hp : IsHProjective X.toSpec)
    {x y : X.S} (hx : IsClosed ({x} : Set X.S)) (hy : IsClosed ({y} : Set X.S))
    (hne : x ≠ y) : ∃ C : Curve X, Meets C x ∧ Meets C y := by
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  let V : IrreducibleCloseds X.S := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  obtain ⟨A,hd,h₁,h₂⟩ := exists_dim_one_of_mem X.toSpec V (Set.mem_univ x) (Set.mem_univ y) hx hy hne
  obtain ⟨C,hx,hy,_⟩ := curveThroughClosedSet X hp A hd h₁ h₂ hne
  exact ⟨C,hx,hy⟩

theorem verticalPair (f : W.S ⟶ Y.S) (hf : ProjectiveOver f)
    {p q : W.S} (hp : IsClosed ({p} : Set W.S)) (hq : IsClosed ({q} : Set W.S))
    (hpq : p ≠ q) (h : f q = f p) (hi : IsIrreducible (f ⁻¹' {f p})) :
    ∃ A : Curve W, Meets A p ∧ Meets A q ∧ A.Vertical f := by
  have hc := NR.closedImage f hf.2 p hp
  obtain ⟨x,hx⟩ := QuasiSober.sober hi (hc.preimage f.continuous)
  obtain ⟨X,j,hj,hcl,he⟩ := pointClosure x
  have e : Set.range j = f ⁻¹' {f p} := he.trans hx.def
  have hproj : ProjectiveOver (j ≫ f) := ⟨IsProjectiveMorphism.comp hj.1 hf.1,
    by rw [Category.assoc,hf.2,hj.2]⟩
  have hconst (u : X.S) : f (j u) = f p := e.le (Set.mem_range_self _)
  have hx := projectiveOverPoint (j ≫ f) hproj (f p) hc hconst
  obtain ⟨a,ha⟩ := e.ge (show p ∈ f ⁻¹' {f p} from rfl)
  obtain ⟨b,hb⟩ := e.ge (show q ∈ f ⁻¹' {f p} from h)
  have hca : IsClosed ({a} : Set X.S) := j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    (by rw [Set.image_singleton,ha]; exact hp)
  have hcb : IsClosed ({b} : Set X.S) := j.isClosedEmbedding.isClosed_iff_image_isClosed.mpr
    (by rw [Set.image_singleton,hb]; exact hq)
  obtain ⟨C,⟨u,hu⟩,⟨v,hv⟩⟩ := throughPair X hx hca hcb (fun h => hpq
    (ha.symm.trans ((congrArg j h).trans hb)))
  have he₁ : (C.f ≫ j) u = p := (congrArg j hu).trans ha
  have he₂ : (C.f ≫ j) v = q := (congrArg j hv).trans hb
  exact ⟨⟨C.T,C.normal,C.dim,C.proper,C.f ≫ j,by rw [Category.assoc,hj.2,C.overK],
    ⟨u,v,by rw [he₁,he₂]; exact hpq⟩⟩,⟨u,he₁⟩,⟨v,he₂⟩,
    fun x y => (hconst (C.f x)).trans (hconst (C.f y)).symm⟩

theorem liftThroughFlatPoint (f : X.S ⟶ Z.S) (hp : ProjectiveOver f)
    (V : Z.S.Opens) [Flat (f ∣_ V)] (x : X.S) (hx : IsClosed ({x} : Set X.S))
    (hv : f x ∈ V) (C : Curve Z) (hc : Meets C (f x)) :
    ∃ (A : Curve X) (g : A.T.S ⟶ C.T.S), Meets A x ∧ ¬ A.Vertical f ∧
      AlgebraicGeometry.IsFinite g ∧ Function.Surjective g ∧ g ≫ C.f = A.f ≫ f := by
  obtain ⟨Y,a,b,p,q,hY,ha,hb,he,hp',hq',hx',hne⟩ := componentThroughPoint hp V x hx hv C hc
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
  exact ⟨A,g,⟨u,h₁.trans hx'⟩,fun hv => hn' (hv u v),hi,hs,hg⟩

theorem veryGeneralMultisection (f : X.S ⟶ Z.S) (hf : Contraction f) :
    VeryGeneral X fun x => ∀ C : Curve Z, Meets C (f x) →
      ∃ (A : Curve X) (g : A.T.S ⟶ C.T.S), Meets A x ∧ ¬ A.Vertical f ∧
        AlgebraicGeometry.IsFinite g ∧ Function.Surjective g ∧ g ≫ C.f = A.f ≫ f := by
  have := isProper_of_isProjectiveMorphism f hf.1.1
  obtain ⟨V,hV,hflat,_⟩ := exists_dense_open_flat_finitePresentation_structureSheaf f
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at hflat
  refine ⟨fun _ => ((f ⁻¹ᵁ V) : Set X.S)ᶜ,fun _ => ⟨(f ⁻¹ᵁ V).isOpen.isClosed_compl,?_⟩,
    fun x hx hu => liftThroughFlatPoint f hf.1 V x hx (not_not.mp (hu 0))⟩
  obtain ⟨z,hz⟩ := hV.nonempty
  obtain ⟨x,rfl⟩ := hf.2.2.1 z
  exact fun e => e.ge (Set.mem_univ x) hz

theorem strictFibreDimension (W : Variety k) {A B : Set W.S}
    (hA : IsIrreducible A) (hc : IsClosed A)
    (hB : IsIrreducible B) (hd : IsClosed B) (h : A ⊂ B) :
    topologicalKrullDim A < topologicalKrullDim B := by
  have := W.compact
  have := NR.varietyFiniteType W
  let S : IrreducibleCloseds W.S := ⟨A,hA,hc⟩
  let T : IrreducibleCloseds W.S := ⟨B,hB,hd⟩
  have hst : S < T := SetLike.coe_ssubset_coe.mp h
  have hfin : Order.height S ≠ ⊤ := by
    intro h
    have hh := Order.height_le_krullDim S
    rw [h] at hh
    exact topologicalKrullDim_ne_top_of_locallyOfFiniteType k W.toSpec (top_le_iff.mp hh)
  rw [show topologicalKrullDim A = _ from topologicalKrullDim_eq_height S,
    show topologicalKrullDim B = _ from topologicalKrullDim_eq_height T]
  exact WithBot.coe_lt_coe.mpr (Order.height_strictMono hst (lt_top_iff_ne_top.mpr hfin))

end BCHM.NV
end

/-! A fibrewise comparison on the graph of a null quotient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

theorem horizontalNullThrough [IsAlgClosed k] [Uncountable k]
    (P : LimitProblem π ζ) (S : MovingSequence P) (h : NullFamily S.G) :
    VeryGeneral X fun x => ∃ C : Curve X, Meets C x ∧ ¬ C.Vertical P.f ∧
      NullCurve S.total C := by
  have hg := h.through.pull P.f P.contraction.1.2 P.contraction.2.2.1.denseRange
  apply ((hg.inter (veryGeneralMultisection P.f P.contraction)).inter (horizontalNullLift S)).imp
  rintro x ⟨⟨⟨C,hc,hn⟩,hu⟩,hl⟩
  obtain ⟨A,g,ha,hv,hi,hs,he⟩ := hu C hc
  exact ⟨A,ha,hv,hl A ha C hn g hi hs he⟩

theorem graphPointUnique (Q : MapGraph π) (O : X.S.Opens) [IsIso (Q.a.f ∣_ O)]
    {w y : Q.W.S} (hw : Q.a.f w ∈ O) (he : Q.a.f y = Q.a.f w) : y = w := by
  let u : Q.a.f ⁻¹ᵁ O := ⟨y,show Q.a.f y ∈ O from he.symm ▸ hw⟩
  let v : Q.a.f ⁻¹ᵁ O := ⟨w,hw⟩
  apply congrArg Subtype.val (show u = v from ?_)
  apply (Q.a.f ∣_ O).homeomorph.injective
  exact Subtype.ext ((morphismRestrict_base_coe Q.a.f O u).trans
    (he.trans (morphismRestrict_base_coe Q.a.f O v).symm))

theorem containsFibre (d : X.S ⟶ Z.S) (hd : Contraction d) (hx : IsNormal X.S)
    (Q : MapGraph π)
    (hc : Contraction Q.b) (O : X.S.Opens) [IsIso (Q.a.f ∣_ O)] (w : Q.W.S)
    (hw : Q.a.f w ∈ O) (hcl : IsClosed ({w} : Set Q.W.S))
    (hi : IsIrreducible ((Q.a.f ≫ d) ⁻¹' {(Q.a.f ≫ d) w}))
    (hv : ∀ C : Curve X, Meets C (Q.a.f w) → C.Vertical d → Contracted Q C) :
    (Q.a.f ≫ d) ⁻¹' {(Q.a.f ≫ d) w} ⊆ Q.b ⁻¹' {Q.b w} := by
  let f := Q.a.f ≫ d
  have hp := (contractionComp (contractionOfModification Q.a hx) hd).1
  have h₁ := NR.closedImage f hp.2 w hcl
  have h₂ := NR.closedImage Q.b hc.1.2 w hcl
  have := NR.varietyFiniteType Q.W
  have := LocallyOfFiniteType.jacobsonSpace Q.W.toSpec
  by_contra hs
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hs
  obtain ⟨u,⟨hu,hu'⟩,hc'⟩ := nonempty_inter_closedPoints
    (Z := (f ⁻¹' {f w}) ∩ Q.b ⁻¹' ({Q.b w} : Set Q.Y.S)ᶜ) ⟨y,hy,hy'⟩
    ((h₁.preimage f.continuous).isLocallyClosed.inter
      (h₂.isOpen_compl.preimage Q.b.continuous).isLocallyClosed)
  have hne : w ≠ u := fun h => hu' (congrArg Q.b h.symm)
  obtain ⟨A,⟨v,hv'⟩,⟨t,ht⟩,ha⟩ := verticalPair f hp hcl hc' hne hu hi
  have hn : (A.f ≫ Q.a.f) v ≠ (A.f ≫ Q.a.f) t := by
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hv',ht]
    exact fun e => hne (graphPointUnique Q O hw e.symm).symm
  let C : Curve X := ⟨A.T,A.normal,A.dim,A.proper,A.f ≫ Q.a.f,
    by rw [Category.assoc,Q.a.projective.2,A.overK],⟨v,t,hn⟩⟩
  have hm : C.f v = Q.a.f w := congrArg Q.a.f hv'
  obtain ⟨l,hl,hb⟩ := hv C ⟨v,hm⟩ ha
  have hA : Lifts Q C A.f := ⟨rfl,O,((genericPoint_specializes v).map C.f.continuous).mem_open
    O.isOpen (hm.symm ▸ hw),inferInstance⟩
  rw [hl.unique hA] at hb
  have e := hb t v
  rw [ht,hv'] at e
  exact hu' e

theorem containsOldFibre (P : LimitProblem π ζ) (Q : MapGraph π)
    (hc : Contraction Q.b) (O : X.S.Opens) [IsIso (Q.a.f ∣_ O)] (w : Q.W.S)
    (hw : Q.a.f w ∈ O) (hcl : IsClosed ({w} : Set Q.W.S))
    (hi : IsIrreducible ((Q.a.f ≫ P.f) ⁻¹' {(Q.a.f ≫ P.f) w}))
    (hv : ∀ C : Curve X, Meets C (Q.a.f w) → C.Vertical P.f → Contracted Q C) :
    (Q.a.f ≫ P.f) ⁻¹' {(Q.a.f ≫ P.f) w} ⊆ Q.b ⁻¹' {Q.b w} :=
  containsFibre P.f P.contraction P.normal Q hc O w hw hcl hi hv

theorem oldFibreStrict (P : LimitProblem π ζ) (Q : MapGraph π)
    (hc : Contraction Q.b) (O : X.S.Opens) [IsIso (Q.a.f ∣_ O)] (w : Q.W.S)
    (hw : Q.a.f w ∈ O) (hcl : IsClosed ({w} : Set Q.W.S))
    (hi : IsIrreducible ((Q.a.f ≫ P.f) ⁻¹' {(Q.a.f ≫ P.f) w}))
    (hv : ∀ C : Curve X, Meets C (Q.a.f w) → C.Vertical P.f → Contracted Q C)
    (hh : ∃ C : Curve X, Meets C (Q.a.f w) ∧ ¬ C.Vertical P.f ∧ Contracted Q C) :
    (Q.a.f ≫ P.f) ⁻¹' {(Q.a.f ≫ P.f) w} ⊂ Q.b ⁻¹' {Q.b w} := by
  refine ⟨containsOldFibre P Q hc O w hw hcl hi hv,?_⟩
  intro he
  obtain ⟨C,⟨v,hv⟩,hn,l,hl,hb⟩ := hh
  have hl' : l v = w := graphPointUnique Q O hw
    ((congrArg (fun g : C.T.S ⟶ X.S => g v) hl.1).trans hv)
  have ht (t : C.T.S) : P.f (C.f t) = P.f (Q.a.f w) := by
    rw [← hl.1]
    exact he (show l t ∈ Q.b ⁻¹' {Q.b w} from (hb t v).trans (congrArg Q.b hl'))
  exact hn (fun x y => (ht x).trans (ht y).symm)

theorem quotientSmaller [Uncountable k] (P : LimitProblem π ζ) (Q : MapGraph π)
    (hc : Contraction Q.b)
    (hv : VeryGeneral X fun x => ∀ C : Curve X, Meets C x → C.Vertical P.f → Contracted Q C)
    (hh : VeryGeneral X fun x => ∃ C : Curve X, Meets C x ∧ ¬ C.Vertical P.f ∧ Contracted Q C) :
    topologicalKrullDim Q.Y.S < topologicalKrullDim Z.S := by
  let f := Q.a.f ≫ P.f
  have hf := contractionComp (contractionOfModification Q.a P.normal) P.contraction
  have := isProper_of_isProjectiveMorphism Q.a.f Q.a.projective.1
  obtain ⟨O,ho,hi⟩ := isoOpenOfBirational Q.a.f Q.a.birational
  have h₁ := genericFibreDimension f hf Q.normal
  have h₂ := genericFibreDimension Q.b hc Q.normal
  have h₃ := (hv.inter hh).pull Q.a.f Q.a.projective.2 (Resolution.surjective Q.a).denseRange
  obtain ⟨D,hD,hu⟩ := (h₁.inter h₂).inter h₃
  have hne : ((Q.a.f ⁻¹ᵁ O) : Set Q.W.S).Nonempty := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,rfl⟩ := Resolution.surjective Q.a x
    exact ⟨y,hx⟩
  obtain ⟨w,hw,hcl,h⟩ := NR.avoidClosed D hD _ hne
  obtain ⟨⟨⟨hir,hdf⟩,⟨hib,hdb⟩⟩,hv',hh'⟩ := hu w hcl h
  have hsub := oldFibreStrict P Q hc O w hw hcl hir hv' hh'
  have ht := strictFibreDimension Q.W hir
    ((NR.closedImage f hf.1.2 w hcl).preimage f.continuous) hib
    ((NR.closedImage Q.b hc.1.2 w hcl).preimage Q.b.continuous) hsub
  rw [hdf,hdb] at ht
  rw [dimensionNat Q.Y,dimensionNat Z]
  have hlt := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp ht)
  exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega))

end BCHM.NV
end
