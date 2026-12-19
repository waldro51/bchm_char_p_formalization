module

public import BCHM.Session1.Ordinary
public import BCHM.Session1.KleimanNormalization
public import BCHM.Session1.IntegralChange
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-! Normalization and dimension of the geometric fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1

variable {k Ω : Type u} [Field k] [Field Ω] {X U : Variety k} {π : X.S ⟶ U.S}

private theorem image_dimension (hs : Function.Surjective π) :
    topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range (fun x : X.S => π x)))).subscheme =
      topologicalKrullDim U.S := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range π))
  let j := I.subschemeι
  have he : Set.range j = Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_closure,hs.range_eq,closure_univ]
  exact (j.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr he).trans (Homeomorph.Set.univ _))).isHomeomorph.topologicalKrullDim_eq

theorem ordinary_dimension (hc : Contraction π) :
    topologicalKrullDim X.S =
    topologicalKrullDim (pullback π (U.S.fromSpecStalk (genericPoint U.S)) : Scheme.{u}) +
      topologicalKrullDim U.S := by
  have := local_finite_type_base X
  have := local_finite_type_base U
  have := isProper_of_isProjectiveMorphism π hc.1.1
  have : Surjective π := ⟨hc.2.2.1⟩
  let u := U.S.fromSpecStalk (genericPoint U.S)
  let p := pullback.fst π u
  have he : Set.range p = π ⁻¹' {genericPoint U.S} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      change π (p z) = genericPoint U.S
      rw [← Scheme.Hom.comp_apply, show p ≫ π = _ from pullback.condition,
        Scheme.Hom.comp_apply]
      exact (congrArg u (Subsingleton.elim (α := PrimeSpectrum U.S.functionField)
        _ (IsLocalRing.closedPoint U.S.functionField))).trans Scheme.fromSpecStalk_closedPoint
    · intro hx
      obtain ⟨w,hw,_⟩ := exists_point_pullback_fromSpecStalk_isIso_stalkMap π
        (genericPoint U.S) x hx
      exact ⟨w,hw⟩
  have hf := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k
    X.toSpec U.toSpec π hc.1.2 _ (genericPoint_spec X.S)
  rw [show π (genericPoint X.S) = genericPoint U.S from map_genericPoint_of_isDominant π, image_dimension hc.2.2.1,
    (π.fiberHomeo (genericPoint U.S)).isHomeomorph.topologicalKrullDim_eq,
    ← (p.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq]
    at hf
  have hle : topologicalKrullDim U.S ≤ topologicalKrullDim X.S :=
    Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      π π.continuous hc.2.2.1 (Or.inl π.isClosedMap.specializingMap)
  rw [hf]
  generalize hx : ((topologicalKrullDim X.S).unbotD 0).toNat = n
  generalize hu : ((topologicalKrullDim U.S).unbotD 0).toNat = m
  have dx := dimension_nat X
  have du := dimension_nat U
  rw [hx] at dx
  rw [hu] at du
  rw [dx,du] at hle ⊢
  have : m ≤ n := by exact_mod_cast hle
  rw [← Nat.cast_add,Nat.sub_add_cancel this]

theorem normalization_of_geometric (hx : IsNormal X.S) (hc : Contraction π)
    (hgeo : GeometricallyIrreducible (pullback.snd π (U.S.fromSpecStalk (genericPoint U.S))))
    (i : U.F →+* Ω) (hi : letI := i.toAlgebra; Algebra.IsAlgebraic U.F Ω) :
    ∃ (T : Variety Ω) (F : Generic.Normalized π T), F.i = i ∧
      topologicalKrullDim X.S = topologicalKrullDim T.S + topologicalKrullDim U.S := by
  let g := Generic.point U i
  let u := U.S.fromSpecStalk (genericPoint U.S)
  let e := Spec.map (CommRingCat.ofHom i)
  let a := pullback.fst π g
  let q := pullback.snd π g
  have hsq : IsPullback a q π (e ≫ u) := IsPullback.of_hasPullback _ _
  have hh := hsq.of_right' (IsPullback.of_hasPullback π u)
  have : IrreducibleSpace (pullback π g : Scheme.{u}) := hgeo.geometrically_irreducibleSpace e _ _ hh
  have hq : IsProjectiveMorphism q := IsProjectiveMorphism.baseChange hc.1.1 g
  obtain ⟨T,j,hn,hp,hf,hj,hbir,ho⟩ := normalize_projective q hq
  obtain ⟨V,p,_,_,hs,_,hgen⟩ := ordinary_fibre hx hc
  obtain ⟨b,hsb,hbp⟩ := geometric_square hs i
  have : Surjective b := MorphismProperty.of_isPullback hsb.flip (inferInstance : Surjective e)
  have : Surjective j := ⟨hj⟩
  have ht : (j ≫ a) (genericPoint T.S) = genericPoint X.S := by
    rw [show a = b ≫ p from hbp.symm,← Category.assoc,Scheme.Hom.comp_apply,
      show (j ≫ b) (genericPoint T.S) = genericPoint V.S from
        map_genericPoint_of_isDominant (j ≫ b),hgen]
  obtain ⟨r,hr⟩ := field_map_of_generic (j ≫ a) ht
  refine ⟨T,⟨i,hi,hn,hp,j,hf,hj,hbir,ho,r,hr⟩,rfl,?_⟩
  have : IsIntegralHom (j ≫ b) := integral_constant_change b q j i hi hsb hf
  rw [topologicalKrullDim_eq_of_isIntegralHom_of_surjective (j ≫ b),
    hs.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  exact ordinary_dimension hc

end BCHM.Session1
end

