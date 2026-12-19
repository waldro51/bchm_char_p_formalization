module

public import BCHM.Divisors
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.AlgebraicGeometry.Stalk
public import BCHM.Basic
import BCHM.Session2.ResolutionGraph
import StacksFrontier.AlgebraicGeometry.HProjective.QuasiProjective
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import BCHM.Session1.BBHeight
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints

universe u

/-! Coordinates of a curve through a specified point of an affine open,
as rational functions on its normal parameter curve. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
namespace BCHM.BB
open MvPolynomial
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {ι : Type} {X : Variety k}

private theorem primeOver (C : Curve X) {x : X.S} (hx : IsClosed ({x} : Set X.S))
    (hp : x ∈ Set.range C.f) : ∃ P : Prime C.T, C.f P.val = x ∧ C.f (genericPoint C.T.S) ≠ x := by
  have hne : C.f (genericPoint C.T.S) ≠ x := by
    intro he
    have h (y : C.T.S) : C.f y = x :=
      ((genericPoint_specializes y).map C.f.continuous).mem_closed hx he
    obtain ⟨a,b,hab⟩ := C.nonconstant
    exact hab ((h a).trans (h b).symm)
  obtain ⟨p, rfl⟩ := hp
  have hlt : p < genericPoint C.T.S := by
    have h := genericPoint_specializes p
    exact ⟨Scheme.le_iff_specializes.mpr h, fun g =>
      hne (congrArg C.f (h.antisymm (Scheme.le_iff_specializes.mp g)).eq)⟩
  have hle : (Order.coheight p : WithBot ℕ∞) ≤ 1 := by
    rw [← C.dim, topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
    exact Order.coheight_le_krullDim _
  exact ⟨⟨p, le_antisymm (by exact_mod_cast hle)
    (le_trans le_add_self (Order.coheight_add_one_le hlt))⟩, rfl, hne⟩

private def stalkScalar (Y : Variety k) (x : Y.S) : k →+* Y.S.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.toSpec.appTop ≫ Y.S.presheaf.germ ⊤ x trivial).hom

private theorem fromStalk (Y : Variety k) (x : Y.S) :
    Y.S.fromSpecStalk x ≫ Y.toSpec = Spec.map (CommRingCat.ofHom (stalkScalar Y x)) := by
  conv_lhs =>
    rw [show Y.toSpec = Y.S.toSpecΓ ≫ Spec.map Y.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem coordinatesAt (z : ι → k) (I : Ideal (MvPolynomial ι k))
    (C : Curve X) (P : Prime C.T) (φ : MvPolynomial ι k →+* C.T.S.presheaf.stalk P.val)
    (hφ : φ.comp MvPolynomial.C = stalkScalar C.T P.val) (hi : I ≤ RingHom.ker φ)
    (hz : ∀ i, φ (MvPolynomial.X i - MvPolynomial.C (z i)) ∈ IsLocalRing.maximalIdeal _)
    (hv : ∃ i, φ (MvPolynomial.X i - MvPolynomial.C (z i)) ≠ 0) :
    ∃ t : ι → C.T.F, (∀ i, t i = algebraMap k C.T.F (z i) ∨
      0 < ord P (t i - algebraMap k C.T.F (z i))) ∧
      (∀ F ∈ I, aeval t F = 0) ∧ ∃ i, t i ∉ Set.range (algebraMap k C.T.F) := by
  let α := algebraMap (C.T.S.presheaf.stalk P.val) C.T.S.functionField
  let t := fun i => α (φ (MvPolynomial.X i))
  have hc (c : k) : α (φ (MvPolynomial.C c)) = algebraMap k C.T.F c := by
    change α ((φ.comp MvPolynomial.C) c) = _
    rw [hφ]
    exact C.T.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top _) _
  have hd (i) : α (φ (MvPolynomial.X i - MvPolynomial.C (z i))) =
      t i - algebraMap k C.T.F (z i) := by
    rw [map_sub, map_sub, hc]
  have h (i) (hn : φ (MvPolynomial.X i - MvPolynomial.C (z i)) ≠ 0) :
      0 < ord P (t i - algebraMap k C.T.F (z i)) := by
    have := primeStalkDVR C.normal P
    rw [← hd]
    exact zero_lt_one.trans_le ((Scheme.mem_maximalIdeal_iff_one_le_ord hn).mp (hz i))
  refine ⟨t, fun i => ?_, fun F hF => ?_, ?_⟩
  · by_cases hn : φ (MvPolynomial.X i - MvPolynomial.C (z i)) = 0
    · exact Or.inl (sub_eq_zero.mp (by rw [← hd, hn, map_zero]))
    exact Or.inr (h i hn)
  · have he : (aeval t).toRingHom = α.comp φ := by
      ext a
      · exact (aeval_C t a).trans (hc a).symm
      exact aeval_X t a
    change (aeval t).toRingHom F = _
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp (hi hF), map_zero]
  · obtain ⟨i, hi⟩ := hv
    refine ⟨i, ?_⟩
    rintro ⟨c,hc'⟩
    have hm := h i hi
    rw [← hc', ← map_sub] at hm
    by_cases he : c - z i = 0
    · simp [he,ord] at hm
    let f := (Scheme.ΓSpecIso (.of k)).inv ≫ C.T.toSpec.appTop
    have ho : ord P (algebraMap k C.T.F (c-z i)) = 0 :=
      Scheme.ord_of_isUnit ((isUnit_iff_ne_zero.mpr he).map f.hom) (Opens.mem_top _)
    exact hm.ne ho.symm

theorem curveCoordinates (z : ι → k) (I : Ideal (MvPolynomial ι k))
    {B : Type u} [CommRing B] (q : MvPolynomial ι k →+* B) (hq : Function.Surjective q)
    (hI : I ≤ RingHom.ker q) (x : PrimeSpectrum B)
    (hz : ∀ i, q (MvPolynomial.X i - MvPolynomial.C (z i)) ∈ x.asIdeal)
    (j : Spec (.of B) ⟶ X.S) [IsOpenImmersion j]
    (hj : j ≫ X.toSpec = Spec.map (CommRingCat.ofHom (q.comp MvPolynomial.C)))
    (hx : IsClosed ({j x} : Set X.S)) (C : Curve X) (hc : j x ∈ Set.range C.f) :
    ∃ (P : Prime C.T) (t : ι → C.T.F), (∀ i, t i = algebraMap k C.T.F (z i) ∨
      0 < ord P (t i - algebraMap k C.T.F (z i))) ∧
      (∀ F ∈ I, aeval t F = 0) ∧ ∃ i, t i ∉ Set.range (algebraMap k C.T.F) := by
  obtain ⟨P, hP, hη⟩ := primeOver C hx hc
  let A := C.T.S.presheaf.stalk P.val
  let g := C.T.S.fromSpecStalk P.val
  have hsub : Set.range (g ≫ C.f) ⊆ Set.range j := by
    rintro _ ⟨y,rfl⟩
    have hs : g y ⤳ P.val := by
      have h : g y ∈ Set.range (C.T.S.fromSpecStalk P.val) := Set.mem_range_self y
      rwa [Scheme.range_fromSpecStalk] at h
    exact (hs.map C.f.continuous).mem_open j.isOpenEmbedding.isOpen_range ⟨x,hP.symm⟩
  let e := IsOpenImmersion.lift j (g ≫ C.f) hsub
  have he : e ≫ j = g ≫ C.f := IsOpenImmersion.lift_fac _ _ _
  let a : Spec A := IsLocalRing.closedPoint A
  have ha : e a = x := by
    apply j.isOpenEmbedding.injective
    change (e ≫ j) a = j x
    rw [he]
    change C.f (g a) = j x
    have hga : g a = P.val := Scheme.fromSpecStalk_closedPoint
    rw [hga,hP]
  let ψ := (Spec.preimage e).hom
  have hψ : Spec.map (CommRingCat.ofHom ψ) = e := Spec.map_preimage _
  let φ := ψ.comp q
  have hφ : φ.comp MvPolynomial.C = stalkScalar C.T P.val := by
    have h : CommRingCat.ofHom (φ.comp MvPolynomial.C) = CommRingCat.ofHom (stalkScalar C.T P.val) := by
      apply Spec.map_injective
      change Spec.map (CommRingCat.ofHom (q.comp MvPolynomial.C) ≫ CommRingCat.ofHom ψ) = _
      rw [Spec.map_comp, hψ, ← hj, ← Category.assoc, he, Category.assoc, C.overK, ← fromStalk]
    exact CommRingCat.hom_ext_iff.mp h
  refine ⟨P, ?_⟩
  apply coordinatesAt z I C P φ hφ
  · intro F hF
    rw [RingHom.mem_ker, show φ = ψ.comp q from rfl, RingHom.comp_apply,
      RingHom.mem_ker.mp (hI hF), map_zero]
  · intro i
    have h := hz i
    rw [← ha, ← hψ] at h
    exact h
  · by_contra! h
    have hfactor : φ = (φ.comp MvPolynomial.C).comp (eval z) := by
      ext i
      · simp
      · simpa using sub_eq_zero.mp (by simpa using h i :
          φ (MvPolynomial.X i) - φ (MvPolynomial.C (z i)) = 0)
    have heq (y : Spec A) : e y = e a := by
      apply PrimeSpectrum.comap_injective_of_surjective q hq
      rw [← hψ]
      change Spec.map (CommRingCat.ofHom φ) y = Spec.map (CommRingCat.ofHom φ) a
      rw [hfactor]
      change Spec.map (CommRingCat.ofHom (eval z) ≫ CommRingCat.ofHom (φ.comp MvPolynomial.C)) y =
        Spec.map (CommRingCat.ofHom (eval z) ≫ CommRingCat.ofHom (φ.comp MvPolynomial.C)) a
      rw [Spec.map_comp]
      apply congrArg (Spec.map (CommRingCat.ofHom (eval z)))
      exact Subsingleton.elim _ _
    obtain ⟨y, hy⟩ : genericPoint C.T.S ∈ Set.range g := by
      rw [show g = C.T.S.fromSpecStalk P.val from rfl, Scheme.range_fromSpecStalk]
      exact genericPoint_specializes _
    apply hη
    rw [← hy, ← Scheme.Hom.comp_apply, ← he, Scheme.Hom.comp_apply, heq, ha]

end BCHM.BB
end

/-! Compactifying an affine component of the parameter scheme. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.BB
variable {k : Type u} [Field k]

private theorem compact (Y : Scheme.{u}) [AlgebraicGeometry.IsIntegral Y] [IsAffine Y]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (X : Variety k) (i : Y ⟶ X.S), IsHProjective X.toSpec ∧ IsOpenImmersion i ∧
      i ≫ X.toSpec = f := by
  have h := isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform f
      (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom f inferInstance)
  obtain ⟨n, j, hj, hq, he⟩ := h
  let g := j.imageι ≫ (projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k))
  have hp : IsProjectiveMorphism g := ⟨n, j.imageι, inferInstance, rfl⟩
  have := isProper_of_isProjectiveMorphism g hp
  have : IsLocallyNoetherian j.image := LocallyOfFiniteType.isLocallyNoetherian g
  have : IrreducibleSpace j.image := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set j.image)
    rw [← j.toImage.denseRange.closure_range]
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ Y).image j.toImage j.toImage.continuous.continuousOn).closure
  have : AlgebraicGeometry.IsIntegral j.image := isIntegral_of_irreducibleSpace_of_isReduced _
  let X : Variety k := ⟨j.image, g, hp.isHQuasiProjective⟩
  refine ⟨X, j.toImage, hp, isOpenImmersion_toImage j (Or.inl hq), ?_⟩
  change j.toImage ≫ j.imageι ≫ _ = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι]
  exact he

/-- The distinguished point of a positive-dimensional affine component,
and a second closed point, in a projective compactification. -/
theorem twoPoints {B : Type u} [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] (x : PrimeSpectrum B) (hx : x.asIdeal.IsMaximal)
    (hne : x.asIdeal ≠ ⊥) :
    ∃ (X : Variety k) (j : Spec (.of B) ⟶ X.S) (y : X.S),
      IsHProjective X.toSpec ∧ IsOpenImmersion j ∧
      j ≫ X.toSpec = Spec.map (CommRingCat.ofHom (algebraMap k B)) ∧
      IsClosed ({j x} : Set X.S) ∧ IsClosed ({y} : Set X.S) ∧ j x ≠ y := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k B))
  have : LocallyOfFiniteType f := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k B)
  obtain ⟨X, j, hp, hj, he⟩ := compact _ f
  have := isProper_of_isProjectiveMorphism X.toSpec hp
  have := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have : LocallyOfFiniteType (j ≫ X.toSpec) := he.symm ▸ (inferInstance : LocallyOfFiniteType f)
  have := locallyOfFiniteType_of_comp j X.toSpec
  have hcx : IsClosed ({j x} : Set X.S) :=
    j.closedPoints_subset_preimage_closedPoints ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr hx)
  have hne' : ({j x} : Set X.S)ᶜ.Nonempty := by
    let z : PrimeSpectrum B := ⟨⊥,inferInstance⟩
    exact ⟨j z, fun h => hne (congrArg PrimeSpectrum.asIdeal
      (j.isOpenEmbedding.injective (show j z = j x from h)).symm)⟩
  obtain ⟨y,hy,hcl⟩ := nonempty_inter_closedPoints hne' hcx.isOpen_compl.isLocallyClosed
  exact ⟨X,j,y,hp,hj,he,hcx,hcl,Ne.symm hy⟩

end BCHM.BB
end

/-! Cutting a nonconstant parameter curve through a specified closed point. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.BB
open MvPolynomial
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {ι : Type} [Fintype ι]

/-- Normalize a projective closed curve with its reduced structure. -/
private theorem normalizedCurve (X : Variety k) (hp : IsHProjective X.toSpec)
    (V : IrreducibleCloseds X.S) (hd : topologicalKrullDim (V : Set X.S) = 1)
    {p q : X.S} (h₁ : p ∈ (V : Set X.S)) (h₂ : q ∈ (V : Set X.S)) (hne : p ≠ q) :
    ∃ C : Curve X, p ∈ Set.range C.f := by
  let V' : Closeds X.S := ⟨V.carrier,V.isClosed'⟩
  let I := Scheme.IdealSheafData.vanishingIdeal V'
  let i := I.subschemeι
  have he : Set.range i = (V : Set X.S) := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := Scheme.IdealSheafData.irreducibleSpace_subscheme _ _
    (he.symm ▸ V.isIrreducible')
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have hi := Resolution.finiteProjective (X := X) i
  let Y : Variety k := ⟨I.subscheme, i ≫ X.toSpec, Resolution.quasiProjective_comp (X := X) i hi⟩
  obtain ⟨W,a,hw,_⟩ := Resolution.normalization Y
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  have hdim : topologicalKrullDim W.S = 1 := by
    rw [a.birational.topologicalKrullDim_eq_of_isClosedMap a.f.isClosedMap]
    exact (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq.trans hd
  have hproj : IsHProjective W.toSpec := by
    rw [← a.projective.2]
    exact IsProjectiveMorphism.comp a.projective.1 (IsProjectiveMorphism.comp hi hp)
  have h (x) (hx : x ∈ (V : Set X.S)) : x ∈ Set.range (a.f ≫ i) := by
    obtain ⟨y,rfl⟩ := he.ge hx
    obtain ⟨z,rfl⟩ := Resolution.surjective a y
    exact ⟨z,rfl⟩
  refine ⟨⟨W,hw,hdim,hproj,a.f ≫ i,by rw [Category.assoc]; exact a.projective.2,?_⟩,h p h₁⟩
  obtain ⟨x,hx⟩ := h p h₁
  obtain ⟨y,hy⟩ := h q h₂
  exact ⟨x,y,fun e => hne (hx.symm.trans (e.trans hy))⟩

theorem parameterPrime (z : ι → k) (I P : Ideal (MvPolynomial ι k)) (hp : P.IsPrime)
    (hi : I ≤ P) (hlt : P < RingHom.ker (eval z)) :
    ∃ (X : Variety k) (C : Curve X) (Q : Prime C.T) (t : ι → C.T.F),
      (∀ i, t i = algebraMap k C.T.F (z i) ∨ 0 < ord Q (t i - algebraMap k C.T.F (z i))) ∧
      (∀ F ∈ I, aeval t F = 0) ∧ ∃ i, t i ∉ Set.range (algebraMap k C.T.F) := by
  let B := MvPolynomial ι k ⧸ P
  let q := Ideal.Quotient.mk P
  let φ : B →+* k := Ideal.Quotient.lift P (eval z) (fun _ ha => RingHom.mem_ker.mp (hlt.le ha))
  let x : PrimeSpectrum B := ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  have hx : x.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ (fun c => ⟨q (C c),show eval z (C c) = c from eval_C c⟩)
  have hne : x.asIdeal ≠ ⊥ := by
    intro he
    apply hlt.not_ge
    intro a ha
    have h : q a ∈ x.asIdeal := RingHom.mem_ker.mpr (RingHom.mem_ker.mp ha)
    rw [he, Ideal.mem_bot] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨X, j, y, hproj, hj, he, hcl, hy, hxy⟩ := twoPoints (k := k) x hx hne
  have := isProper_of_isProjectiveMorphism X.toSpec hproj
  let V : IrreducibleCloseds X.S := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  obtain ⟨A,hd,h₁,h₂⟩ := Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem
    X.toSpec V (Set.mem_univ (j x)) (Set.mem_univ y) hcl hy hxy
  obtain ⟨C',hC⟩ := normalizedCurve X hproj A hd h₁ h₂ hxy
  refine ⟨X, C', curveCoordinates z I q Ideal.Quotient.mk_surjective ?_ x ?_ j he hcl C' hC⟩
  · intro a ha
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hi ha))
  · intro i
    change q (MvPolynomial.X i - MvPolynomial.C (z i)) ∈ RingHom.ker φ
    rw [RingHom.mem_ker]
    change eval z (MvPolynomial.X i - MvPolynomial.C (z i)) = 0
    simp

end BCHM.BB
end
