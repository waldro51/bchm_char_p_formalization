module
import Mathlib.FieldTheory.PurelyInseparable.Exponent

public import BCHM.Session1.Normalize
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.GenericFibrePoint
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.ReducedReduction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import BCHM.Session2.ResolutionGraph
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Normalization after an intermediate extension of constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1
variable {k L Ω : Type u} [Field k] [Field L] [Field Ω]
  {X : Variety k} {R Y : Variety L} {T : Variety Ω} {P W Z : Scheme.{u}}

private theorem generic_dominates (q : W ⟶ Y.S) [Flat q] :
    IsSchemeTheoreticallyDominant
      (pullback.fst q (Y.S.fromSpecStalk (genericPoint Y.S))) := by
  let u := Y.S.fromSpecStalk (genericPoint Y.S)
  have : IsDominant u := by
    refine ⟨fun y => ?_⟩
    refine (genericPoint_specializes y).mem_closed isClosed_closure (subset_closure ?_)
    exact ⟨IsLocalRing.closedPoint Y.S.functionField,Scheme.fromSpecStalk_closedPoint⟩
  have : IsSchemeTheoreticallyDominant u := IsSchemeTheoreticallyDominant.of_isDominant u
  have : QuasiCompact u := quasiCompact_of_compactSpace _
  infer_instance

/-- The upper map is surjective if its composite with a base-changed
finite normalization is. Over the generic point of Y the comparison to
Z is a preimmersion, and this part is dense by flatness. -/
theorem onto_after_normalization (m : Modification Y R) [AlgebraicGeometry.IsFinite m.f]
    (i : R.S ⟶ P) [IsClosedImmersion i] (q : W ⟶ Y.S) (d : W ⟶ Z) (r : Z ⟶ P)
    (h : IsPullback q d (m.f ≫ i) r) [Flat q] (j : T.S ⟶ W)
    [AlgebraicGeometry.IsFinite j] (hs : Function.Surjective (j ≫ d)) :
    Function.Surjective j := by
  let u := Y.S.fromSpecStalk (genericPoint Y.S)
  let a := pullback.fst q u
  have hdom : IsSchemeTheoreticallyDominant a := generic_dominates q
  have hu : QuasiCompact u := quasiCompact_of_compactSpace _
  have : QuasiCompact a := MorphismProperty.of_isPullback (IsPullback.of_hasPullback q u).flip hu
  have ha : IsDominant a := inferInstance
  have hp : IsPreimmersion (u ≫ m.f ≫ i) := by
    rw [← Category.assoc,show u ≫ m.f = _ from m.generic]
    have : IsIso (CommRingCat.ofHom m.pull.toRingHom) := m.pull.toCommRingCatIso.isIso_hom
    infer_instance
  have hv : IsPreimmersion (a ≫ d) :=
    MorphismProperty.of_isPullback ((IsPullback.of_hasPullback q u).flip.paste_vert h) hp
  have hη (z : (pullback q u : Scheme.{u})) : q (a z) = genericPoint Y.S := by
    rw [← Scheme.Hom.comp_apply, show a ≫ q = _ from pullback.condition,
      Scheme.Hom.comp_apply]
    exact (congrArg u (Subsingleton.elim (α := PrimeSpectrum Y.S.functionField)
      _ (IsLocalRing.closedPoint Y.S.functionField))).trans Scheme.fromSpecStalk_closedPoint
  have hr : Set.range a ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨t,ht⟩ := hs (d (a z))
    have he : (m.f ≫ i) (q (j t)) = (m.f ≫ i) (q (a z)) := by
      change (q ≫ m.f ≫ i) (j t) = (q ≫ m.f ≫ i) (a z)
      rw [h.w]
      exact congrArg r ht
    have he' : q (j t) = genericPoint Y.S := by
      rw [hη] at he
      exact (eq_of_specializes_of_base_eq_of_isIntegralHom (m.f ≫ i)
        (genericPoint_specializes _) he.symm).symm
    obtain ⟨v,hv',_⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := u)
      (j t) (IsLocalRing.closedPoint Y.S.functionField)
      (he'.trans Scheme.fromSpecStalk_closedPoint.symm)
    have hv'' : a v = j t := hv'
    have hz : v = z := (a ≫ d).isEmbedding.injective (by
      rw [Scheme.Hom.comp_apply,hv'']; exact ht)
    exact ⟨t,hv''.symm.trans (congrArg a hz)⟩
  exact fun w => closure_minimal hr j.isClosedMap.isClosed_range (a.denseRange w)

/-- Geometric reducedness passes from the reduced intermediate fibre to
its normalization. Only the generic point and flat descent of schematic
density are used. -/
theorem reduced_after_normalization (m : Modification Y R)
    (hr : GeometricallyReduced R.toSpec) (q : W ⟶ Y.S) (d : W ⟶ Spec (.of Ω))
    (e : Spec (.of Ω) ⟶ Spec (.of L)) (h : IsPullback q d Y.toSpec e) :
    IsReduced W := by
  let u := Y.S.fromSpecStalk (genericPoint Y.S)
  let a := pullback.fst q u
  have : Flat q := MorphismProperty.of_isPullback h.flip (inferInstance : Flat e)
  have : IsSchemeTheoreticallyDominant a := generic_dominates q
  have : QuasiCompact u := quasiCompact_of_compactSpace _
  have : QuasiCompact a := MorphismProperty.of_isPullback (IsPullback.of_hasPullback q u).flip (inferInstance : QuasiCompact u)
  have hs : IsPullback (pullback.snd q u) (a ≫ d) ((u ≫ m.f) ≫ R.toSpec) e := by
    rw [Category.assoc,m.projective.2]
    exact (IsPullback.of_hasPullback q u).flip.paste_vert h
  have hp : IsPreimmersion (u ≫ m.f) ∧ Flat (u ≫ m.f) := by
    rw [show u ≫ m.f = _ from m.generic]
    have : IsIso (CommRingCat.ofHom m.pull.toRingHom) := m.pull.toCommRingCatIso.isIso_hom
    have := flat_fromSpecStalk R.S (genericPoint R.S)
    exact ⟨inferInstance,inferInstance⟩
  have hb := hs.of_bot' (IsPullback.of_hasPullback R.toSpec e)
  have hred : IsReduced (pullback R.toSpec e) := hr.geometrically_isReduced e _ _ (.of_hasPullback _ _)
  suffices IsReduced (pullback q u) from IsSchemeTheoreticallyDominant.isReduced a
  have aux {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C} {p : B ⟶ D} {v : C ⟶ D}
      (hh : IsPullback f g p v) (hp : IsPreimmersion p ∧ Flat p) [IsReduced C] :
      IsReduced A := by
    have : Flat g := MorphismProperty.of_isPullback hh hp.2
    have : IsPreimmersion g := MorphismProperty.of_isPullback hh hp.1
    have (x : A) : _root_.IsReduced (A.presheaf.stalk x) := by
      have := isReduced_stalk_of_isReduced C (g x)
      have := isIso_stalkMap_of_flat_isPreimmersion g x
      let e := (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv
      exact isReduced_of_injective e.symm.toRingHom e.symm.injective
    exact isReduced_of_isReduced_stalk A
  exact @aux _ _ _ _ _ _ _ _ hb hp hred

private theorem lifted_modification (hR : IsHProjective R.toSpec) (t : T.S ⟶ R.S)
    [IsNormal T.S] [Surjective t] :
    ∃ (Y : Variety L) (m : Modification Y R) (g : T.S ⟶ Y.S),
      IsNormal Y.S ∧ IsHProjective Y.toSpec ∧ AlgebraicGeometry.IsFinite m.f ∧
      g ≫ m.f = t := by
  have := isProper_of_isProjectiveMorphism _ hR
  let h := finite_irreducibleComponents_of_locallyOfFiniteType L R.toSpec
  let ν := R.S.normalization h
  have hf : AlgebraicGeometry.IsFinite ν := isFinite_normalizationOverField L R.toSpec
  have hp := Resolution.finiteProjective (X := R) ν
  have : IsLocallyNoetherian (R.S.normalizationScheme h) := LocallyOfFiniteType.isLocallyNoetherian ν
  let Y : Variety L := ⟨R.S.normalizationScheme h, ν ≫ R.toSpec,
    Resolution.quasiProjective_comp (X := R) ν hp⟩
  obtain ⟨m,hm⟩ := Resolution.modification_of_birational (T := Y) (X := R) ν ⟨hp,rfl⟩
    (R.S.isBirational_normalization h)
  have hg (η : genericPoints T.S) : t η.val ∈ genericPoints R.S := by
    have hη : η.val = genericPoint T.S := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using η.property
    rw [genericPoints_eq_singleton,hη,map_genericPoint_of_isDominant t]
    exact Set.mem_singleton _
  obtain ⟨g,he,_⟩ := Scheme.existsUnique_lift_normalization h t hg
  exact ⟨Y,m,g,R.S.isNormal_normalizationScheme h,IsProjectiveMorphism.comp hp hR,
    hm.symm ▸ hf,by rw [hm]; exact he⟩

open Scheme.IdealSheafData in
theorem normalize_with_lift (f : P ⟶ Spec (.of L)) (hf : IsHProjective f)
    (t : T.S ⟶ P) [IsNormal T.S] [Surjective t] :
    ∃ (R Y : Variety L) (i : R.S ⟶ P) (m : Modification Y R) (g : T.S ⟶ Y.S),
      IsClosedImmersion i ∧ Function.Surjective i ∧ i ≫ f = R.toSpec ∧
      IsNormal Y.S ∧ IsHProjective Y.toSpec ∧ AlgebraicGeometry.IsFinite m.f ∧
      g ≫ m.f ≫ i = t ∧
      (GeometricallyReduced ((vanishingIdeal (⊤ : Closeds P)).subschemeι ≫ f) →
        GeometricallyReduced R.toSpec) := by
  let I := vanishingIdeal (⊤ : Closeds P)
  let i := I.subschemeι
  have he : Set.range i = Set.univ := range_subschemeι_vanishingIdeal _
  have hir := (IrreducibleSpace.isIrreducible_univ T.S).image t t.continuous.continuousOn
  rw [Set.image_univ,t.surjective.range_eq] at hir
  have : IrreducibleSpace I.subscheme := irreducibleSpace_subscheme _ _ (he.symm ▸ hir)
  have : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hp : IsProjectiveMorphism (i ≫ f) := IsHProjective.comp_isClosedImmersion i hf
  have : IsProper (i ≫ f) := isProper_of_isProjectiveMorphism _ hp
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f)
  let R : Variety L := ⟨I.subscheme,i ≫ f,hp.isHQuasiProjective⟩
  have hk : i.ker ≤ t.ker := by
    rw [← map_bot t,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    exact (show Set.range t ⊆ Set.range i from he.symm ▸ Set.subset_univ _).trans
      i.range_subset_ker_support
  let g : T.S ⟶ R.S := IsClosedImmersion.lift i t hk
  have hg : g ≫ i = t := IsClosedImmersion.lift_fac i t hk
  have : Surjective g := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y,hy⟩ := t.surjective (i x)
    exact ⟨y,i.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply,hg,hy])⟩
  obtain ⟨Y,m,a,hn,hp',hm,hg'⟩ := lifted_modification (R := R) hp g
  exact ⟨R,Y,i,m,a,inferInstance,Set.range_eq_univ.mp he,rfl,hn,hp',hm,
    by rw [← Category.assoc,hg',hg],fun h => h⟩

theorem iso_after_factor (j : T.S ⟶ W) (d : W ⟶ Z) (a : T.S ⟶ Z)
    (h : j ≫ d = a) (ha : IsIso (a.residueFieldMap (genericPoint T.S))) :
    IsIso (j.residueFieldMap (genericPoint T.S)) := by
  subst a
  rw [Scheme.residueFieldMap_comp] at ha
  refine (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(j.residueFieldMap (genericPoint T.S)).hom.injective,?_⟩
  obtain ⟨_,h⟩ := (ConcreteCategory.isIso_iff_bijective _).mp ha
  intro x
  obtain ⟨z,hz⟩ := h x
  exact ⟨_,hz⟩

open IntermediateField IsPurelyInseparable in
theorem first_step {p : ℕ} [CharP k p] (hp : p.Prime) [Algebra k L]
    [Module.Finite k L] [IsPurelyInseparable k L]
    (hn : ¬ Function.Surjective (algebraMap k L)) :
    ∃ M : IntermediateField k L, Module.finrank k M = p ∧
      (∀ z : M, z ^ p ∈ Set.range (algebraMap k M)) ∧
      Module.finrank M L < Module.finrank k L := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := not_forall.mp hn
  have h (a : L) (ha : a ∉ (algebraMap k L).range) (n : ℕ)
      (hpow : a^(p^n) ∈ (algebraMap k L).range) :
      ∃ y : L, y ∉ (algebraMap k L).range ∧ y^p ∈ (algebraMap k L).range := by
    induction n with
    | zero => simp [ha] at hpow
    | succ n ih =>
      rw [pow_succ,pow_mul] at hpow
      by_cases hh : a^(p^n) ∈ (algebraMap k L).range
      · exact ih hh
      exact ⟨_,hh,hpow⟩
  obtain ⟨n,hn⟩ := IsPurelyInseparable.pow_mem k p x
  obtain ⟨y,hy,hyp⟩ := h x hx n hn
  have he : elemExponent k y = 1 := by
    have hle := elemExponent_le_of_pow_mem' (a := y) (K := k) (n := 1) p (by simpa using hyp)
    have hn : elemExponent k y ≠ 0 := by
      intro he
      have h0 := elemExponent_def' k p y
      rw [he,pow_zero,pow_one] at h0
      exact hy h0
    omega
  let M := IntermediateField.adjoin k ({y} : Set L)
  have hm : Module.finrank k M = p := by
    unfold M
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral y),
      minpoly_natDegree_eq' k p y,he,pow_one]
  refine ⟨M,hm,fun z => ?_,?_⟩
  · have hz : (minpoly k z).natDegree ≤ Module.finrank k M := minpoly.natDegree_le z
    rw [minpoly_natDegree_eq' k p z,hm] at hz
    have hle := (Nat.pow_le_pow_iff_right hp.one_lt).mp
      (show p ^ elemExponent k z ≤ p ^ 1 by simpa using hz)
    have hc := elemExponent_def' k p z
    rcases Nat.eq_zero_or_pos (elemExponent k z) with h0|h0
    · rw [h0,pow_zero,pow_one] at hc
      exact (algebraMap k M).range.pow_mem hc p
    rw [show elemExponent k z = 1 by omega,pow_one] at hc
    exact hc
  · rw [← Module.finrank_mul_finrank k M L,hm,Nat.lt_mul_iff_one_lt_left Module.finrank_pos]
    exact hp.one_lt

end BCHM.Session1
end
