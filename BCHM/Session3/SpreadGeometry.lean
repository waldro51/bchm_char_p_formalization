module

public import BCHM.Adjunction
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.FunctionFieldMap
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
public import BCHM.Session3.GStepsSupport
import StacksFrontier.AlgebraicGeometry.Divisors.PuncturedSpectrumAffineCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import BCHM.Divisors
import BCHM.Session4.ExDimension
import BCHM.Session4.FibreDimensions
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Formula
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import BCHM.Session3.ValRegular
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session3.Rational
import BCHM.Session1.Restriction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Extending a rational Cartier divisor across the complement of an open immersion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.Chow
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y : Variety k}

theorem restrictsDominant (i : Y.S ⟶ X.S) [IsDominant i] (t : X.F) :
    RestrictsFunction i t (dominantFunctionFieldMap i t) := by
  have hη : i.base (genericPoint Y.S) = genericPoint X.S :=
    ((tfae_isDominant_of_isIntegral i).out 1 2).mp (inferInstance : IsDominant i)
  refine ⟨(eqToHom (congrArg X.S.presheaf.stalk hη.symm)).hom t, ?_, ?_⟩
  · suffices h : ∀ (x : X.S) (h : x = genericPoint X.S),
        algebraMap (X.S.presheaf.stalk x) X.S.functionField
          ((eqToHom (congrArg X.S.presheaf.stalk h.symm)).hom t) = t from h _ hη
    rintro _ rfl
    change (X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S))).hom t = t
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  · symm
    change (hη ▸ i.stalkMap (genericPoint Y.S)).hom t = _
    rw [Stacks.Chow.stalkMap_cast_target i (genericPoint Y.S) hη, Stacks.Chow.eqToHom_stalkCongr X.S.presheaf hη.symm,
      Stacks.Chow.stalkCongr_inv_hom X.S.presheaf hη]
    rfl

theorem extendOpenDivisor (hf : QFactorial X) (i : Y.S ⟶ X.S) [IsOpenImmersion i]
    (D : Divisor Y) (hd : QCartier D) :
    ∃ G : Divisor X, QCartier G ∧ ProperRestriction i G D := by
  have : IsDominant i := ((tfae_isDominant_of_isIntegral i).out 1 2).mpr
    (genericPoint_eq_of_isOpenImmersion i)
  let j : Prime Y ↪ Prime X :=
    ⟨fun P => ⟨i P.val, (coheight_eq_of_isOpenImmersion i).trans P.property⟩,
      fun P Q h => Subtype.ext (i.isOpenEmbedding.injective (congrArg Subtype.val h))⟩
  let G := D.embDomain j
  have hG (Q : Prime Y) : G (j Q) = D Q := Finsupp.embDomain_apply_self _ _ _
  obtain ⟨m,hm,hc⟩ := hd
  have hi : IntegralDiv (m • G) := by
    intro P
    by_cases hP : P ∈ Set.range j
    · obtain ⟨Q,rfl⟩ := hP
      obtain ⟨V,f,hv,_,he⟩ := hc Q.val
      exact ⟨ord Q f, by simpa only [Finsupp.smul_apply, hG] using he Q hv⟩
    · exact ⟨0, by simp [G, Finsupp.embDomain_of_notMem_range j D P hP]⟩
  obtain ⟨r, hr, hC⟩ := hf _ hi
  rw [← mul_smul] at hC
  let d := r*m
  have hd' : 0 < d := Nat.mul_pos hr hm
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
  refine ⟨G, ⟨d, hd', hC⟩, 1, fun _ => (d : ℝ)⁻¹, fun _ => d • G, fun _ => hC, ?_, ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hd0, one_smul]
  intro Q
  obtain ⟨V,f,hv,hf',he⟩ := hC (i Q.val)
  refine ⟨fun _ => f, fun _ => dominantFunctionFieldMap i f,
    fun _ => ⟨⟨V, hv, hf', he⟩, restrictsDominant i f, (map_ne_zero (dominantFunctionFieldMap i)).mpr hf'⟩, ?_⟩
  have H : (d : ℝ) * D Q = (X.S.ord f (i Q.val) : ℝ) := by
    have heq := he (j Q) hv
    rw [Finsupp.smul_apply, hG, nsmul_eq_mul] at heq
    exact heq
  simp only [Finset.univ_unique, Finset.sum_singleton, ord,
    ord_dominantFunctionFieldMap_of_isOpenImmersion]
  rw [← H, inv_mul_cancel_left₀ hd0]

end BCHM
end

/-! A small projective modification of a normal Q-factorial variety is an
isomorphism. Use the boundary of an affine neighbourhood as in Session 2's
AdjunctionSmall, and pull its image back as a rational Cartier divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k}

private theorem complementPrime (U : W.S.Opens) (hU : IsAffineOpen U)
    (hn : (U : Set W.S).Nonempty) (z : W.S) (hz : z ∉ U) :
    ∃ E : Prime W, E.val ∉ U ∧ E.val ⤳ z := by
  have := W.quasiProjective.isSeparated
  have : IsAffineHom U.ι := by
    refine isAffineHom_of_forall_exists_isAffineOpen U.ι fun x => ?_
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    refine ⟨V, hxV, hV, U.ι.isAffineOpen_iff_of_isOpenImmersion.mp ?_⟩
    rw [U.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact (isAffineHom_diagonal_iff (f := W.toSpec)).mp inferInstance ⊤
      (isAffineOpen_top _) U (by simp) V (by simp) hU hV
  let B := (U : Set W.S)ᶜ
  have : QuasiSober B := U.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.quasiSober
  let w : B := ⟨z, hz⟩
  let C : irreducibleComponents B :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t : B := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have hco : Order.coheight t.val = 1 := by
    have hd := Stacks.Divisors.ringKrullDim_stalk_at_genericPoint_compl_affineOpenImmersion_eq_one
      W.S U C.property (genericPoints.isGenericPoint_ofComponent C) (.inl (U.isOpen.dense hn))
    rw [ringKrullDim_stalk_eq_coheight] at hd
    exact_mod_cast hd
  exact ⟨⟨t.val, hco⟩, t.property, ht.map continuous_subtypeVal⟩

private theorem liftThroughFibre (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (h : Small a) (hf : QFactorial X) (P : Prime X) (y : W.S)
    (hp : P.val ⤳ a.f y) : ∃ F : Prime W, F.val ⤳ y ∧ a.f F.val = P.val := by
  have hq : QCartier P.divisor := by
    apply hf
    intro Q
    by_cases e : P = Q
    · exact ⟨1, by simp [Prime.divisor, e]⟩
    · exact ⟨0, by simp [Prime.divisor, e]⟩
  have he : 0 ≤ P.divisor := by
    intro Q
    simp [Prime.divisor, Finsupp.single_apply]
    split <;> simp
  obtain ⟨G, hG, _, hpush⟩ := pullbackExists hx hw a _ (realCartierOfFactorial hf P.divisor)
  have hy : y ∈ support G := by
    rw [pull_support_eq hx hw hq he hG]
    exact Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),
      hp.mem_closure⟩
  obtain ⟨F,hF,hFy⟩ := Set.mem_iUnion₂.mp hy
  let Q : Prime X := ⟨a.f F.val, h F⟩
  have heq : P = Q := by
    by_contra heq
    exact Finsupp.mem_support_iff.mp hF ((hpush Q F rfl).trans
      (Finsupp.single_eq_of_ne (Ne.symm heq)))
  exact ⟨F, specializes_iff_mem_closure.mpr hFy, congrArg Subtype.val heq.symm⟩

theorem smallOverFactorial (a : Modification W X) (hx : IsNormal X.S)
    (hw : IsNormal W.S) (h : Small a) (hf : QFactorial X) : IsIso a.f := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  have := isProper_of_isProjectiveMorphism a.f a.projective.1
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _) fun x => ?_
  have := IsNormal.stalk_normal x
  apply exists_isIso_restrict_of_finite_fiber_of_normal a.f a.birational x
  have hs (y z : W.S) (hy : a.f y = x) (hz : a.f z = x) : z ⤳ y := by
    rw [specializes_iff_mem_closure, mem_closure_iff]
    intro V hV hyV
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (show y ∈ (⟨V, hV⟩ : W.S.Opens) from hyV)
    refine ⟨z, hUV ?_, rfl⟩
    by_contra hzU
    obtain ⟨E, he, hEz⟩ := complementPrime (W := W) U hU ⟨y, hyU⟩ z hzU
    let P : Prime X := ⟨a.f E.val, h E⟩
    have hp : P.val ⤳ a.f y := (hEz.map a.f.continuous).trans
      (specializes_of_eq (hz.trans hy.symm))
    obtain ⟨F, hF, hf⟩ := liftThroughFibre a hx hw h hf P y hp
    rw [(a.primeOver hx P).unique rfl hf] at he
    exact he (hF.mem_open U.isOpen hyU)
  exact Set.Subsingleton.finite (fun y hy z hz => ((hs z y hz hy).antisymm (hs y z hy hz)).eq)

end BCHM.Graphs
end

/-! Shrinking to the isomorphism locus in relative dimension at most two. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W U : Variety k}

private theorem iso_of_local {S T : Scheme.{u}} (f : T ⟶ S) (V : S.Opens)
    (h : ∀ x ∈ V, ∃ U : S.Opens, x ∈ U ∧ IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro x
  obtain ⟨U, hx, hi⟩ := h x.val x.property
  refine ⟨V.ι ⁻¹ᵁ U, hx, ?_⟩
  have h' : IsIso ((f ∣_ U) ∣_ U.ι ⁻¹ᵁ V) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) hi _
  apply (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U)).hom).mpr
  have h'' := (Arrow.isIso_iff_isIso_of_isIso
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V)).hom).mp h'
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at h''
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact h''

theorem shrinkOffClosed (f : W.S ⟶ U.S) (B : Set W.S) (hc : IsClosed B)
    (hv : ∀ y ∈ B, f y ≠ genericPoint U.S) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ Disjoint B (f ⁻¹' (V : Set U.S)) := by
  have := W.compact
  have : AlgebraicGeometry.IsNoetherian W.S := ⟨⟩
  have : QuasiSober B := hc.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite (irreducibleComponents B) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let y (C : irreducibleComponents B) := (genericPoints.ofComponent C).val
  let V : U.S.Opens := ⟨⋂ C, (closure ({f (y C).val} : Set U.S))ᶜ,
    isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl⟩
  refine ⟨V, ⟨genericPoint U.S, Set.mem_iInter.mpr fun C hC => ?_⟩,
    Set.disjoint_left.mpr fun z hz hzV => ?_⟩
  · exact hv _ (y C).property ((specializes_iff_mem_closure.mpr hC).antisymm
      (genericPoint_specializes _)).eq
  · let w : B := ⟨z,hz⟩
    let C : irreducibleComponents B :=
      ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
    have h : y C ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
      mem_irreducibleComponent
    exact Set.mem_iInter.mp (show f z ∈ ⋂ D, (closure ({f (y D).val} : Set U.S))ᶜ
      from hzV) C (((h.map continuous_subtypeVal).map f.continuous).mem_closure)

theorem target_dimension_le (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (x : W.S) (hx : f x = genericPoint U.S) :
    topologicalKrullDim U.S + (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim W.S := by
  have := W.locallyFiniteType
  have := U.locallyFiniteType
  let e := (Scheme.ΓSpecIso (.of k)).inv
  let : Algebra k (U.S.residueField (f x)) :=
    (e ≫ U.toSpec.appTop ≫ U.S.Γevaluation (f x)).hom.toAlgebra
  let : Algebra k (W.S.residueField x) :=
    (e ≫ W.toSpec.appTop ≫ W.S.Γevaluation x).hom.toAlgebra
  let r : U.S.residueField (f x) →ₐ[k] W.S.residueField x := {
    toRingHom := (f.residueFieldMap x).hom
    commutes' := fun c => by
      change f.residueFieldMap x (U.S.Γevaluation (f x) (U.toSpec.appTop (e c))) =
        W.S.Γevaluation x (W.toSpec.appTop (e c))
      rw [Scheme.Γevaluation_naturality_apply, ← hf]
      rfl }
  let d := Cardinal.toNat (Algebra.trdeg k (U.S.residueField (f x)))
  have hfinite := finTrdeg_iff_trdeg.mp (residueField_finTrdeg k U.toSpec (f x))
  have hdu : topologicalKrullDim U.S = d := by
    rw [topologicalKrullDim_eq_trdeg_residueField k U.S U.toSpec (f x)
      (hx.symm ▸ genericPoint_spec U.S),
      Cardinal.toENat_eq_natCast.mpr (Cardinal.cast_toNat_of_lt_aleph0 hfinite).symm]
    rfl
  have hle : (d : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg k (W.S.residueField x)) := by
    rw [show (d : ℕ∞) = Cardinal.toENat (Algebra.trdeg k (U.S.residueField (f x))) from
      (Cardinal.toENat_eq_natCast.mpr (Cardinal.cast_toNat_of_lt_aleph0 hfinite).symm).symm]
    exact (Cardinal.toENat_le_iff_of_le_aleph0 hfinite.le).mpr (trdeg_le_of_injective r r.injective)
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k W.S W.toSpec x,
    topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k W.S W.toSpec x,
    ringKrullDim_stalk_eq_coheight,hdu]
  exact add_le_add (WithBot.coe_le_coe.mpr hle) le_rfl

theorem horizontal_coheight (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (h : topologicalKrullDim W.S ≤ topologicalKrullDim U.S + 2)
    (x : W.S) (hx : f x = genericPoint U.S) : Order.coheight x ≤ 2 := by
  obtain ⟨d, hd⟩ := Session4.dimensionNatural U
  have ht := (target_dimension_le f hf x hx).trans h
  rw [hd] at ht
  have he : (d : ℕ∞) + Order.coheight x ≤ d + 2 := WithBot.coe_le_coe.mp ht
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top d)).mp he

theorem smallDimensionProof [IsAlgClosed k] (a : Modification X W) (hx : IsNormal X.S)
    (hs : Small a) (hc : Contraction a.f) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (h : topologicalKrullDim X.S ≤ topologicalKrullDim U.S + 2) :
    ∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ IsIso (a.f ∣_ (f ⁻¹ᵁ V)) := by
  rw [Session4.dimensionOfModification a] at h
  let B := {x : W.S | ¬ IsoAt a.f x}
  have hclosed : IsClosed B := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨V,hV,hi⟩ := Classical.not_not.mp (show ¬¬IsoAt a.f x from hx)
    exact ⟨V, fun _ hy hn => hn ⟨V,hy,hi⟩, V.isOpen, hV⟩
  obtain ⟨V,hV,hd⟩ := shrinkOffClosed f B hclosed (fun x hx' he =>
    hx' (smallIsoAt a hx hc.2.1 hs x (.inl (horizontal_coheight f hf h x he))))
  exact ⟨V,hV,iso_of_local _ _ fun x hx =>
    Classical.not_not.mp (fun he => Set.disjoint_left.mp hd he hx)⟩
end BCHM.Graphs
end

/-! A vertical prime for an equidimensional morphism with irreducible fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X U : Variety k}
open Session4

-- Session4.FibreDimensions uses only compatibility over the ground field
-- in the codimension argument. Here the morphism need not be projective.
private theorem dimReduced {T : Scheme.{u}} (C : Closeds T) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal C).subscheme =
      topologicalKrullDim (C : Set T) := by
  let i := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
  have e : Set.range i = C := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr e)).isHomeomorph.topologicalKrullDim_eq

open Stacks.AlgebraicGeometry.LimitFibreDimensionBound in
private theorem dimClosure {π : X.S ⟶ U.S} (hp : π ≫ U.toSpec = X.toSpec) (d : ℕ)
    (h : ∀ y : U.S, topologicalKrullDim (π.fiber y) ≤ d) (x : X.S) :
    topologicalKrullDim (closure ({x} : Set X.S)) ≤
      d + topologicalKrullDim (closure ({π x} : Set U.S)) := by
  have := finiteTypeStructure X
  have := finiteTypeStructure U
  let C := Closeds.closure ({x} : Set X.S)
  let I := Scheme.IdealSheafData.vanishingIdeal C
  let i := I.subschemeι
  let g := i ≫ π
  let z : I.subscheme := ⟨x, subset_closure (Set.mem_singleton x)⟩
  have : IrreducibleSpace I.subscheme :=
    Subtype.irreducibleSpace (isIrreducible_singleton (x := x)).closure
  have hd := topologicalKrullDim_le_fiber_add_imageClosure k (i ≫ X.toSpec) U.toSpec g
    (by dsimp [g]; rw [Category.assoc, hp]) z
  rw [dimReduced] at hd
  refine (dimReduced C).symm.le.trans (hd.trans (add_le_add ?_ ?_))
  · refine (fiberDimensionAt_le_of_isClosedImmersion i π g rfl z).trans ?_
    exact topologicalKrullDimAt_fiber_le_of_topologicalKrullDim_fiber_le π h (i z)
  · refine (Topology.IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w, rfl⟩
    exact specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr (show i w ∈ closure {x} from w.property)).map π.continuous)

private theorem imageCodim {π : X.S ⟶ U.S} (hp : π ≫ U.toSpec = X.toSpec) (d : ℕ)
    (hd : topologicalKrullDim X.S = topologicalKrullDim U.S + d)
    (h : ∀ y : U.S, topologicalKrullDim (π.fiber y) ≤ d) (E : Prime X) :
    Order.coheight (π E.val) ≤ 1 := by
  let y := π E.val
  obtain ⟨n, hn⟩ := dimensionNatural U
  have ht : topologicalKrullDim (closure ({y} : Set U.S)) ≠ ⊤ := by
    apply ne_of_lt
    exact Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (hn.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _)))
  have hb : topologicalKrullDim (closure ({y} : Set U.S)) ≠ ⊥ := fun he =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp he).false
      ⟨y, subset_closure (Set.mem_singleton _)⟩
  let m := (topologicalKrullDim (closure ({y} : Set U.S))).unbotD 0
  have he : topologicalKrullDim (closure ({y} : Set U.S)) = (m.toNat : WithBot ℕ∞) :=
    eq_natCast_unbotD_toNat hb ht
  have hh : (m.toNat : WithBot ℕ∞) + (Order.coheight y : WithBot ℕ∞) + d ≤
      (m.toNat : WithBot ℕ∞) + 1 + d := by
    rw [← he, ← dimensionAt U y, ← hd, dimensionAt X E.val, E.property, WithBot.coe_one,
      add_right_comm, add_comm _ (d : WithBot ℕ∞)]
    exact add_le_add (dimClosure hp d h E.val) le_rfl
  have hh' : (m.toNat : ℕ∞) + Order.coheight y + d ≤ (m.toNat : ℕ∞) + 1 + d := by
    exact_mod_cast hh
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).mp
    ((ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp hh')



theorem dimension_of_fibres (f : X.S ⟶ U.S) (hf : f ≫ U.toSpec = X.toSpec)
    (hd : DenseRange f) (e : ℕ) (h : ∀ y : U.S, topologicalKrullDim (f.fiber y) = e) :
    topologicalKrullDim X.S = topologicalKrullDim U.S + e := by
  have : IsDominant f := ⟨hd⟩
  have := X.locallyFiniteType
  have := U.locallyFiniteType
  have he := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k
    X.toSpec U.toSpec f hf _ (genericPoint_spec X.S)
  have hu := target_dimension_le f hf _ (((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f))
  have hg : Order.coheight (genericPoint X.S) = 0 := Order.coheight_top _
  rw [hg, WithBot.coe_zero,add_zero] at hu
  have hI : topologicalKrullDim
      (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range f.base))).subscheme =
      topologicalKrullDim U.S := by
    rw [dimReduced,Closeds.coe_closure,show closure (Set.range f.base) = Set.univ from hd.closure_range]
    exact (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq
  obtain ⟨n,hn⟩ := dimensionNatural X
  obtain ⟨m,hm⟩ := dimensionNatural U
  rw [h,hI,hn,hm] at he
  rw [hn,hm] at hu ⊢
  have hle : m ≤ n := by exact_mod_cast hu
  have he' : e = n - m := by simpa using he
  rw [he',← Nat.cast_add,Nat.add_sub_of_le hle]

theorem one_le_of_vertical {T : Variety k} (x : T.S) (h : x ≠ genericPoint T.S) :
    1 ≤ Order.coheight x := by
  have hlt : x < genericPoint T.S :=
    lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (genericPoint_specializes x))
      (fun hge => h ((Scheme.le_iff_specializes.mp hge).antisymm (genericPoint_specializes x)).eq)
  have he := Order.coheight_add_one_le hlt
  rw [show Order.coheight (genericPoint T.S) = 0 from Order.coheight_top _,zero_add] at he
  exact he

/-- A height one point over a nongeneric point is generic in its fibre. -/
private theorem prime_over_irreducible (f : X.S ⟶ U.S) [IsDominant f] (P : Prime X)
    (hv : f P.val ≠ genericPoint U.S) (h : IsIrreducible (f ⁻¹' {f P.val}))
    (Q : Prime X) (he : f Q.val = f P.val) : Q = P := by
  let F := f ⁻¹' ({f P.val} : Set U.S)
  have : IrreducibleSpace F := isIrreducible_iff_irreducibleSpace.mp h
  let e := f.fiberHomeo (f P.val)
  have : IrreducibleSpace (f.fiber (f P.val)) := e.irreducibleSpace_iff.mpr inferInstance
  let z : F := e (genericPoint (f.fiber (f P.val)))
  have hz : z.val ≠ genericPoint X.S := fun hz =>
    hv ((show f z.val = f P.val from z.property).symm.trans
      ((congrArg f hz).trans (((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f))))
  have h1 := one_le_of_vertical (T := X) z.val hz
  have hh (R : Prime X) (hR : f R.val = f P.val) : R.val = z.val := by
    have hsp : z.val ⤳ R.val :=
      by
        let y : F := ⟨R.val,hR⟩
        have hs := (genericPoint_specializes (e.symm y)).map e.continuous
        rw [e.apply_symm_apply] at hs
        exact hs.map continuous_subtypeVal
    by_contra hne
    have hlt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
      (fun hge => hne ((Scheme.le_iff_specializes.mp hge).antisymm hsp).eq)
    have hh := (add_le_add_left h1 1).trans (Order.coheight_add_one_le hlt)
    rw [R.property] at hh
    norm_num at hh
  exact Subtype.ext ((hh Q he).trans (hh P rfl).symm)

open Stacks.Chow in
-- The stalk comparison in Stacks.Chow.StalkTransport only needs dominance.
theorem dominant_stalk {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (i : Y ⟶ X)
    [IsDominant i] (y : Y) (a : X.presheaf.stalk (i.base y)) :
    dominantFunctionFieldMap i (algebraMap (X.presheaf.stalk (i.base y)) X.functionField a) =
      algebraMap (Y.presheaf.stalk y) Y.functionField (i.stalkMap y a) := by
  have hη : i.base (genericPoint Y) = genericPoint X :=
    ((tfae_isDominant_of_isIntegral i).out 1 2).mp (inferInstance : IsDominant i)
  have hgen := (genericPoint_spec Y).specializes (Set.mem_univ y)
  have hgenX : genericPoint X ⤳ i.base y := by
    rw [← hη]
    exact hgen.map i.continuous
  have hfieldMap (a : X.presheaf.stalk (genericPoint X)) :
      dominantFunctionFieldMap i a =
        (i.stalkMap (genericPoint Y)).hom
          ((eqToHom (congrArg X.presheaf.stalk hη.symm)).hom a) := by
    change (hη ▸ i.stalkMap (genericPoint Y)).hom a = _
    rw [Stacks.Chow.stalkMap_cast_target i (genericPoint Y) hη, Stacks.Chow.eqToHom_stalkCongr X.presheaf hη.symm,
      Stacks.Chow.stalkCongr_inv_hom X.presheaf hη]
    rfl
  change dominantFunctionFieldMap i ((X.presheaf.stalkSpecializes hgenX).hom a) =
    (Y.presheaf.stalkSpecializes hgen).hom ((i.stalkMap y).hom a)
  have hmap := i.base.hom.map_specializes hgen
  have hstalkHom :
      X.presheaf.stalkSpecializes hgenX ≫ eqToHom (congrArg X.presheaf.stalk hη.symm) =
        X.presheaf.stalkSpecializes hmap := by
    rw [Stacks.Chow.eqToHom_stalkCongr X.presheaf hη.symm, TopCat.Presheaf.stalkCongr_inv,
      TopCat.Presheaf.stalkSpecializes_comp X.presheaf (Inseparable.of_eq hη).le hgenX]
  have hc := congrArg (fun g : X.presheaf.stalk (i.base y) ⟶ Y.presheaf.stalk (genericPoint Y) ↦
    g a) (Scheme.Hom.stalkSpecializes_stalkMap i (genericPoint Y) y hgen)
  calc _ = (i.stalkMap (genericPoint Y)).hom
          ((eqToHom (congrArg X.presheaf.stalk hη.symm)).hom
            ((X.presheaf.stalkSpecializes hgenX).hom a)) := hfieldMap _
    _ = (i.stalkMap (genericPoint Y)).hom ((X.presheaf.stalkSpecializes hmap).hom a) :=
        congrArg _ (congrArg (fun g ↦ g a) hstalkHom)
    _ = (Y.presheaf.stalkSpecializes hgen).hom ((i.stalkMap y).hom a) := by
        simpa only [CommRingCat.comp_apply] using hc


open Stacks.Chow
private theorem positive_pull_at_prime (f : X.S ⟶ U.S) [IsDominant f]
    (hx : IsNormal X.S) (hu : IsNormal U.S) (P : Prime X) (hc : Order.coheight (f P.val) = 1)
    (a : U.F) (ha : a ≠ 0) (ho : U.S.ord a (f P.val) = 1) :
    0 < ord P (dominantFunctionFieldMap f a) := by
  have : IsDiscreteValuationRing (U.S.presheaf.stalk (f P.val)) := primeStalkDVR hu ⟨_,hc⟩
  have : IsDiscreteValuationRing (X.S.presheaf.stalk P.val) := primeStalkDVR hx P
  obtain ⟨r,rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg a).mpr (by rw [ho]; decide)
  let t := f.stalkMap P.val r
  have ht : ¬ IsUnit t := by
    intro hu
    have hu' := (isUnit_map_iff (f.stalkMap P.val).hom r).mp hu
    rw [Scheme.ord_algebraMap_eq_zero_of_isUnit hu'] at ho
    contradiction
  have hr := (map_ne_zero (dominantFunctionFieldMap f)).mpr ha
  rw [dominant_stalk] at hr ⊢
  by_contra! h
  have he : 0 ≤ X.S.ord ((algebraMap (X.S.presheaf.stalk P.val) X.S.functionField t)⁻¹)
      P.val := by rw [Scheme.ord_inv]; exact neg_nonneg.mpr h
  obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr he
  apply ht
  refine IsUnit.of_mul_eq_one u ?_
  apply IsFractionRing.injective _ X.S.functionField
  rw [map_mul,hu,mul_inv_cancel₀ hr,map_one]

theorem verticalPrimeProof (hx : IsNormal X.S) (hu : Regular U) (f : X.S ⟶ U.S)
    (hf : f ≫ U.toSpec = X.toSpec) (hd : DenseRange f) (e : ℕ)
    (h : ∀ y : U.S, IsIrreducible (f ⁻¹' {y}) ∧ topologicalKrullDim (f ⁻¹' {y}) = e)
    (P : Prime X) (hv : f P.val ≠ genericPoint U.S) :
    ∃ (Q : Prime U) (m : ℕ), f P.val = Q.val ∧ 0 < m ∧
      ProperRestriction f Q.divisor (m • P.divisor) := by
  have : IsDominant f := ⟨hd⟩
  have hd' (y) : topologicalKrullDim (f.fiber y) = e :=
    (f.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq.trans (h y).2
  have hc := imageCodim hf e (dimension_of_fibres f hf hd e hd') (fun y => (hd' y).le)
  let Q : Prime U := ⟨f P.val, (hc P).antisymm (one_le_of_vertical (f P.val) hv)⟩
  obtain ⟨V,a,hV,ha,hord⟩ := hu.primeCartier Q Q.val
  have ho := hord Q hV
  have ho' : U.S.ord a (f P.val) = 1 := by
    have h1 : (ord Q a : ℝ) = 1 := by simpa [Prime.divisor] using ho.symm
    exact_mod_cast (show (U.S.ord a (f P.val) : ℝ) = 1 from h1)
  let b := dominantFunctionFieldMap f a
  have hp : 0 < ord P b := positive_pull_at_prime f hx hu.normal P Q.property a ha ho'
  let m := (ord P b).toNat
  refine ⟨Q,m,rfl,by unfold m; omega,1,fun _ => 1,fun _ => Q.divisor,
    fun _ => hu.primeCartier Q,by simp,?_⟩
  intro R
  by_cases he : R = P
  · subst R
    refine ⟨fun _ => a,fun _ => b,fun _ => ⟨⟨V,hV,ha,hord⟩,restrictsDominant f a,
      (map_ne_zero _).mpr ha⟩,?_⟩
    have hm : (m : ℤ) = ord P b := Int.toNat_of_nonneg hp.le
    simp only [Finset.univ_unique,Finset.sum_singleton,one_mul,Finsupp.nsmul_apply,
      nsmul_eq_mul,Prime.divisor,Finsupp.single_eq_same,mul_one]
    exact_mod_cast hm
  have hnot : f R.val ∉ Q.locus := by
    intro hR
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hR)
    have hne : f R.val ≠ Q.val := fun e => he (prime_over_irreducible f P hv (h _).1 R e)
    have hh := (Order.coheight_add_one_le (lt_of_le_not_ge hle (fun hge =>
      hne ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq))).trans (hc R)
    rw [Q.property] at hh
    norm_num at hh
  have h1 : RestrictsFunction f 1 1 := by simpa using restrictsDominant f 1
  refine ⟨fun _ => 1,fun _ => 1,fun _ => ⟨⟨⟨_,isClosed_closure.isOpen_compl⟩,
    hnot,one_ne_zero,?_⟩,h1,one_ne_zero⟩,?_⟩
  · intro R hR
    have hn : R ≠ Q := by
      rintro rfl
      exact hR (subset_closure (Set.mem_singleton _))
    simp [Prime.divisor,hn,hn.symm,ord,Scheme.ord_one]
  · simp [Prime.divisor,he,Ne.symm he,ord,Scheme.ord_one]

end BCHM.Graphs
end

/-! The non-isomorphism locus of a contraction with relatively ample
negative prime divisor is contained in that divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Z : Variety k}

-- The affine restriction criterion is the one from Session4.DirSupport.
set_option backward.isDefEq.respectTransparency false in
private theorem iso_restrict {S T : Scheme.{u}} {f : S ⟶ T} {V : T.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen (f ⁻¹ᵁ V)) :
    IsIso (f ∣_ V) ↔ IsIso (f.app V) := by
  have : IsAffine V := hV
  refine (HasAffineProperty.iff_of_isAffine (P := .isomorphisms _)).trans <|
    (and_iff_right hU).trans ?_
  rw [Scheme.Hom.app_eq_appLE]
  simp only [morphismRestrict_app', TopologicalSpace.Opens.map_top]
  congr! <;> simp [Scheme.Opens.toScheme_presheaf_obj]

private theorem isomorphism_near {f : X.S ⟶ Z.S} (hf : Contraction f)
    (V : Z.S.affineOpens) (U : Z.S.Opens) (z : Z.S) (hz : z ∈ V.1) (hz' : z ∈ U)
    (O : X.S.Opens) (ho : IsAffineOpen O) (h₁ : f ⁻¹ᵁ U ≤ O) (h₂ : O ≤ f ⁻¹ᵁ V.1) :
    IsoAt f z := by
  obtain ⟨s, hs, hm⟩ := V.property.exists_basicOpen_le (V := U) ⟨z, hz'⟩ hz
  refine ⟨Z.S.basicOpen s, hm, (iso_restrict (V.property.basicOpen s) ?_).mpr (hf.2.2.2 _)⟩
  have h := ho.basicOpen (X.S.presheaf.map (homOfLE h₂).op (f.app V.1 s))
  rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen,
      inf_eq_right.mpr ((f.preimage_mono hs).trans h₁)] at h
  exact h

private theorem mappedOrderFloor {r : ℕ} (c : Fin r → ℝ) (φ : ℝ →ₗ[ℚ] ℚ) (n : Fin r → ℤ)
    (hn : ∀ i, φ (c i) = n i) (f : Fin r → X.F) (hf : ∀ i, f i ≠ 0) (P : Prime X) :
    φ (∑ i, c i * (ord P (f i) : ℝ)) = (ord P (∏ i, f i ^ n i) : ℚ) := by
  unfold ord
  rw [map_sum, Scheme.ord_prod _ _ _ (fun i _ => zpow_ne_zero _ (hf i)), Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.ord_zpow, mul_comm (c i), ← zsmul_eq_mul, map_zsmul, hn, zsmul_eq_mul,
    Int.cast_mul, mul_comm]

/-- Turn an effective real combination of principal divisors into a single
regular function with exactly the same zero set on an open. -/
private theorem singleFunction (hx : IsNormal X.S) (U : X.S.Opens) [Nonempty U]
    {r : ℕ} (c : Fin r → ℝ) (f : Fin r → X.F) (hf : ∀ i, f i ≠ 0)
    (D : Prime X → ℝ) (he : ∀ P, D P = ∑ i, c i * (ord P (f i) : ℝ))
    (hp : ∀ P, P.val ∈ U → 0 ≤ D P) :
    ∃ s : Γ(X.S,U), X.S.germToFunctionField U s ≠ 0 ∧
      ∀ P : Prime X, P.val ∈ U → (ord P (X.S.germToFunctionField U s) = 0 ↔ D P = 0) := by
  have hs : (Function.support D).Finite := by
    apply (Set.finite_iUnion (fun i => finiteOrderSupport (X := X) (f i))).subset
    intro P hP
    by_contra hn
    exact hP ((he P).trans (Finset.sum_eq_zero fun i _ => by
      have : ord P (f i) = 0 := by_contra fun h => hn (Set.mem_iUnion.mpr ⟨i,h⟩)
      simp [this]))
  let S := (hs.toFinset.filter (fun P => P.val ∈ U)).image D
  have hS : ∀ t ∈ S, 0 < t := by
    intro t ht
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h',h''⟩ := Finset.mem_filter.mp hP
    exact lt_of_le_of_ne (hp P h'') (Ne.symm (hs.mem_toFinset.mp h'))
  obtain ⟨φ,n,hφ,hn⟩ := integerFunctional c S hS
  let t := ∏ i, f i ^ n i
  have hpos (P : Prime X) (hP : P.val ∈ U) (hd : D P ≠ 0) : 0 < φ (D P) :=
    hφ _ (Finset.mem_image_of_mem D (Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hd,hP⟩))
  have ho (P : Prime X) : φ (D P) = (ord P t : ℚ) :=
    (congrArg φ (he P)).trans (mappedOrderFloor c φ n hn f hf P)
  obtain ⟨s,hg,_⟩ := regularInCodimensionOne hx U t (by
    intro P hP
    suffices h : 0 ≤ (ord P t : ℚ) by exact_mod_cast h
    rw [← ho]
    by_cases e : D P = 0
    · simp [e]
    exact (hpos P hP e).le)
  refine ⟨s,by rw [hg]; exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hf i),?_⟩
  intro P hP
  rw [hg,← Int.cast_eq_zero (α := ℚ),← ho]
  exact ⟨fun h => by_contra fun hd => (hpos P hP hd).ne' h,fun h => by rw [h,map_zero]⟩

private theorem basic_descent {f : X.S ⟶ Z.S} (hf : Contraction f) (hx : IsNormal X.S)
    (V : Z.S.Opens) (x : X.S) (hv : f x ∈ V)
    (O : X.S.Opens) (ho : x ∈ O) [Nonempty (f ⁻¹ᵁ V)] (s : Γ(X.S,f ⁻¹ᵁ V))
    (h0 : X.S.germToFunctionField (f ⁻¹ᵁ V) s ≠ 0)
    (h : ∀ P : Prime X, P.val ∈ O → ord P (X.S.germToFunctionField (f ⁻¹ᵁ V) s) = 0) :
    ∃ U : Z.S.Opens, f x ∈ U ∧ U ≤ V ∧ ∀ P : Prime X, f P.val ∈ U →
      ord P (X.S.germToFunctionField (f ⁻¹ᵁ V) s) = 0 := by
  have := hf.2.2.2 V
  obtain ⟨a,rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.app V)).2 s
  obtain ⟨u,hu,he⟩ := Session1.germ_unit_of_order_zero hx ho _ h0 h
  refine ⟨Z.S.basicOpen a, ?_, Z.S.basicOpen_le a, fun P hp => ?_⟩
  · change x ∈ f ⁻¹ᵁ Z.S.basicOpen a
    rw [f.preimage_basicOpen, X.S.mem_basicOpen _ x (show x ∈ f ⁻¹ᵁ V from hv)]
    have hu' : u = X.S.presheaf.germ (f ⁻¹ᵁ V) x hv (f.app V a) :=
      FaithfulSMul.algebraMap_injective _ X.S.functionField
        (he.trans (X.S.algebraMap_germ_eq_germToFunctionField (show x ∈ f ⁻¹ᵁ V from hv) _).symm)
    rwa [← hu']
  · have hm : P.val ∈ f ⁻¹ᵁ Z.S.basicOpen a := hp
    rw [f.preimage_basicOpen] at hm
    have hV : P.val ∈ f ⁻¹ᵁ V := Z.S.basicOpen_le a hp
    rw [ord, ← X.S.algebraMap_germ_eq_germToFunctionField hV]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit ((X.S.mem_basicOpen _ P.val hV).mp hm)

theorem isoOutsideNegativePrime {f : X.S ⟶ Z.S} (hf : Contraction f) (hx : IsNormal X.S)
    (P : Prime X) (ha : Ample f (-P.divisor)) (x : X.S) (h : x ∉ P.locus) : IsoAt f (f x) := by
  obtain ⟨V',hV,hv,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (f x))
  let V : Z.S.affineOpens := ⟨V',hV⟩
  have : Nonempty (f ⁻¹ᵁ V.1) := ⟨⟨x,hv⟩⟩
  obtain ⟨r,c,A,hc,hA⟩ := ha
  choose m g B hm hg hb hB hgen using fun i => (hc i).2.2 V x hv
  choose O ho hh using fun i => ((hgen i x).mp (hb i)).2.2
  have hg0 (i) := ((hgen i x).mp (hb i)).2.1
  let b (i) := c i / (m i : ℝ)
  let D (Q : Prime X) := ∑ i, b i * (ord Q (g i) : ℝ)
  let d (Q : Prime X) (i) := b i * ((ord Q (g i) : ℝ) + m i * A i Q)
  have hm' (i) : 0 < (m i : ℝ) := by exact_mod_cast hm i
  have hb' (i) : 0 < b i := div_pos (hc i).1 (hm' i)
  have he (Q : Prime X) : D Q = P.divisor Q + ∑ i, d Q i := by
    have he' (i) : d Q i = b i * (ord Q (g i) : ℝ) + c i * A i Q := by
      unfold d
      rw [mul_add,← mul_assoc, show b i * m i = c i from div_mul_cancel₀ _ (hm' i).ne']
    have hu := DFunLike.congr_fun hA Q
    simp only [Finsupp.neg_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] at hu
    simp only [D,he',Finset.sum_add_distrib,← hu]
    abel
  have hp (Q : Prime X) : 0 ≤ P.divisor Q := by
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have hd (Q : Prime X) (hQ : Q.val ∈ f ⁻¹ᵁ V.1) (i) : 0 ≤ d Q i :=
    mul_nonneg (hb' i).le ((unroundedSectionTest _ _ _ _ (hg0 i)).mp (hg i) Q hQ)
  obtain ⟨s,h0,hs⟩ := singleFunction hx (f ⁻¹ᵁ V.1) b g hg0 D (fun _ => rfl)
    (fun Q hQ => by rw [he]; exact add_nonneg (hp Q) (Finset.sum_nonneg fun i _ => hd Q hQ i))
  let U : X.S.Opens := ⟨(⋂ i, (O i : Set X.S)) ∩ (P.locus)ᶜ,
    (isOpen_iInter_of_finite fun i => (O i).isOpen).inter isClosed_closure.isOpen_compl⟩
  have hx' : x ∈ U ⊓ (f ⁻¹ᵁ V.1) := ⟨⟨Set.mem_iInter.mpr ho,h⟩,hv⟩
  obtain ⟨Y,hy,hY,hy'⟩ := basic_descent hf hx V.1 x hv _ hx' s h0 (by
    intro Q hQ
    have hn : P ≠ Q := fun e => hQ.1.2 (e ▸ subset_closure (Set.mem_singleton _))
    rw [(hs Q hQ.2),he,show P.divisor Q = 0 by simp [Prime.divisor,hn], zero_add]
    exact Finset.sum_eq_zero fun i _ => by
      unfold d
      rw [hh i Q (Set.mem_iInter.mp hQ.1.1 i),mul_zero])
  apply isomorphism_near hf V Y _ hv hy (B 0) (hB 0) _ (fun y hy => ((hgen 0 y).mp hy).1)
  intro y hye
  refine (hgen 0 y).mpr ⟨hY hye,hg0 0,f ⁻¹ᵁ Y,hye,?_⟩
  intro Q hQ
  have hz := (hs Q (hY hQ)).mp (hy' Q hQ)
  rw [he] at hz
  have hsum : ∑ i, d Q i = 0 :=
    le_antisymm ((le_add_of_nonneg_left (hp Q)).trans hz.le)
      (Finset.sum_nonneg (fun i _ => hd Q (hY hQ) i))
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd Q (hY hQ) i)).mp hsum
    0 (Finset.mem_univ _)
  exact (mul_eq_zero.mp hterm).resolve_left (hb' 0).ne'

theorem unitPrimeStratum (B : Divisor X) (P : Prime X) (hp : B P = 1) :
    Stratum B P.locus := by
  exact ⟨{P}, Finset.singleton_nonempty P, by simpa using hp, isIrreducible_singleton.closure,
    fun Q hQ => by rw [Finset.mem_singleton.mp hQ], fun T _ ht _ => ht P (Finset.mem_singleton_self _)⟩

theorem primeDimension (P : Prime X) :
    ∃ n : ℕ, topologicalKrullDim P.locus = n ∧ (n : WithBot ℕ∞) < topologicalKrullDim X.S := by
  obtain ⟨r,hr⟩ := Session4.dimensionNatural X
  have ht : topologicalKrullDim P.locus ≠ ⊤ := by
    apply ne_of_lt
    exact Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_lt
      (hr.trans_lt (lt_top_iff_ne_top.mpr (natCast_ne_top_withBot _)))
  have hb : topologicalKrullDim P.locus ≠ ⊥ := fun e =>
    ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp e).false
      ⟨P.val,subset_closure (Set.mem_singleton _)⟩
  let n := (topologicalKrullDim P.locus).unbotD 0
  have he : topologicalKrullDim P.locus = (n.toNat : WithBot ℕ∞) := eq_natCast_unbotD_toNat hb ht
  refine ⟨n.toNat,he,?_⟩
  rw [Session4.dimensionAt X P.val, P.property,WithBot.coe_one]
  change (n.toNat : WithBot ℕ∞) < topologicalKrullDim P.locus + 1
  rw [he]
  exact_mod_cast Nat.lt_succ_self n.toNat

end BCHM.Graphs
end
