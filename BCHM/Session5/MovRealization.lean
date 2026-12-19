module

public import BCHM.Applications
public import BCHM.Session5.Endpoint
public import BCHM.Session5.Coordinates
public import BCHM.Session5.MovContractions
public import BCHM.Session5.MovField
public import BCHM.Session5.MovMulti
public import BCHM.Session5.MovProper
import BCHM.Session2.ResolutionProduct
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.FieldTheory.FinTrdeg
import StacksFrontier.AlgebraicGeometry.Limits.AffineIntoProjective
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.GraphClosure
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! Detecting the drop in dimension by a proper relatively algebraically closed subfield. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical Cardinal
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y U : Variety k}
attribute [local instance] Variety.scalars

theorem fieldDimension (X : Variety k) : topologicalKrullDim X.S =
    (Cardinal.toENat (Algebra.trdeg k X.F) : WithBot ℕ∞) := by
  have := varietyFiniteType X
  let η := genericPoint X.S
  let : Algebra k (X.S.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.Γevaluation η).hom.toAlgebra
  let r : X.F →ₐ[k] X.S.residueField η :=
    { toRingHom := (X.S.residue η).hom, commutes' := fun _ => rfl }
  let e := AlgEquiv.ofBijective r ⟨r.injective,X.S.residue_surjective η⟩
  rw [e.trdeg_eq]
  exact topologicalKrullDim_eq_trdeg_residueField k X.S X.toSpec η (genericPoint_spec _)

theorem ChainField.dimension [IsAlgClosed k] [Uncountable k] {π : X.S ⟶ U.S}
    {G : ℕ → Polarized π} {L : IntermediateField k X.F} (hl : ChainField G L)
    (hp : ProjectiveOver π) (h : NullFamily G)
    (e : Y.F →ₐ[k] X.F) (he : e.fieldRange = L) :
    topologicalKrullDim Y.S < topologicalKrullDim X.S := by
  have hn : Algebra.trdeg L X.F ≠ 0 := by
    intro hz
    have ha := trdeg_eq_zero_iff.mp hz
    apply hl.proper hp h
    exact top_unique fun x _ => hl.algebraic_mem x (Algebra.IsAlgebraic.isAlgebraic x)
  have hp' : 0 < Cardinal.toENat (Algebra.trdeg L X.F) :=
    pos_of_ne_zero (mt Cardinal.toENat_eq_zero.mp hn)
  have := functionFieldFinite Y
  have hfin : Cardinal.toENat (Algebra.trdeg k Y.F) ≠ ⊤ :=
    Cardinal.toENat_ne_top.mpr (trdeg_lt_aleph0 k Y.F)
  have ht : Algebra.trdeg k Y.F = Algebra.trdeg k L := by rw [← he]; exact e.equivFieldRange.trdeg_eq
  have : FaithfulSMul k L := (faithfulSMul_iff_algebraMap_injective k L).mpr (RingHom.injective _)
  have : FaithfulSMul L X.F := (faithfulSMul_iff_algebraMap_injective L X.F).mpr (RingHom.injective _)
  rw [fieldDimension,fieldDimension,← trdeg_add_eq k L (A := X.F),← ht,map_add]
  exact WithBot.coe_lt_coe.mpr ((add_zero _).symm.trans_lt
    ((ENat.add_lt_add_iff_left hfin).mpr hp'))

theorem finiteCoordinates (L : IntermediateField k X.F) :
    ∃ (n : ℕ) (s : ULift.{u} (Fin n) → L),
      ∀ (H : IntermediateField k X.F),
      (∀ i, (s i).val ∈ H) → ∀ x : L, IsAlgebraic H x.val := by
  have := functionFieldFinite X
  have ht : FinTrdeg k L :=
    FinTrdeg.of_trdeg ((trdeg_le_of_injective L.val L.val.injective).trans_lt
      (trdeg_lt_aleph0 k X.F))
  obtain ⟨S,hS⟩ := exists_finset_isTranscendenceBasis k L
  let e : ULift.{u} (Fin S.card) ≃ S := Equiv.ulift.trans S.equivFin.symm
  refine ⟨S.card,fun i => (e i).val,fun H hH x => ?_⟩
  have hle : IntermediateField.adjoin k (Set.range ((↑) : S → L)) ≤ H.comap L.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨y,rfl⟩
    obtain ⟨i,rfl⟩ := e.surjective y
    exact hH i
  let D := IntermediateField.adjoin k (Set.range ((↑) : S → L))
  let φ : D →+* H := (L.val.toRingHom.comp (algebraMap D L)).codRestrict H
    (fun y => hle y.property)
  have := hS.isAlgebraic_field
  exact (Algebra.IsAlgebraic.isAlgebraic (R := D) x).ringHom_of_comp_eq
    φ L.val.toRingHom φ.injective rfl

end BCHM.NR
end

/-! A projective target over the original base recording finitely many
functions in the constant field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y U : Variety k}
attribute [local instance] Variety.scalars

theorem ChainField.baseMap {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
    {L : IntermediateField k X.F} (hl : ChainField G L) :
    ∃ β : Spec (.of L) ⟶ U.S, Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ β =
      X.S.fromSpecStalk (genericPoint X.S) ≫ π := by
  let η := genericPoint X.S
  have hm (t : U.S.presheaf.stalk (π η)) : π.stalkMap η t ∈ L := by
    obtain ⟨O,hO,s,rfl⟩ := U.S.presheaf.exists_germ_eq t
    have : Nonempty (π ⁻¹ᵁ O) := ⟨⟨η,hO⟩⟩
    rw [π.germ_stalkMap_apply O η hO]
    exact hl.baseSection O s
  let g : U.S.presheaf.stalk (π η) →+* L := (π.stalkMap η).hom.codRestrict L hm
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ U.S.fromSpecStalk (π η),?_⟩
  rw [← Category.assoc,← Spec.map_comp]
  exact Scheme.SpecMap_stalkMap_fromSpecStalk π

theorem coordinateTarget {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
    {L : IntermediateField k X.F} (hl : ChainField G L)
    (n : ℕ) (s : ULift.{u} (Fin n) → L) :
    ∃ (Y : Variety k) (ρ : Y.S ⟶ U.S) (g : Spec (.of L) ⟶ Y.S),
      ProjectiveOver ρ ∧ DenseRange g ∧
      Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ g ≫ ρ =
        X.S.fromSpecStalk (genericPoint X.S) ≫ π ∧
      ∀ (E : Type u) [Field E] (i : E →+* X.F) (a : Spec (.of E) ⟶ Y.S),
        Spec.map (CommRingCat.ofHom i) ≫ a = Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ g →
          ∀ t, ∃ x, i x = (s t).val := by
  obtain ⟨β,hβ⟩ := hl.baseMap
  obtain ⟨Y,ρ,g,hρ,hg,he,hc⟩ := coordinateModel (U := U) L.val.toRingHom β n s
  exact ⟨Y,ρ,g,hρ,hg,by rw [he,hβ],hc⟩

end BCHM.NR
end

/-! Resolving a map given on the generic point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y U W : Variety k}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ U.S} {ρ : Y.S ⟶ U.S}

theorem resolveGeneric (hπ : ProjectiveOver π) (hρ : ProjectiveOver ρ)
    (m : Spec X.S.functionField ⟶ Y.S)
    (hm : m ≫ ρ = X.S.fromSpecStalk (genericPoint X.S) ≫ π) :
    ∃ (W : Variety k) (a : Modification W X) (g : W.S ⟶ Y.S),
      IsNormal W.S ∧ ProjectiveOver g ∧ g ≫ ρ = a.f ≫ π ∧
        W.S.fromSpecStalk (genericPoint W.S) ≫ g = Spec.map (CommRingCat.ofHom a.pull.toRingHom) ≫ m := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  have := isProper_of_isProjectiveMorphism ρ hρ.1
  obtain ⟨O,ho,f,hf,he⟩ := spread_out_of_isGermInjective' π ρ m hm
  have hd : Dense (O : Set X.S) := O.isOpen.dense ⟨_,ho⟩
  have : NoetherianSpace O.toScheme := NoetherianSpace.set (O : Set X.S)
  let p := OpenGraphClosure.projection π ρ O f he
  let q := OpenGraphClosure.secondProjection π ρ O f he
  have := OpenGraphClosure.isIntegral_closure π ρ O f he hd
  have hi := OpenGraphClosure.isIso_projection_restrict π ρ O f he
  have hip : IsIso (p ∣_ O) := by unfold p morphismRestrict; infer_instance
  have hb : IsBirational p := by
    apply isBirational_of_isIso_morphismRestrict p O hip
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      obtain ⟨t,-⟩ := (p ∣_ O).homeomorph.surjective ⟨_,ho⟩
      exact (genericPoint_specializes t.val).mem_open (p ⁻¹ᵁ O).isOpen t.property
    · rw [genericPoints_eq_singleton]
      rintro _ (rfl : _ = genericPoint _)
      exact ho
  have hqp : q ≫ ρ = p ≫ π := by
    unfold q p OpenGraphClosure.secondProjection OpenGraphClosure.projection
    rw [Category.assoc, Category.assoc,pullback.condition]
  have hfst : IsProjectiveMorphism (pullback.fst π ρ) :=
    IsProjectiveMorphism.of_iso (pullbackSymmetry ρ π) (Iso.refl X.S) (by simp)
      (IsProjectiveMorphism.baseChange hρ.1 π)
  have hp : IsProjectiveMorphism p := IsHProjective.comp_isClosedImmersion
    (OpenGraphClosure.closureι π ρ O f he) hfst
  have hq : IsProjectiveMorphism q := IsHProjective.comp_isClosedImmersion
    (OpenGraphClosure.closureι π ρ O f he) (IsProjectiveMorphism.baseChange hπ.1 ρ)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  let T : Variety k := ⟨OpenGraphClosure.closure π ρ O f he,p ≫ X.toSpec,
    Resolution.quasiProjective_comp (X := X) p hp⟩
  obtain ⟨c,hc⟩ := Resolution.modification_of_birational (T := T) (X := X) p ⟨hp,rfl⟩ hb
  obtain ⟨W,ν,hw,-⟩ := Resolution.normalization T
  let a := Resolution.compose c ν
  let g := ν.f ≫ q
  have hgp : g ≫ ρ = a.f ≫ π := by
    change (_ ≫ q) ≫ ρ = (ν.f ≫ c.f) ≫ π
    rw [Category.assoc ν.f q,hqp,hc,Category.assoc ν.f p]
  refine ⟨W,a,g,hw,⟨IsProjectiveMorphism.comp ν.projective.1 hq,?_⟩,hgp,?_⟩
  · rw [← hρ.2,← Category.assoc,hgp,Category.assoc,hπ.2,a.projective.2]
  let l := W.S.fromSpecStalk (genericPoint W.S) ≫ ν.f
  let r := Spec.map (CommRingCat.ofHom a.pull.toRingHom) ≫ O.fromSpecStalkOfMem _ ho
  have e : l ≫ p = r ≫ O.ι := by
    unfold l r
    rw [Category.assoc _ _ O.ι,Scheme.Opens.fromSpecStalkOfMem_ι,← a.generic,Category.assoc]
    change _ = _ ≫ ν.f ≫ c.f
    rw [hc]
  have hu : pullback.lift l r e = r ≫ OpenGraphClosure.restrictLift π ρ O f he := by
    apply (cancel_mono (pullback.snd p O.ι)).mp
    rw [pullback.lift_snd,Category.assoc]
    simp [p]
  have hv : l = r ≫ OpenGraphClosure.inclusion π ρ O f he := by
    rw [← pullback.lift_fst l r e,hu,Category.assoc]
    exact congrArg (r ≫ ·) (OpenGraphClosure.restrictLift_fst π ρ O f he)
  change _ ≫ ν.f ≫ q = _
  rw [← Category.assoc]
  change l ≫ q = _
  rw [hv,Category.assoc]
  unfold q
  rw [OpenGraphClosure.inclusion_comp_secondProjection,hf]
  unfold r
  exact Category.assoc _ _ _

end BCHM.NR
end

/-! The normal projective model of the field of constants. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y U W T : Variety k}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ U.S} {G : ℕ → Polarized π}

private theorem finiteStalk {T Y : Scheme.{u}} (d : T ⟶ Y) [AlgebraicGeometry.IsFinite d]
    {t : T} {y : Y} (h : d t = y) :
    ∃ r : Y.presheaf.stalk y →+* T.presheaf.stalk t, r.QuasiFinite ∧
    Spec.map (CommRingCat.ofHom r) ≫ Y.fromSpecStalk y = T.fromSpecStalk t ≫ d := by
  subst y
  exact ⟨(d.stalkMap t).hom,d.quasiFiniteAt t,Scheme.SpecMap_stalkMap_fromSpecStalk d⟩

theorem finiteRange {L : IntermediateField k X.F} (hl : ChainField G L)
    (δ : Spec (.of L) ⟶ Y.S) (hδ : DenseRange δ)
    (d : T.S ⟶ Y.S) [AlgebraicGeometry.IsFinite d] (i : T.F →ₐ[k] X.F)
    (h : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ T.S.fromSpecStalk (genericPoint T.S) ≫ d =
      Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ δ) :
    i.fieldRange ≤ L := by
  let z := IsLocalRing.closedPoint L
  have hz : δ z = genericPoint Y.S := by
    apply Inseparable.eq
    apply Specializes.antisymm _ (genericPoint_specializes _)
    apply specializes_iff_mem_closure.mpr
    refine closure_minimal (s := Set.range δ) ?_ isClosed_closure (hδ _)
    rintro _ ⟨x,rfl⟩
    rw [show x = z from Subsingleton.elim (α := PrimeSpectrum L) _ _]
    exact subset_closure (Set.mem_singleton _)
  let x := IsLocalRing.closedPoint X.F
  have ht : d (genericPoint T.S) = genericPoint Y.S := by
    have hx := congrArg (fun g : Spec X.S.functionField ⟶ Y.S => g x) h
    change d (T.S.fromSpecStalk (genericPoint T.S) (Spec.map (CommRingCat.ofHom i.toRingHom) x)) =
      δ (Spec.map (CommRingCat.ofHom L.val.toRingHom) x) at hx
    rw [
      show Spec.map (CommRingCat.ofHom i.toRingHom) x = IsLocalRing.closedPoint T.F from
        Subsingleton.elim (α := PrimeSpectrum T.F) _ _,
      show Spec.map (CommRingCat.ofHom L.val.toRingHom) x = z from
        Subsingleton.elim (α := PrimeSpectrum L) _ _,
      Scheme.fromSpecStalk_closedPoint,hz] at hx
    exact hx
  obtain ⟨r,hr,he⟩ := finiteStalk d ht
  obtain ⟨a,ha⟩ := pointFromStalk δ hz
  have hc : CommRingCat.ofHom a ≫ CommRingCat.ofHom L.val.toRingHom =
      CommRingCat.ofHom r ≫ CommRingCat.ofHom i.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (Y.S.fromSpecStalk (genericPoint Y.S))).mp
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,ha,Category.assoc,he,h]
  let := r.toAlgebra
  have : Algebra.QuasiFinite Y.F T.F := hr
  have : Module.Finite Y.F T.F := Module.Finite.of_quasiFinite
  rintro _ ⟨t,rfl⟩
  apply hl.algebraic_mem
  exact (Algebra.IsAlgebraic.isAlgebraic (R := Y.F) t).ringHom_of_comp_eq a i.toRingHom
    a.injective (congrArg CommRingCat.Hom.hom hc)

theorem transferredConstants {L : IntermediateField k X.F} (a : X.F →ₐ[k] W.F)
    (i : T.F →ₐ[k] X.F) {b : W.S ⟶ T.S} (hb : FieldMap b (a.comp i))
    (hc : Contraction b) (hw : IsNormal W.S)
    (h : ∀ x : L, IsAlgebraic i.fieldRange x.val) : L ≤ i.fieldRange := by
  let φ : i.fieldRange →+* (a.comp i).fieldRange :=
    (a.toRingHom.comp (algebraMap i.fieldRange X.F)).codRestrict (a.comp i).fieldRange
      (by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩)
  intro x hx
  have ht := (h ⟨x,hx⟩).ringHom_of_comp_eq φ a.toRingHom φ.injective rfl
  obtain ⟨z,hz⟩ := hb.algebraic_mem hc hw _ ht
  exact ⟨z,a.injective hz⟩

theorem steinRealization {L : IntermediateField k X.F} (hl : ChainField G L)
    (hp : ProjectiveOver π) :
    ∃ (Q : MapGraph π) (e : Q.Y.F →ₐ[k] X.F), Contraction Q.b ∧ e.fieldRange = L ∧
      ∃ a : X.F →ₐ[k] Q.W.F, FieldMap Q.a.f a ∧ FieldMap Q.b (a.comp e) := by
  obtain ⟨n,s,hgen⟩ := finiteCoordinates L
  obtain ⟨Y,ρ,δ,hρ,hδ,he,hcoord⟩ := coordinateTarget hl n s
  let m := Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ δ
  have hm : m ≫ ρ = X.S.fromSpecStalk (genericPoint X.S) ≫ π := (Category.assoc _ _ _).trans he
  obtain ⟨W,c,g,hw,hg,hc,hgen'⟩ := resolveGeneric hp hρ m hm
  obtain ⟨T,b,d,hb,hd,hfin,hbg⟩ := Applications.projectiveStein g hg hw
  let Q : MapGraph π := {
    W := W
    normal := hw
    a := c
    Y := T
    normalY := hb.2.1
    ρ := d ≫ ρ
    projective := ⟨IsProjectiveMorphism.comp hd.1 hρ.1,by rw [Category.assoc,hρ.2,hd.2]⟩
    b := b
    compatible := by rw [← Category.assoc,hbg,hc] }
  let α : X.F →ₐ[k] W.F :=
    { toRingHom := c.pull.toRingHom, commutes' := fieldCompatibility c.projective.2 c.generic }
  let a : X.F ≃ₐ[k] W.F := AlgEquiv.ofBijective α c.pull.bijective
  have ha : FieldMap c.f a.toAlgHom := c.generic
  obtain ⟨b',hb'⟩ := genericFieldMap hb.1.2 hb.2.2.1.denseRange
  let i := a.symm.toAlgHom.comp b'
  have hi : FieldMap b (a.toAlgHom.comp i) := by
    rw [show a.toAlgHom.comp i = b' from AlgHom.ext fun z => a.apply_symm_apply (b' z)]
    exact hb'
  let v := Spec.map (CommRingCat.ofHom c.pull.toRingHom)
  have : IsIso v := by
    let e : X.S.functionField ≅ W.S.functionField :=
      { hom := CommRingCat.ofHom c.pull.toRingHom
        inv := CommRingCat.ofHom c.pull.symm.toRingHom
        hom_inv_id := by ext x; exact c.pull.symm_apply_apply x
        inv_hom_id := by ext x; exact c.pull.apply_symm_apply x }
    have : IsIso e.hom := e.isIso_hom
    exact (asIso (Spec.map e.hom)).isIso_hom
  have h : Spec.map (CommRingCat.ofHom i.toRingHom) ≫ T.S.fromSpecStalk (genericPoint T.S) ≫ d =
      Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫ δ := by
    apply (cancel_epi v).mp
    unfold v
    rw [← Category.assoc,← Spec.map_comp,← Category.assoc _ (T.S.fromSpecStalk _)]
    change (Spec.map (CommRingCat.ofHom (a.toAlgHom.comp i).toRingHom) ≫ _) ≫ d = _
    rw [← hi,Category.assoc,hbg,hgen']
  refine ⟨Q,i,hb,SetLike.coe_injective (Set.Subset.antisymm (finiteRange hl δ hδ d i h)
    (transferredConstants a.toAlgHom i hi hb hw ?_)),a.toAlgHom,ha,hi⟩
  exact hgen _ (fun t => hcoord T.F i.toRingHom (T.S.fromSpecStalk (genericPoint T.S) ≫ d) h t)

end BCHM.NR
end
