module

public import BCHM.Session5.Endpoint
public import BCHM.Session5.Extend
public import BCHM.Session5.MovField
public import BCHM.Session5.MovRows
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.Data.Finsupp.Encodable
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-! Orbit tests for tuples over a field of definition. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
universe u
namespace BCHM.NV
variable {K k : Type u} [Field K] [Field k] [Algebra K k] [IsAlgClosed k]

theorem tupleOrbit {ι : Type u} [Finite ι] (x y : ι → k)
    (h : ∀ p : MvPolynomial ι K, aeval x p = 0 ↔ aeval y p = 0) :
    ∃ σ : k ≃ₐ[K] k, ∀ i, σ (x i) = y i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have he (p q : MvPolynomial ι K) : aeval x p = aeval x q ↔ aeval y p = aeval y q := by
    simpa only [map_sub,sub_eq_zero] using h (p-q)
  have hs (a : A) : ∃ p : MvPolynomial ι K, aeval x p = a.val :=
    show a.val ∈ (aeval x : MvPolynomial ι K →ₐ[K] k).range by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact a.property
  choose q hq using hs
  let g : A →ₐ[K] k := {
    toFun := fun a => aeval y (q a)
    map_one' := by rw [← map_one (aeval y : MvPolynomial ι K →ₐ[K] k),← he,hq,map_one]; rfl
    map_zero' := (h _).mp (hq _)
    map_add' := fun a b => by rw [← map_add,← he,hq,map_add,hq,hq]; rfl
    map_mul' := fun a b => by rw [← map_mul,← he,hq,map_mul,hq,hq]; rfl
    commutes' := fun c => by rw [← aeval_C y,← he,hq,aeval_C]; rfl }
  have hg : Function.Injective g := by
    intro a b h
    exact Subtype.ext ((hq a).symm.trans (((he _ _).mpr h).trans (hq b)))
  let e : L →ₐ[K] k := IsFractionRing.liftAlgHom hg
  have : Algebra.EssFiniteType K L := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  obtain ⟨σ,hσ⟩ := NR.extendEmbedding L e
  refine ⟨σ,fun i => ?_⟩
  let a : A := ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have h₁ : σ (x i) = e (algebraMap A L a) := hσ (algebraMap A L a)
  rw [h₁,show e (algebraMap A L a) = g a from IsFractionRing.lift_algebraMap hg a]
  change aeval y (q a) = _
  rw [← aeval_X (R := K) y i,← he,hq,aeval_X]

end BCHM.NV
end

/-! Countable fields of definition. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k]
theorem countableFieldOfDefinition (S : Set k) (h : S.Countable) :
    ∃ K : Subfield k, S ⊆ K ∧ Countable K := by
  have : Countable S := h.to_subtype
  let r := (aeval (fun x : S => x.val) : MvPolynomial S ℤ →ₐ[ℤ] k).toRingHom
  have hs : Subring.closure S ≤ r.range := by
    refine Subring.closure_le.mpr fun x hx => ⟨X ⟨x,hx⟩,?_⟩
    exact aeval_X _ _
  let L := Subfield.closure S
  let e (v : MvPolynomial S ℤ × MvPolynomial S ℤ) := r v.1 / r v.2
  have hl : (L : Set k) ⊆ Set.range e := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Subfield.mem_closure_iff.mp hx
    obtain ⟨p,rfl⟩ := hs hy
    obtain ⟨q,rfl⟩ := hs hz
    exact ⟨(p,q),rfl⟩
  have : Countable L := ((Set.countable_range e).mono hl).to_subtype
  exact ⟨L,Subfield.subset_closure,this⟩

end BCHM.NV
end

/-! A finite extension of transcendental type over k with countably
many marked functions admits compatible automorphisms after fixing
a countable set of coefficients. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
universe u
namespace BCHM.NV
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

private theorem liftFieldPresentation {R : Type u} [CommRing R] (v : R →+* E)
    (hv : ∀ z : E, ∃ x y, z = v x / v y) (e : R ≃+* R)
    (he : ∀ x, v x = 0 ↔ v (e x) = 0) :
    ∃ w : E ≃+* E, ∀ x, w (v x) = v (e x) := by
  let A := v.range
  have hr : ∀ a : A, ∃ x, v x = a.val := fun a => a.property
  choose q hq using hr
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    Subtype.val_injective
  have : IsFractionRing A E := IsFractionRing.of_field A E fun z => by
    obtain ⟨x,y,h⟩ := hv z
    exact ⟨⟨v x,x,rfl⟩,⟨v y,y,rfl⟩,h⟩
  let u := v.comp e.toRingHom
  have hu (x y : R) : v x = v y ↔ u x = u y := by
    change v x = v y ↔ v (e x) = v (e y)
    simpa only [map_sub,sub_eq_zero] using he (x-y)
  let g : A →+* E := {
    toFun := fun a => u (q a)
    map_one' := (hu _ 1).mp ((hq _).trans (map_one v).symm) |>.trans (map_one u)
    map_zero' := (he _).mp (hq _)
    map_add' := fun a b => by
      rw [← map_add,← hu,hq,map_add,hq,hq];rfl
    map_mul' := fun a b => by
      rw [← map_mul,← hu,hq,map_mul,hq,hq];rfl }
  have hg : Function.Injective g := by
    intro a b h
    exact Subtype.ext ((hq a).symm.trans (((hu _ _).mpr h).trans (hq b)))
  let w : E →+* E := IsFractionRing.lift hg
  have hw (x : R) : w (v x) = v (e x) := by
    let a : A := ⟨v x,x,rfl⟩
    change w (algebraMap A E a) = u x
    exact (IsFractionRing.lift_algebraMap hg a).trans ((hu _ _).mp (hq a))
  refine ⟨RingEquiv.ofBijective w ⟨w.injective,?_⟩,hw⟩
  intro z
  obtain ⟨x,y,rfl⟩ := hv z
  exact ⟨v (e.symm x) / v (e.symm y), by rw [map_div₀,hw,hw,e.apply_symm_apply,e.apply_symm_apply]⟩

private theorem fixesPolynomial {ι : Type u} (p : MvPolynomial ι k)
    (σ : k ≃+* k) (h : ∀ c ∈ p.coeffs, σ c = c) :
    mapEquiv ι σ p = p := by
  ext i
  change (MvPolynomial.map σ.toRingHom p).coeff i = _
  rw [coeff_map]
  by_cases he : p.coeff i = 0
  · rw [he,map_zero]
  exact h _ (coeff_mem_coeffs i he)

theorem fieldOfDefinition (S : Set E) (hs : S.Countable) (h : Algebra.EssFiniteType k E) :
    ∃ T : Set k, T.Countable ∧ ∀ σ : k ≃+* k, (∀ a ∈ T, σ a = a) →
      ∃ e : E ≃+* E, (∀ a : k, e (algebraMap k E a) = algebraMap k E (σ a)) ∧
        ∀ z ∈ S, e z = z := by
  obtain ⟨U,hU⟩ := IntermediateField.fg_top_iff.mpr h
  let x : U → E := Subtype.val
  let v := (aeval x : MvPolynomial U k →ₐ[k] E).toRingHom
  have hv (z : E) : ∃ p q, z = v p / v q := by
    have hz : z ∈ IntermediateField.adjoin k (Set.range x) := by
      rw [show Set.range x = (U : Set E) from Subtype.range_val,hU]
      exact IntermediateField.mem_top
    rw [IntermediateField.mem_adjoin_iff_div,Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,h⟩ := hz
    exact ⟨p,q,h⟩
  choose p q hpq using hv
  obtain ⟨R,hR⟩ := (isNoetherianRing_iff_ideal_fg _).mp inferInstance (RingHom.ker v)
  let W := (R : Set (MvPolynomial U k)) ∪ p '' S ∪ q '' S
  have hw : W.Countable := ((R.countable_toSet).union (hs.image p)).union (hs.image q)
  let T := ⋃ r ∈ W, (r.coeffs : Set k)
  refine ⟨T,hw.biUnion fun r _ => r.coeffs.countable_toSet,fun σ hσ => ?_⟩
  let e := MvPolynomial.mapEquiv U σ
  have he (r) (hr : r ∈ W) : e r = r :=
    fixesPolynomial r σ fun c hc => hσ _ (Set.mem_iUnion₂.mpr ⟨r,hr,hc⟩)
  have hk (a : MvPolynomial U k ≃+* MvPolynomial U k)
      (ha : ∀ r ∈ R, a r = r) : RingHom.ker v ≤ Ideal.comap a.toRingHom (RingHom.ker v) := by
    rw [← hR,Ideal.span_le]
    intro r hr
    change a r ∈ Ideal.span (R : Set _)
    rw [ha _ hr]
    exact Ideal.subset_span hr
  have he' (r) (hr : r ∈ R) : e r = r := he _ (.inl (.inl hr))
  have he'' (r) (hr : r ∈ R) : e.symm r = r :=
    (congrArg e.symm (he' r hr).symm).trans (e.symm_apply_apply _)
  have hz (r) : v r = 0 ↔ v (e r) = 0 := by
    refine ⟨fun h => hk e he' h,fun h => ?_⟩
    have h' : v (e.symm (e r)) = 0 := hk e.symm he'' h
    rwa [e.symm_apply_apply] at h'
  obtain ⟨f,hf⟩ := liftFieldPresentation v (fun z => ⟨p z,q z,hpq z⟩) e hz
  refine ⟨f,fun a => ?_,fun z hz => ?_⟩
  · have hc (a) : v (MvPolynomial.C a) = algebraMap k E a := aeval_C x _
    rw [← hc,← hc,hf]
    exact congrArg v (MvPolynomial.map_C σ.toRingHom a)
  rw [hpq z,map_div₀,hf,hf,he (p z) (.inl (.inr ⟨z,hz,rfl⟩)),he (q z) (.inr ⟨z,hz,rfl⟩)]

end BCHM.NV
end

/-! Extending a compatible automorphism of the function field on a
finite affine cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

theorem varietySeparated (X : Variety k) : X.S.IsSeparated := by
  have := X.quasiProjective.isSeparated
  rw [Scheme.isSeparated_iff, ← terminal.comp_from X.toSpec]
  infer_instance

theorem sameGeneric {f g : X.S ⟶ Y.S}
    (h : X.S.fromSpecStalk (genericPoint X.S) ≫ f =
      X.S.fromSpecStalk (genericPoint X.S) ≫ g) : f = g := by
  have := varietySeparated Y
  have := isDominant_fromSpecStalk_genericPoint X.S
  exact ext_of_isDominant_of_isSeparated (terminal.from Y.S)
    (by simp) (X.S.fromSpecStalk (genericPoint X.S)) h

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem glueGeneric {ι : Type u} (U : ι → X.S.Opens) (h : iSup U = ⊤)
    (hn : ∀ i, genericPoint X.S ∈ U i)
    (x : Spec X.S.functionField ⟶ Y.S)
    (he : ∀ i, ∃ f : (U i).toScheme ⟶ Y.S,
      (U i).fromSpecStalkOfMem _ (hn i) ≫ f = x) :
    ∃ f : X.S ⟶ Y.S, X.S.fromSpecStalk (genericPoint X.S) ≫ f = x := by
  have := varietySeparated Y
  choose f hf using he
  let A := X.S.openCoverOfIsOpenCover U h
  let P (i) : X.S.PartialMap Y.S := ⟨U i,(U i).isOpen.dense ⟨_,hn i⟩,f i⟩
  have hhom (i j : A.I₀) : pullback.fst (A.f i) (A.f j) ≫ f i =
      pullback.snd (A.f i) (A.f j) ≫ f j := by
    have heq : (P i).equiv (P j) :=
      Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq _ _ (hn i) (hn j)
        ((hf i).trans (hf j).symm)
    refine (cancel_epi (isPullback_opens_inf (U i) (U j)).isoPullback.hom).mp ?_
    erw [IsPullback.isoPullback_hom_fst_assoc,IsPullback.isoPullback_hom_snd_assoc]
    exact (Scheme.PartialMap.equiv_iff_of_isSeparated
      (terminal.from X.S) (terminal.from Y.S) (f := P i) (g := P j)).mp heq
  refine ⟨A.glueMorphisms f hhom,?_⟩
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show genericPoint X.S ∈ iSup U from h.symm ▸ trivial)
  rw [← Scheme.Opens.fromSpecStalkOfMem_ι _ _ hi,Category.assoc]
  exact (congrArg ((U i).fromSpecStalkOfMem _ hi ≫ ·)
    (A.ι_glueMorphisms f hhom i)).trans (hf i)

def Stabilizes (τ : X.F ≃+* X.F) (U : X.S.Opens) [Nonempty U] : Prop :=
  ∃ r : Γ(X.S,U) ≃+* Γ(X.S,U), ∀ s,
    τ (X.S.germToFunctionField U s) = X.S.germToFunctionField U (r s)

theorem Stabilizes.localize {τ : X.F ≃+* X.F} {U : X.S.Opens} [Nonempty U]
    (hτ : Stabilizes (X := X) τ U) (hU : IsAffineOpen U)
    (h : genericPoint X.S ∈ U) :
    ∃ f : U.toScheme ⟶ X.S, U.fromSpecStalkOfMem _ h ≫ f =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S) := by
  obtain ⟨r,hr⟩ := hτ
  let a := CommRingCat.ofHom r.toRingHom
  let b := CommRingCat.ofHom τ.toRingHom
  have he : X.S.presheaf.germ U _ h ≫ b = a ≫ X.S.presheaf.germ U _ h :=
    CommRingCat.hom_ext (RingHom.ext hr)
  refine ⟨U.toSpecΓ ≫ Spec.map a ≫ hU.fromSpec,?_⟩
  rw [Scheme.Opens.fromSpecStalkOfMem_toSpecΓ_assoc,← Category.assoc,← Spec.map_comp,
    ← he,Spec.map_comp,Category.assoc,← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,
    Category.assoc,IsAffineOpen.toSpecΓ_fromSpec,Scheme.Opens.fromSpecStalkOfMem_ι]

theorem extendsField {ι : Type u} (U : ι → X.S.Opens) (hc : iSup U = ⊤)
    [hn : ∀ i, Nonempty (U i)] (ha : ∀ i, IsAffineOpen (U i))
    (τ : X.F ≃+* X.F) (hτ : ∀ i, Stabilizes (X := X) τ (U i)) :
    ∃ f : X.S ⟶ X.S, IsIso f ∧ X.S.fromSpecStalk (genericPoint X.S) ≫ f =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S) := by
  have hη (i : ι) : genericPoint X.S ∈ U i := by
    obtain ⟨x,hx⟩ := Classical.arbitrary (U i)
    exact (genericPoint_specializes x).mem_open (U i).isOpen hx
  have hτ' (i) : Stabilizes (X := X) τ.symm (U i) := by
    obtain ⟨r,hr⟩ := hτ i
    exact ⟨r.symm,fun s => by apply τ.injective; rw [τ.apply_symm_apply,hr,r.apply_symm_apply]⟩
  obtain ⟨f,hf⟩ := glueGeneric (Y := X) U hc hη _ fun i => (hτ i).localize (ha i) (hη i)
  obtain ⟨g,hg⟩ := glueGeneric (Y := X) U hc hη _ fun i => (hτ' i).localize (ha i) (hη i)
  refine ⟨f,⟨g,?_,?_⟩,hf⟩
  · apply sameGeneric
    rw [← Category.assoc,hf,Category.assoc,hg,← Category.assoc,← Spec.map_comp]
    have e : CommRingCat.ofHom τ.symm.toRingHom ≫ CommRingCat.ofHom τ.toRingHom =
      𝟙 X.S.functionField := CommRingCat.hom_ext (RingHom.ext τ.apply_symm_apply)
    erw [e,Spec.map_id,Category.id_comp]
  · apply sameGeneric
    rw [← Category.assoc,hg,Category.assoc,hf,← Category.assoc,← Spec.map_comp]
    have e : CommRingCat.ofHom τ.toRingHom ≫ CommRingCat.ofHom τ.symm.toRingHom =
      𝟙 X.S.functionField := CommRingCat.hom_ext (RingHom.ext τ.symm_apply_apply)
    erw [e,Spec.map_id,Category.id_comp]

end BCHM.NV
end

/-! Finite systems of affine coordinates and action on their rings. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

theorem genericScalars (X : Variety k) : X.S.fromSpecStalk (genericPoint X.S) ≫ X.toSpec =
    Spec.map (CommRingCat.ofHom (algebraMap k X.F)) := by
  conv_lhs =>
    rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of k)).inv by
        rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
  rfl

theorem actsOnScalars (τ : X.F ≃+* X.F) (σ : k ≃+* k)
    (h : ∀ a, τ (algebraMap k X.F a) = algebraMap k X.F (σ a)) {f : X.S ⟶ X.S}
    (hf : X.S.fromSpecStalk (genericPoint X.S) ≫ f =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)) :
    f ≫ X.toSpec = X.toSpec ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  have := isDominant_fromSpecStalk_genericPoint X.S
  refine ext_of_isDominant_of_isSeparated (terminal.from (Spec (.of k))) (by simp) (X.S.fromSpecStalk (genericPoint X.S)) ?_
  · rw [← Category.assoc,hf,Category.assoc,genericScalars,← Category.assoc,
      genericScalars,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))

structure Coordinates (X : Variety k) where
  U : X.S.Opens
  affine : IsAffineOpen U
  [nonempty : Nonempty U]
  [scalars : Algebra k Γ(X.S,U)]
  «over» : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.S,U))) = affine.fromSpec ≫ X.toSpec
  S : Finset Γ(X.S,U)
  generate : Algebra.adjoin k (S : Set Γ(X.S,U)) = ⊤

attribute [instance] Coordinates.nonempty
attribute [local instance] Coordinates.scalars

theorem coordinatesAtPoint (x : X.S) : ∃ C : Coordinates X, x ∈ C.U := by
  obtain ⟨U,hU,hxU,-⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.S.Opens) from trivial)
  have := NR.varietyFiniteType X
  have : Nonempty U := ⟨⟨_,hxU⟩⟩
  let R := Γ(X.S,U)
  obtain ⟨φ,hφ : Spec.map φ = hU.fromSpec ≫ X.toSpec⟩ :=
    Spec.homEquiv.symm.surjective (hU.fromSpec ≫ X.toSpec)
  have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have hft : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  let : Algebra k R := φ.hom.toAlgebra
  have : Algebra.FiniteType k R := hft
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := k) (A := R)
  exact ⟨⟨U,hU,hφ,S,hS⟩,hxU⟩

theorem coverByCoordinates (X : Variety k) :
    ∃ (ι : Type u) (_ : Fintype ι) (C : ι → Coordinates X), iSup (fun i => (C i).U) = ⊤ := by
  choose C hC using fun x : X.S => coordinatesAtPoint (X := X) x
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((C x).U : Set X.S))
    (fun i => (C i).U.isOpen) fun x _ => Set.mem_iUnion.mpr ⟨x,hC x⟩
  refine ⟨s,inferInstance,fun i => C i.val,top_unique fun x _ => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩

namespace Coordinates
variable (C : Coordinates X)

def germ := (X.S.germToFunctionField C.U).hom

theorem injective : Function.Injective C.germ := X.S.germToFunctionField_injective C.U

theorem germ_map (a : k) : C.germ (algebraMap k Γ(X.S,C.U) a) = algebraMap k X.F a := by
  have hη : genericPoint X.S ∈ C.U := by
    obtain ⟨x,hx⟩ := Classical.arbitrary C.U
    exact (genericPoint_specializes x).mem_open C.U.isOpen hx
  have he : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.S,C.U)) ≫ X.S.germToFunctionField C.U)
      = Spec.map (CommRingCat.ofHom (algebraMap k X.F)) := by
    rw [Spec.map_comp,C.over,← genericScalars]
    change Spec.map (X.S.presheaf.germ C.U _ hη) ≫ _ = _
    rw [← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,Category.assoc,
      IsAffineOpen.toSpecΓ_fromSpec_assoc,Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) a

def functions : Set X.F := C.germ '' (C.S : Set Γ(X.S,C.U))

theorem stableGerm (τ : X.F ≃+* X.F) (σ : k ≃+* k)
    (h : ∀ a, τ (algebraMap k X.F a) = algebraMap k X.F (σ a))
    (hf : ∀ z ∈ C.functions, τ z = z) (x : Γ(X.S,C.U)) :
    ∃ y, C.germ y = τ (C.germ x) := by
  have hx : x ∈ Algebra.adjoin k (C.S : Set Γ(X.S,C.U)) := C.generate.symm ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x,(hf _ ⟨x,hx,rfl⟩).symm⟩
  | algebraMap a => exact ⟨algebraMap k _ (σ a),by rw [C.germ_map,C.germ_map,h]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,map_add,map_add,ha,hb]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a*b,by rw [map_mul,map_mul,map_mul,ha,hb]⟩

theorem stabilizes (τ : X.F ≃+* X.F) (σ : k ≃+* k)
    (h : ∀ a, τ (algebraMap k X.F a) = algebraMap k X.F (σ a))
    (hf : ∀ z ∈ C.functions, τ z = z) : Stabilizes (X := X) τ C.U := by
  choose f hF using C.stableGerm τ σ h hf
  have h' (a) : τ.symm (algebraMap k X.F a) = algebraMap k X.F (σ.symm a) := by
    apply τ.injective
    rw [τ.apply_symm_apply,h,σ.apply_symm_apply]
  have hf' (z) (hz : z ∈ C.functions) : τ.symm z = z := by
    exact (congrArg τ.symm (hf z hz).symm).trans (τ.symm_apply_apply _)
  choose g hG using C.stableGerm τ.symm σ.symm h' hf'
  let e : Γ(X.S,C.U) ≃+* Γ(X.S,C.U) := {
    toFun := f
    invFun := g
    left_inv := fun x => C.injective (by rw [hG,hF,τ.symm_apply_apply])
    right_inv := fun x => C.injective (by rw [hF,hG,τ.apply_symm_apply])
    map_mul' := fun a b => C.injective (by rw [hF,map_mul,map_mul,map_mul,hF,hF])
    map_add' := fun a b => C.injective (by rw [hF,map_add,map_add,map_add,hF,hF]) }
  exact ⟨e,fun s => (hF s).symm⟩

end Coordinates
end BCHM.NV
end

/-! Marked charts and pullbacks of affine generators. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

structure FieldAction (σ : k ≃+* k) (X : Variety k) where
  f : X.S ⟶ X.S
  iso : IsIso f
  τ : X.F ≃+* X.F
  comm : ∀ a : k, τ (algebraMap k X.F a) = algebraMap k X.F (σ a)
  generic : X.S.fromSpecStalk (genericPoint X.S) ≫ f =
    Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)

attribute [instance] FieldAction.iso
variable {σ : k ≃+* k}

namespace FieldAction

theorem base (A : FieldAction σ X) : A.f ≫ X.toSpec =
    X.toSpec ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  actsOnScalars _ _ A.comm A.generic

def back (A : FieldAction σ X) : FieldAction σ.symm X where
  f := inv A.f
  iso := by infer_instance
  τ := A.τ.symm
  comm := fun a => by
    apply A.τ.injective
    rw [A.τ.apply_symm_apply,A.comm,σ.apply_symm_apply]
  generic := by
    apply (cancel_mono A.f).mp
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.assoc,A.generic,
      ← Category.assoc,← Spec.map_comp]
    have e : CommRingCat.ofHom A.τ.toRingHom ≫ CommRingCat.ofHom A.τ.symm.toRingHom =
      𝟙 X.S.functionField := CommRingCat.hom_ext (RingHom.ext A.τ.symm_apply_apply)
    erw [e,Spec.map_id,Category.id_comp]

theorem preimageOfGerm (A : FieldAction σ X) {U : X.S.Opens} [Nonempty U]
    (hu : ∀ x, A.f x ∈ U ↔ x ∈ U) {s t : Γ(X.S,U)}
    (h : A.τ (X.S.germToFunctionField U s) = X.S.germToFunctionField U t) :
    A.f ⁻¹ᵁ X.S.basicOpen s = X.S.basicOpen t := by
  have he : A.f ⁻¹ᵁ U = U := Opens.ext (Set.ext hu)
  have : Nonempty (A.f ⁻¹ᵁ U) := by rw [he]; infer_instance
  have ht : A.f.appLE U U he.ge s = t := by
    apply X.S.germToFunctionField_injective U
    rw [← h]
    exact (show _ = X.S.germToFunctionField _ (A.f.app U s) from
      TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans (NR.fieldRestriction A.generic s).symm
  rw [← ht,Scheme.basicOpen_appLE]
  exact (inf_eq_right.mpr ((show A.f ⁻¹ᵁ X.S.basicOpen s ≤ A.f ⁻¹ᵁ U from
    fun {x} hx => X.S.basicOpen_le s (show A.f x ∈ X.S.basicOpen s from hx)).trans he.le)).symm

theorem preimageOfRow (A : FieldAction σ X) (D : Row X) [Nonempty D.U]
    (hu : ∀ x, A.f x ∈ D.U ↔ x ∈ D.U)
    (ht : ∀ i, A.τ (X.S.germToFunctionField D.U (D.t i)) =
      X.S.germToFunctionField D.U (D.t i)) (c : Fin D.n → k) :
    A.f ⁻¹ᵁ X.S.basicOpen (D.sectionOf c) =
      X.S.basicOpen (D.sectionOf (σ ∘ c)) := by
  have hc (a : k) : X.S.germToFunctionField D.U (Row.scalar X D.U a) =
      algebraMap k X.F a := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  apply A.preimageOfGerm hu
  simp only [Row.sectionOf,map_sum,map_mul,hc,A.comm,ht,Function.comp_apply]

theorem onChart (A : FieldAction σ X) (C : Coordinates X)
    (h : ∀ z ∈ C.functions, A.τ z = z) :
    ∃ r : Γ(X.S,C.U) ≃+* Γ(X.S,C.U), (∀ s, A.τ (C.germ s) = C.germ (r s)) ∧
      C.affine.fromSpec ≫ A.f =
        Spec.map (CommRingCat.ofHom r.toRingHom) ≫ C.affine.fromSpec := by
  obtain ⟨r,hr⟩ := C.stabilizes _ _ A.comm h
  refine ⟨r,hr,?_⟩
  have := varietySeparated X
  let a := Spec.map (X.S.germToFunctionField C.U)
  have hη : genericPoint X.S ∈ C.U := by
    obtain ⟨x,hx⟩ := Classical.arbitrary C.U
    exact (genericPoint_specializes x).mem_open C.U.isOpen hx
  have he : a ≫ C.affine.fromSpec = X.S.fromSpecStalk (genericPoint X.S) := by
    change Spec.map (X.S.presheaf.germ C.U _ hη) ≫ _ = _
    rw [← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,Category.assoc,
      IsAffineOpen.toSpecΓ_fromSpec,Scheme.Opens.fromSpecStalkOfMem_ι]
  have : IsDominant (a ≫ C.affine.fromSpec) := by
    rw [he]
    exact isDominant_fromSpecStalk_genericPoint _
  have := IsDominant.of_comp_of_isOpenImmersion a C.affine.fromSpec
  have hc : a ≫ Spec.map (CommRingCat.ofHom r.toRingHom) =
      Spec.map (CommRingCat.ofHom A.τ.toRingHom) ≫ a := by
    unfold a
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s => (hr s).symm))
  have : IsReduced (Spec Γ(X.S,C.U)) := isReduced_of_isOpenImmersion C.affine.fromSpec
  refine ext_of_isDominant_of_isSeparated (CategoryTheory.Limits.terminal.from X.S) (by simp) a ?_
  rw [← Category.assoc,he,A.generic,← Category.assoc _ (Spec.map _),hc,Category.assoc,he]

theorem chart_mem (A : FieldAction σ X) (C : Coordinates X)
    (h : ∀ z ∈ C.functions, A.τ z = z) (x : X.S) (hx : x ∈ C.U) : A.f x ∈ C.U := by
  obtain ⟨r,-,hr⟩ := A.onChart C h
  change x ∈ (C.U : Set X.S) at hx
  change A.f x ∈ (C.U : Set X.S)
  rw [← C.affine.range_fromSpec] at hx ⊢
  obtain ⟨p,rfl⟩ := hx
  exact ⟨Spec.map (CommRingCat.ofHom r.toRingHom) p,congrArg
    (fun u : Spec Γ(X.S,C.U) ⟶ X.S => u p) hr.symm⟩

end FieldAction

theorem markOpen (U : X.S.Opens) :
    ∃ S : Set X.F, S.Countable ∧ ∀ (σ : k ≃+* k) (A : FieldAction σ X),
      (∀ z ∈ S, A.τ z = z) → ∀ x, A.f x ∈ U ↔ x ∈ U := by
  have hall (x : U) : ∃ C : Coordinates X, x.val ∈ C.U ∧ C.U ≤ U := by
    obtain ⟨V,hV,hxV,hVU⟩ := exists_isAffineOpen_mem_and_subset x.property
    have := NR.varietyFiniteType X
    have : Nonempty V := ⟨⟨_,hxV⟩⟩
    let R := Γ(X.S,V)
    obtain ⟨φ,hφ : Spec.map φ = hV.fromSpec ≫ X.toSpec⟩ :=
      Spec.homEquiv.symm.surjective (hV.fromSpec ≫ X.toSpec)
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    have hft : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ‹_›
    let : Algebra k R := φ.hom.toAlgebra
    have : Algebra.FiniteType k R := hft
    obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := k) (A := R)
    exact ⟨⟨V,hV,hφ,S,hS⟩,hxV,hVU⟩
  choose C hC hC' using hall
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := {}
  obtain ⟨l,hl⟩ := (NoetherianSpace.isCompact (U : Set X.S)).elim_finite_subcover
    (fun x => ((C x).U : Set X.S)) (fun x => (C x).U.isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hC _⟩)
  let S := ⋃ i ∈ l, (C i).functions
  have hh (σ : k ≃+* k) (A : FieldAction σ X) (h : ∀ z ∈ S, A.τ z = z)
      (x : X.S) (hx : x ∈ U) : A.f x ∈ U := by
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hl hx)
    exact hC' i (A.chart_mem (C i) (fun z hz => h z (Set.mem_iUnion₂.mpr ⟨i,hi,hz⟩)) x hxi)
  refine ⟨S,l.countable_toSet.biUnion fun i _ => (C i).S.countable_toSet.image _,
    fun σ A h x => ⟨fun hx => ?_,hh σ A h x⟩⟩
  have ht := hh _ A.back (fun z hz => (congrArg A.τ.symm (h z hz).symm).trans
    (A.τ.symm_apply_apply z)) _ hx
  change inv A.f (A.f x) ∈ U at ht
  rwa [← Scheme.Hom.comp_apply,IsIso.hom_inv_id] at ht

end BCHM.NV
end

/-! A morphism between marked varieties can be made equivariant by
marking only finitely many more functions on each side. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars Coordinates.scalars

private theorem chartMap (g : X.S ⟶ Y.S) (hg : g ≫ Y.toSpec = X.toSpec)
    (D : Coordinates Y) (h : g (genericPoint X.S) ∈ D.U) :
    ∃ φ : Γ(Y.S,D.U) →ₐ[k] X.F,
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.affine.fromSpec =
        X.S.fromSpecStalk (genericPoint X.S) ≫ g := by
  let m := X.S.fromSpecStalk (genericPoint X.S) ≫ g
  have hr : Set.range m ⊆ Set.range D.affine.fromSpec := by
    rw [D.affine.range_fromSpec]
    rintro _ ⟨t,rfl⟩
    rw [show t = IsLocalRing.closedPoint X.S.functionField from
      Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _]
    unfold m
    erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint]
    exact h
  obtain ⟨φ,hφ : Spec.map φ = IsOpenImmersion.lift D.affine.fromSpec m hr⟩ :=
    Spec.homEquiv.symm.surjective _
  have he : Spec.map φ ≫ D.affine.fromSpec = m := by
    rw [hφ,IsOpenImmersion.lift_fac]
  have hp : CommRingCat.ofHom (algebraMap k Γ(Y.S,D.U)) ≫ φ =
      CommRingCat.ofHom (algebraMap k X.F) := by
    apply Spec.map_injective
    rw [Spec.map_comp,D.over,← Category.assoc,he]
    unfold m
    rw [Category.assoc,hg,genericScalars]
  exact ⟨{toRingHom := φ.hom,commutes' := fun c =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp) c},he⟩

theorem markMorphism (g : X.S ⟶ Y.S) (hg : g ≫ Y.toSpec = X.toSpec) :
    ∃ (S : Set X.F) (T : Set Y.F), S.Countable ∧ T.Countable ∧
      ∀ (σ : k ≃+* k) (A : FieldAction σ X) (B : FieldAction σ Y),
        (∀ z ∈ S, A.τ z = z) → (∀ z ∈ T, B.τ z = z) → A.f ≫ g = g ≫ B.f := by
  obtain ⟨D,hD⟩ := coordinatesAtPoint (X := Y) (g (genericPoint X.S))
  obtain ⟨φ,hφ⟩ := chartMap g hg D hD
  refine ⟨φ '' (D.S : Set _),D.functions,D.S.countable_toSet.image _,
    D.S.countable_toSet.image _,fun σ A B hA hB => ?_⟩
  obtain ⟨r,hr,he⟩ := B.onChart D hB
  have e (z : Γ(Y.S,D.U)) : A.τ (φ z) = φ (r z) := by
    have hz : z ∈ Algebra.adjoin k (D.S : Set Γ(Y.S,D.U)) := by rw [D.generate];trivial
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      have h : r z = z := D.injective ((hr z).symm.trans (hB _ ⟨z,hz,rfl⟩))
      exact (hA _ ⟨z,hz,rfl⟩).trans (congrArg φ h.symm)
    | algebraMap a =>
      have h : r (algebraMap k _ a) = algebraMap k _ (σ a) := by
        apply D.injective
        rw [← hr,D.germ_map,B.comm,D.germ_map]
      rw [h,φ.commutes,φ.commutes,A.comm]
    | add x y _ _ hx hy => simp only [map_add,hx,hy]
    | mul x y _ _ hx hy => simp only [map_mul,hx,hy]
  have eq : CommRingCat.ofHom φ.toRingHom ≫ CommRingCat.ofHom A.τ.toRingHom =
      CommRingCat.ofHom r.toRingHom ≫ CommRingCat.ofHom φ.toRingHom :=
    CommRingCat.hom_ext (RingHom.ext e)
  apply sameGeneric
  rw [← Category.assoc,A.generic,Category.assoc,← Category.assoc _ g B.f,
    ← hφ,Category.assoc,he,← Category.assoc,← Spec.map_comp,eq,Spec.map_comp,Category.assoc]

theorem actionWithMarks (X : Variety k) (T : Set X.F) (ht : T.Countable) :
    ∃ S : Set k, S.Countable ∧ ∀ σ : k ≃+* k, (∀ c ∈ S, σ c = c) →
      ∃ A : FieldAction σ X, ∀ z ∈ T, A.τ z = z := by
  obtain ⟨ι,_,C,hC⟩ := coverByCoordinates X
  have hi : ∀ i, Nonempty (C i).U := fun i => (C i).nonempty
  let R := T ∪ ⋃ i, (C i).functions
  have hr : R.Countable := ht.union (Set.countable_iUnion fun i =>
    (C i).S.countable_toSet.image _)
  obtain ⟨S,hS,h⟩ := fieldOfDefinition R hr (NR.functionFieldFinite X)
  refine ⟨S,hS,fun σ hσ => ?_⟩
  obtain ⟨τ,hτ,hf⟩ := h σ hσ
  obtain ⟨f,his,he⟩ := extendsField (X := X) (fun i => (C i).U) hC
    (fun i => (C i).affine) τ fun i =>
      (C i).stabilizes τ σ hτ fun z hz => hf z (.inr (Set.mem_iUnion.mpr ⟨i,hz⟩))
  exact ⟨⟨f,his,τ,hτ,he⟩,fun z hz => hf z (.inl hz)⟩

theorem markPoint (x : X.S) : ∃ S : Set X.F, S.Countable ∧
    ∀ (σ : k ≃+* k) (A : FieldAction σ X), (∀ z ∈ S, A.τ z = z) → A.f x = x := by
  let U : X.S.Opens := ⟨(closure ({x} : Set X.S))ᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨S,hS,h⟩ := markOpen (X := X) U
  refine ⟨S,hS,fun σ A hA => ?_⟩
  have hh (y) : A.f y ∈ closure ({x} : Set X.S) ↔ y ∈ closure ({x} : Set X.S) :=
    not_iff_not.mp (h σ A hA y)
  have ht : x ⤳ A.f x :=
    specializes_iff_mem_closure.mpr ((hh x).mpr (subset_closure (Set.mem_singleton _)))
  have hu : x ⤳ inv A.f x := by
    apply specializes_iff_mem_closure.mpr
    rw [← hh,← Scheme.Hom.comp_apply,IsIso.inv_hom_id]
    exact subset_closure (Set.mem_singleton x)
  have hv := hu.map A.f.continuous
  rw [← Scheme.Hom.comp_apply,IsIso.inv_hom_id] at hv
  exact (hv.antisymm ht).eq

theorem markRows (R : Set (Row X)) (hr : R.Countable) (hn : ∀ r ∈ R, Nonempty r.U) :
    ∃ T : Set X.F, T.Countable ∧ ∀ (σ : k ≃+* k) (A : FieldAction σ X),
      (∀ z ∈ T, A.τ z = z) → ∀ D ∈ R, ∀ c,
        A.f ⁻¹ᵁ X.S.basicOpen (D.sectionOf c) = X.S.basicOpen (D.sectionOf (σ ∘ c)) := by
  have : Countable R := hr.to_subtype
  choose S hS hh using fun r : R => markOpen (X := X) r.val.U
  have : ∀ r : R, Nonempty r.val.U := fun r => hn _ r.property
  let M (r : R) := Set.range fun i => X.S.germToFunctionField r.val.U (r.val.t i)
  let T := ⋃ r, S r ∪ M r
  refine ⟨T,Set.countable_iUnion fun r => (hS r).union (Set.countable_range _),
    fun σ A hA D hD c => ?_⟩
  have := hn D hD
  exact A.preimageOfRow D (hh ⟨D,hD⟩ σ A fun z hz => hA z
    (Set.mem_iUnion.mpr ⟨⟨D,hD⟩,.inl hz⟩))
      (fun i => hA _ (Set.mem_iUnion.mpr ⟨⟨D,hD⟩,.inr (Set.mem_range_self i)⟩)) c

end BCHM.NV
end
