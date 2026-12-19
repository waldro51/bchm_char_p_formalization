module

public import BCHM.Divisors
public import BCHM.Session5.Constants
public import BCHM.Session5.MovGeneral
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! Compatibility of the generic field map with sections on affine charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y T U : Variety k}
attribute [local instance] Variety.scalars

section
variable {f : Y.S ⟶ X.S} {e : X.F →+* Y.F}

theorem fieldRestriction (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    {O : X.S.Opens} [Nonempty O] [Nonempty (f ⁻¹ᵁ O)] (s : Γ(X.S,O)) :
    e (X.S.germToFunctionField O s) = Y.S.germToFunctionField _ (f.app O s) := by
  obtain ⟨y,hy⟩ := Classical.arbitrary (f ⁻¹ᵁ O)
  let φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S) :=
    CommRingCat.ofHom e
  have h : X.S.presheaf.stalkSpecializes (genericPoint_specializes (f y)) ≫ φ =
      f.stalkMap y ≫ Y.S.presheaf.stalkSpecializes (genericPoint_specializes y) := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (f y))).mp
    simp only [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact he.symm
  rw [← X.S.algebraMap_germ_eq_germToFunctionField (x := f y) (U := O) hy,
    ← Y.S.algebraMap_germ_eq_germToFunctionField hy,← f.germ_stalkMap_apply O y hy]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) (X.S.presheaf.germ O _ hy s)

theorem fieldCompatibility (hf : f ≫ X.toSpec = Y.toSpec)
    (he : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom e) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (r : k) : e (algebraMap k X.F r) = algebraMap k Y.F r := by
  let a := (Scheme.ΓSpecIso (CommRingCat.of k)).inv r
  change e (X.S.germToFunctionField ⊤ (X.toSpec.appTop a)) =
    Y.S.germToFunctionField ⊤ (Y.toSpec.appTop a)
  have : Nonempty (f ⁻¹ᵁ (⊤ : X.S.Opens)) := by rw [Scheme.Hom.preimage_top]; infer_instance
  rw [fieldRestriction he (O := ⊤) (X.toSpec.appTop a),← hf]
  rfl

private theorem genericMapAt {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) (x : X) (h : f y = x) :
    ∃ e : X.presheaf.stalk x →+* Y.presheaf.stalk y,
      Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk x := by
  subst x
  exact ⟨(f.stalkMap y).hom,(Scheme.SpecMap_stalkMap_fromSpecStalk f).symm⟩

theorem genericFieldMap (hf : f ≫ X.toSpec = Y.toSpec) (hs : DenseRange f) :
    ∃ a : X.F →ₐ[k] Y.F, FieldMap f a := by
  have he : f (genericPoint Y.S) = genericPoint X.S := by
    apply Inseparable.eq
    apply Specializes.antisymm _ (genericPoint_specializes _)
    apply specializes_iff_mem_closure.mpr
    exact closure_minimal (s := Set.range f) (by
      rintro _ ⟨x,rfl⟩
      exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map f.continuous))
      isClosed_closure (hs _)
  obtain ⟨e,he⟩ := genericMapAt f _ _ he
  exact ⟨{toRingHom := e, commutes' := fieldCompatibility hf he},he⟩

theorem FieldMap.generic {a : X.F →ₐ[k] Y.F} (h : FieldMap f a) :
    f (genericPoint Y.S) = genericPoint X.S := by
  let y := IsLocalRing.closedPoint Y.S.functionField
  let x := Spec.map (CommRingCat.ofHom a.toRingHom) y
  have hy : Y.S.fromSpecStalk (genericPoint Y.S) y = genericPoint Y.S :=
    Scheme.fromSpecStalk_closedPoint
  have hx : X.S.fromSpecStalk (genericPoint X.S) x = genericPoint X.S := by
    rw [show x = IsLocalRing.closedPoint X.S.functionField from
      Subsingleton.elim (α := PrimeSpectrum X.S.functionField) _ _]
    exact Scheme.fromSpecStalk_closedPoint
  exact (congrArg f hy).symm.trans ((congrArg (fun f : Spec Y.S.functionField ⟶ X.S =>
    f y) h).trans hx)

theorem FieldMap.comp {g : T.S ⟶ Y.S} {a : X.F →ₐ[k] Y.F} {b : Y.F →ₐ[k] T.F}
    (ha : FieldMap f a) (hb : FieldMap g b) : FieldMap (g ≫ f) (b.comp a) := by
  change _ ≫ _ ≫ _ = Spec.map (CommRingCat.ofHom a.toRingHom ≫
    CommRingCat.ofHom b.toRingHom) ≫ _
  rw [Spec.map_comp,Category.assoc,← ha,← Category.assoc,hb,Category.assoc]

theorem FieldMap.unique {a b : X.F →ₐ[k] Y.F} (ha : FieldMap f a) (hb : FieldMap f b) :
    a = b := by
  have h : CommRingCat.ofHom a.toRingHom = CommRingCat.ofHom b.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    exact ha.symm.trans hb
  exact AlgHom.ext (fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) t)
end

private theorem germImageEq {X Y : Scheme.{u}} [IsIntegral X] {a b : X ⟶ Y}
    (h : a = b) (O : Y.Opens) [Nonempty (a ⁻¹ᵁ O)] [Nonempty (b ⁻¹ᵁ O)] (s : Γ(Y,O)) :
    X.germToFunctionField _ (a.app O s) = X.germToFunctionField _ (b.app O s) := by
  subst b
  rfl

theorem ChainField.baseSection {π : X.S ⟶ U.S} {G : ℕ → Polarized π}
    {L : IntermediateField k X.F} (hl : ChainField G L) (O : U.S.Opens)
    [Nonempty (π ⁻¹ᵁ O)] (s : Γ(U.S,O)) :
    X.S.germToFunctionField _ (π.app O s) ∈ L := by
  refine (hl _).mpr fun F => ?_
  obtain ⟨x,hx⟩ := Classical.arbitrary (π ⁻¹ᵁ O)
  have h : F.eval (genericPoint F.T.S) ∈ π ⁻¹ᵁ O :=
    F.evalField.generic.symm ▸ (genericPoint_specializes x).mem_open (π ⁻¹ᵁ O).isOpen hx
  have : Nonempty (F.eval ⁻¹ᵁ π ⁻¹ᵁ O) := ⟨⟨_,h⟩⟩
  have h' : F.g (genericPoint F.T.S) ∈ F.β ⁻¹ᵁ O := by
    change (F.g ≫ F.β) _ ∈ O
    rw [← F.overBase]
    exact h
  have : Nonempty (F.β ⁻¹ᵁ O) := ⟨⟨_,h'⟩⟩
  have : Nonempty (F.g ⁻¹ᵁ F.β ⁻¹ᵁ O) := ⟨⟨_,h'⟩⟩
  refine ⟨F.B.S.germToFunctionField _ (F.β.app O s),?_⟩
  refine (fieldRestriction F.gField _).trans (Eq.trans ?_
    (fieldRestriction F.evalField _).symm)
  have : Nonempty ((F.g ≫ F.β) ⁻¹ᵁ O) := ⟨⟨_,h'⟩⟩
  have : Nonempty ((F.eval ≫ π) ⁻¹ᵁ O) := ⟨⟨_,h⟩⟩
  change F.T.S.germToFunctionField _ ((F.g ≫ F.β).app O s) =
    F.T.S.germToFunctionField _ ((F.eval ≫ π).app O s)
  exact germImageEq F.overBase.symm O s

end BCHM.NR
end

/-! Algebraic elements over the base of a contraction are constant on its
generic fibre. They have no horizontal pole, hence are regular over a dense
open and descend by the isomorphism on sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NR
open BCHM.NV
variable {k : Type u} [Field k] {X Y : Variety k}
attribute [local instance] Variety.scalars

private theorem algebraicRegular {K F A : Type u} [Field K] [Field F] [CommRing A]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra A F] [IsFractionRing A F]
    [Algebra k K] [Algebra k F] (e : K →ₐ[k] F) (φ : K →+* A)
    (hφ : ∀ z, algebraMap A F (φ z) = e z)
    {t : F} (ht : IsAlgebraic e.fieldRange t) :
    ∃ y : A, algebraMap A F y = t := by
  let ρ := φ.comp e.equivFieldRange.symm.toAlgHom.toRingHom
  let := ρ.toAlgebra
  have : IsScalarTower e.fieldRange A F := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change x.val = algebraMap A F (φ (e.equivFieldRange.symm x))
    rw [hφ]
    exact congrArg Subtype.val (e.equivFieldRange.apply_symm_apply x).symm
  exact IsIntegrallyClosed.isIntegral_iff.mp (ht.isIntegral.tower_top)

theorem horizontalRegular {f : Y.S ⟶ X.S} {e : X.F →ₐ[k] Y.F} (he : FieldMap f e)
    (hy : IsNormal Y.S) {t : Y.F} (ht : IsAlgebraic e.fieldRange t)
    (P : Prime Y) (hP : f P.val = genericPoint X.S) : 0 ≤ ord P t := by
  let φ := X.S.presheaf.stalkSpecializes (specializes_of_eq hP) ≫ f.stalkMap P.val
  let ι := Y.S.presheaf.stalkSpecializes (genericPoint_specializes P.val)
  have h : φ ≫ ι = CommRingCat.ofHom e.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    unfold φ ι
    simp only [Spec.map_comp,Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk,Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    exact he
  have := primeStalkDVR hy P
  exact (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) t).mp
    (algebraicRegular e φ.hom (fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x) ht)

theorem FieldMap.algebraic_mem {f : Y.S ⟶ X.S} {e : X.F →ₐ[k] Y.F} (he : FieldMap f e)
    (hc : Contraction f) (hy : IsNormal Y.S) (t : Y.F) (ht : IsAlgebraic e.fieldRange t) :
    t ∈ e.fieldRange := by
  let D := {P : Prime Y | ord P t < 0}
  have hd : D.Finite := (finiteOrderSupport t).subset fun P hp => ne_of_lt hp
  let E := ⋃ P ∈ D, closure ({f P.val} : Set X.S)
  have hE : IsClosed E := hd.isClosed_biUnion fun _ _ => isClosed_closure
  let O : X.S.Opens := ⟨Eᶜ,hE.isOpen_compl⟩
  have ho : genericPoint X.S ∈ O := by
    intro h
    obtain ⟨P,hP,hg⟩ := Set.mem_iUnion₂.mp h
    have hp : f P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hg).antisymm (genericPoint_specializes _)).eq
    exact (horizontalRegular he hy ht P hp).not_gt hP
  have : Nonempty O := ⟨⟨_,ho⟩⟩
  have : Nonempty (f ⁻¹ᵁ O) :=
    ⟨⟨genericPoint Y.S,show f (genericPoint Y.S) ∈ O from he.generic.symm ▸ ho⟩⟩
  have hb (P : Prime Y) (hP : P.val ∈ f ⁻¹ᵁ O) : 0 ≤ ord P t := by
    by_contra! hn
    exact hP (Set.mem_iUnion₂.mpr ⟨P,hn,subset_closure (Set.mem_singleton _)⟩)
  obtain ⟨u,hu,-⟩ := regularInCodimensionOne hy _ _ hb
  obtain ⟨s,hs⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hc.2.2.2 O)).surjective u
  refine ⟨X.S.germToFunctionField O s,?_⟩
  exact (fieldRestriction he s).trans (by rw [hs,hu])

end BCHM.NR
end
