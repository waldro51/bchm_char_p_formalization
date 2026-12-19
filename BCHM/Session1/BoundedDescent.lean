module

public import BCHM.Session1.BoundedGraphChange
public import BCHM.Session1.BoundedAdic
public import BCHM.Session1.IntegralChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session1.BoundedHilbert
import BCHM.Session1.BoundedTensor
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import StacksFrontier.RingTheory.IntegrallyClosed.FaithfullyFlatDescent
import StacksFrontier.RingTheory.IntegrallyClosed.Defs
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import BCHM.Session1.Restriction
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Nakayama
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The two field maps of the diagonal tensor at a given point. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange
open GrowthBound
variable {k A : Type u} [Field k] [CommRing A] {X : Variety k} {K : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars

theorem scalar_map (X : Variety k) (x : X.S) :
    letI := stalkScalar X x
    X.S.fromSpecStalk x ≫ X.toSpec =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.S.presheaf.stalk x))) := by
  letI := stalkScalar X x
  rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
    Spec.map (Scheme.ΓSpecIso (.of k)).inv by
      rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
  rfl

theorem fields (C : Diagonal K r) (y : C.Y.S) (α : X.F →+* C.Y.S.presheaf.stalk y)
    (h : C.Y.S.fromSpecStalk y ≫ C.π =
      Spec.map (CommRingCat.ofHom α) ≫ X.S.fromSpecStalk (genericPoint X.S)) :
    C.Y.S.fromSpecStalk (genericPoint C.Y.S) ≫ C.π =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (C.Y.S.presheaf.stalk y) C.Y.S.functionField).comp α)) ≫
          X.S.fromSpecStalk (genericPoint X.S) := by
  rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes y),
    Category.assoc,h,← Spec.map_comp_assoc]
  rfl

set_option maxHeartbeats 800000 in
theorem flat_over_tensor (C : Diagonal K r) (y : C.Y.S) (p : A →+* C.Y.S.presheaf.stalk y)
    (l j : X.F →+* A) (t : X.F ⊗[k] X.F →+* A)
    (hp : ∀ x y, t (x ⊗ₜ[k] y) = l x * j y)
    (hf : ∀ a : A, ∃ z s, IsUnit (t s) ∧ a * t s = t z)
    (h : C.Y.S.fromSpecStalk y ≫ C.π =
      Spec.map (CommRingCat.ofHom (p.comp l)) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (h' : C.Y.S.fromSpecStalk y ≫ C.Y.toSpec =
      Spec.map (CommRingCat.ofHom (p.comp j))) : p.Flat := by
  refine flat (AlgHom.id k X.F) C l j t hp hf y p h ?_
  rw [show CommRingCat.ofHom (AlgHom.id k X.F).toRingHom = 𝟙 (CommRingCat.of X.F) from rfl]
  rw [Spec.map_id,Category.comp_id,h']

theorem ambient (C : Diagonal K r) (y : C.Y.S)
    (α β : X.F →+* C.Y.S.presheaf.stalk y)
    (h : C.Y.S.fromSpecStalk y ≫ C.π =
      Spec.map (CommRingCat.ofHom α) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (h' : C.Y.S.fromSpecStalk y ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom β))
    (hc : ∀ c, α (algebraMap k X.F c) = β (algebraMap k X.F c)) [IsAlgClosed k] :
    ∃ θ : (X.F ⊗[k] X.F) →+* C.Y.S.presheaf.stalk y, Function.Injective θ ∧
      ∀ a b, θ (a ⊗ₜ[k] b) = β a * α b := by
  obtain ⟨θ,hθ⟩ := tensor_hom k β α (fun c => (hc c).symm)
  let T := X.F ⊗[k] X.F
  let i := (Algebra.TensorProduct.includeRight : X.F →ₐ[k] T).toRingHom
  let j := algebraMap X.F T
  let e := Algebra.TensorProduct.comm k X.F X.F
  have hi : θ.comp i = α := by ext a; simp [i,hθ]
  have hj : θ.comp j = β := by ext a; simp [j,T,hθ]
  have hf : θ.Flat := flat_over_tensor C y θ i j e.toRingEquiv.toRingHom
    (fun x y => by simp [i,j,e,T,Algebra.TensorProduct.tmul_mul_tmul])
    (fun a => ⟨e.symm a,1,by simp,by simp⟩) (by rw [hi]; exact h) (by rw [hj]; exact h')
  have := tensorDomain k X.F X.F
  exact ⟨θ,injective θ hf,hθ⟩

end BCHM.Bounded.GraphChange
end
end

/-! A Gauss valuation computation over arbitrary extensions of algebraically
closed constants. Normalize by a least-order coefficient, and use that the
tensor of the extending field and the residue field is reduced. -/
@[expose] public section
noncomputable section
open Algebra IsLocalRing AlgebraicGeometry
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange
open GrowthBound

variable {k F E A ι : Type u} [Field k] [Field E] [Algebra k E]
  [Field F] [Algebra k F] [CommRing A] [Algebra k A]

private lemma scalar_right (B : Module.Basis ι k F) (x : F ⊗[k] E) (c : E) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft B (x*((1:F) ⊗ₜ[k] c)) i =
      TensorProduct.equivFinsuppOfBasisLeft B x i * c := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [smul_mul_assoc]
  | add x y hx hy => rw [add_mul,map_add,map_add,Finsupp.add_apply,Finsupp.add_apply,hx,hy,add_mul]

private theorem primitive [IsAlgClosed k] [IsLocalRing A] (B : Module.Basis ι k F)
    (x : F ⊗[k] A) (i : ι) (hi : TensorProduct.equivFinsuppOfBasisLeft B x i = 1) (n : ℕ) :
    ∃ j, IsUnit (TensorProduct.equivFinsuppOfBasisLeft B (x^n) j) := by
  let Q := A ⧸ maximalIdeal A
  letI : Field Q := Ideal.Quotient.field _
  let ρ : A →ₐ[k] Q := Ideal.Quotient.mkₐ k _
  let φ := Algebra.TensorProduct.map (AlgHom.id k F) ρ
  have := tensorDomain k F Q
  have hx : φ x ≠ 0 := by
    intro he
    have h := tensor_coord_left B ρ x i
    unfold φ at he
    rw [he,map_zero,Finsupp.zero_apply,hi,map_one] at h
    exact zero_ne_one h
  by_contra! he
  apply pow_ne_zero n hx
  rw [← map_pow]
  apply (TensorProduct.equivFinsuppOfBasisLeft B).injective
  apply Finsupp.ext
  intro j
  unfold φ
  rw [tensor_coord_left,map_zero,Finsupp.zero_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nonunits_iff.mpr (he j))

private lemma scalar_factor [IsAlgClosed k] [IsLocalRing A] (B : Module.Basis ι k F)
    (ρ : A →ₐ[k] E) (x : F ⊗[k] A) (i : ι)
    (hi : TensorProduct.equivFinsuppOfBasisLeft B x i = 1) (n : ℕ) (c : E)
    (h : ∀ j, TensorProduct.equivFinsuppOfBasisLeft B
      ((Algebra.TensorProduct.map (AlgHom.id k F) ρ x)^n*((1:F) ⊗ₜ[k] c)) j ∈ Set.range ρ) :
    c ∈ Set.range ρ := by
  obtain ⟨j,hj⟩ := primitive B x i hi n
  obtain ⟨u,hu⟩ := hj.exists_left_inv
  specialize h j
  rw [scalar_right,← map_pow,tensor_coord_left] at h
  obtain ⟨v,hv⟩ := h
  exact ⟨u*v,by rw [map_mul,hv,← mul_assoc,← map_mul,hu,map_one,one_mul]⟩

variable {X : Variety k}
attribute [local instance] Variety.scalars

theorem coefficients [IsAlgClosed k] (hx : IsNormal X.S)
    (B : Module.Basis ι k F) (P : Prime X) (z : F ⊗[k] X.F) (n : ℕ) (t : X.F)
    (ht : t ≠ 0)
    (h : ∀ j, TensorProduct.equivFinsuppOfBasisLeft B (z^n*((1:F) ⊗ₜ[k] t)) j ∈
      Set.range (algebraMap (X.S.presheaf.stalk P.val) X.S.functionField))
    (i : ι) (hi : TensorProduct.equivFinsuppOfBasisLeft B z i ≠ 0) :
    0 ≤ (n:ℤ)*ord P (TensorProduct.equivFinsuppOfBasisLeft B z i) + ord P t := by
  have := primeStalkDVR hx P
  let R := X.S.presheaf.stalk P.val
  letI := stalkScalar X P.val
  let ρ := stalkInclusion X P.val
  let v := TensorProduct.equivFinsuppOfBasisLeft B z
  obtain ⟨a,ha,hmin⟩ := v.support.exists_min_image (fun j => ord P (v j))
    ⟨i,Finsupp.mem_support_iff.mpr hi⟩
  let c := v a
  have hc : c ≠ 0 := Finsupp.mem_support_iff.mp ha
  have hdiv (j : ι) : ∃ u : R, ρ u = v j / c := by
    by_cases hj : v j = 0
    · exact ⟨0,by rw [hj,map_zero,zero_div]⟩
    apply (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr
    rw [Scheme.ord_div _ hj hc]
    exact sub_nonneg.mpr (hmin j (Finsupp.mem_support_iff.mpr hj))
  choose u hu using hdiv
  let w := ∑ j ∈ v.support, B j ⊗ₜ[k] u j
  let φ := Algebra.TensorProduct.map (AlgHom.id k F) ρ
  have hw : φ w * ((1:F) ⊗ₜ[k] c) = z := by
    have he := (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply z
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at he
    unfold w
    rw [map_sum,Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) he
    simp [φ,hu,div_mul_cancel₀ _ hc,v]
  have ha' : TensorProduct.equivFinsuppOfBasisLeft B w a = 1 := by
    have he := congrArg (fun x => TensorProduct.equivFinsuppOfBasisLeft B x a) hw
    change TensorProduct.equivFinsuppOfBasisLeft B _ a = c at he
    unfold φ at he
    rw [scalar_right,tensor_coord_left] at he
    apply (show Function.Injective ρ from FaithfulSMul.algebraMap_injective _ _)
    rw [map_one]
    exact mul_right_cancel₀ hc (he.trans (one_mul c).symm)
  have ht' : c^n*t ∈ Set.range ρ := by
    refine scalar_factor B ρ w a ha' n _ ?_
    intro j
    specialize h j
    rw [← hw,mul_pow,Algebra.TensorProduct.tmul_pow,one_pow,mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul,one_mul] at h
    exact h
  have hpos := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) (c^n*t)).mp ht'
  rw [Scheme.ord_mul (pow_ne_zero _ hc) ht,Scheme.ord_pow] at hpos
  exact hpos.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (hmin i (Finsupp.mem_support_iff.mpr hi)) (Int.natCast_nonneg _)) _)

end BCHM.Bounded.GraphChange
end
end

/-! Descent of normality and of regular functions on a pulled-back affine
chart of the constant field extension. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange
open GrowthBound

private theorem pushout_mem {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {i : B ⟶ D} {j : C ⟶ D} (h : IsPushout f g i j)
    {E : Type u} [CommRing E] (r : D →+* E) (T : Subring E)
    (hl : ∀ x, r (i x) ∈ T) (hr : ∀ y, r (j y) ∈ T) (z : D) : r z ∈ T := by
  let l := CommRingCat.ofHom ((r.comp i.hom).codRestrict T hl)
  let m := CommRingCat.ofHom ((r.comp j.hom).codRestrict T hr)
  let s := CommRingCat.ofHom T.subtype
  have hs : f ≫ l = g ≫ m := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact congrArg r (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) x)
  let t := h.desc l m hs
  have he : t ≫ s = CommRingCat.ofHom r := by
    apply h.hom_ext
    · rw [← Category.assoc,show i ≫ t = l from h.inl_desc _ _ _]
      rfl
    · rw [← Category.assoc,show j ≫ t = m from h.inr_desc _ _ _]
      rfl
  have hz : (t z).val = r z := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) z
  rw [← hz]
  exact (t z).property

variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars

theorem surjective (C : Diagonal K r) : Surjective C.π := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap k X.F))
  have : Surjective f := ⟨fun x => ⟨Classical.arbitrary _,Subsingleton.elim
    (α := PrimeSpectrum k) _ _⟩⟩
  exact MorphismProperty.of_isPullback C.base.flip (inferInstance : Surjective f)

theorem normal (C : Diagonal K r) : IsNormal X.S := by
  have hn := C.normal
  have hs := surjective C
  have hf : Flat C.π := MorphismProperty.of_isPullback C.base.flip
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom (algebraMap k X.F))))
  refine ⟨fun x => inferInstance,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := hs.surj x
  letI : Algebra (X.S.presheaf.stalk (C.π y)) (C.Y.S.presheaf.stalk y) :=
    (C.π.stalkMap y).hom.toAlgebra
  have : Module.FaithfullyFlat (X.S.presheaf.stalk (C.π y)) (C.Y.S.presheaf.stalk y) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap C.π y) (C.π.toLRSHom.prop y)
  have : IsIntegrallyClosed (C.Y.S.presheaf.stalk y) := hn.2 y
  exact IsNormalRing.isIntegrallyClosed
    (isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat
      (IsNormalRing.of_isIntegrallyClosed (C.Y.S.presheaf.stalk y)))

theorem regular (C : Diagonal K r) (τ : X.F →+* C.Y.F)
    (hτ : C.Y.S.fromSpecStalk (genericPoint C.Y.S) ≫ C.π =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (x : X.S) (U : X.S.Opens) (hu : IsAffineOpen U) (hx : x ∈ U)
    (T : Subring C.Y.F) (hc : ∀ c, algebraMap X.F C.Y.F c ∈ T)
    (ht : ∀ a : X.S.presheaf.stalk x, τ (algebraMap _ X.S.functionField a) ∈ T)
    (z : C.Y.F) (hz : ∀ P : Prime C.Y, C.π P.val ∈ U → 0 ≤ ord P z) : z ∈ T := by
  obtain ⟨y,hy⟩ := (surjective C).surj x
  let V := C.π ⁻¹ᵁ U
  have hym : y ∈ V := show C.π y ∈ U by rwa [hy]
  have : Nonempty V := ⟨⟨y,hym⟩⟩
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  obtain ⟨s,rfl,_⟩ := regularInCodimensionOne C.normal V z hz
  let f := Spec.map (CommRingCat.ofHom (algebraMap k X.F))
  have h : V = C.π ⁻¹ᵁ U ⊓ C.Y.toSpec ⁻¹ᵁ ⊤ := by simp [V]
  have hp := isPushout_appLE_of_isPullback C.base (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  refine pushout_mem hp (C.Y.S.germToFunctionField V).hom T ?_ ?_ s
  · intro b
    change C.Y.S.germToFunctionField V (C.π.appLE U (C.π ⁻¹ᵁ U) le_rfl b) ∈ T
    erw [Scheme.Hom.appLE_eq_app,← C.Y.S.algebraMap_germ_eq_germToFunctionField hym,
      ← C.π.germ_stalkMap_apply U y hym,Session1.compatible_stalk hτ,
      X.S.algebraMap_germ_eq_germToFunctionField]
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hx]
    exact ht _
  · intro b
    let e := Scheme.ΓSpecIso (.of X.F)
    obtain ⟨a,rfl⟩ : ∃ a, e.inv a = b := ⟨e.hom b,by simp⟩
    change C.Y.S.germToFunctionField V
      (C.Y.toSpec.appLE ⊤ V (h.le.trans inf_le_right) (e.inv a)) ∈ T
    rw [← C.Y.S.algebraMap_germ_eq_germToFunctionField hym,Scheme.Hom.appLE,
      CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]
    exact (show algebraMap _ C.Y.S.functionField
      (C.Y.S.presheaf.germ ⊤ y trivial (C.Y.toSpec.appTop (e.inv a))) ∈ T by
        erw [C.Y.S.algebraMap_germ_eq_germToFunctionField]
        exact hc a)

end BCHM.Bounded.GraphChange
end
end

/-! Sections on the scalar extension have section coefficients. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange
open GrowthBound

variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars

private theorem over_open (C : Diagonal K r) :
    ∃ U : X.S.Opens, IsAffineOpen U ∧ genericPoint X.S ∈ U ∧
      ∀ P : Prime C.Y, C.π P.val ∈ U → C.L P = 0 := by
  let V := ⋃ P ∈ C.L.support, closure ({C.π P.val} : Set X.S)
  have hc : IsClosed V := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hg : genericPoint X.S ∉ V := by
    intro h
    obtain ⟨P,hP,hg⟩ := Set.mem_iUnion₂.mp h
    have he := ((specializes_iff_mem_closure.mpr hg).antisymm (genericPoint_specializes _)).eq
    obtain ⟨U,hU,_,h⟩ := genericFrame C P.val he 1
    exact Finsupp.mem_support_iff.mp hP (by simpa [ord] using h P hU)
  obtain ⟨U,hu,hg',hle⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨Vᶜ,hc.isOpen_compl⟩) (x := genericPoint X.S) hg
  refine ⟨U,hu,hg',fun P hP => Finsupp.notMem_support_iff.mp fun h => ?_⟩
  exact hle hP (Set.mem_iUnion₂.mpr ⟨P,h,subset_closure rfl⟩)

theorem pull_eq (C : Diagonal K r) (τ : X.F →+* C.Y.F)
    (hτ : C.Y.S.fromSpecStalk (genericPoint C.Y.S) ≫ C.π =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (n : ℕ) (Q : Prime C.Y) (w : X.F) (hw : LocalEquation (n • r • (-K)) (C.π Q.val) w)
    (h : ∃ (t : X.F) (s : C.Y.F), LocalEquation (n • r • (-K)) (C.π Q.val) t ∧
      (∃ z : X.S.presheaf.stalk (C.π (genericPoint C.Y.S)),
        algebraMap _ X.S.functionField z = t ∧ C.π.stalkMap (genericPoint C.Y.S) z = s) ∧
      s ≠ 0 ∧ (n • C.L) Q = (ord Q s : ℝ)) :
    (n • C.L) Q = (ord Q (τ w) : ℝ) := by
  obtain ⟨t,s,ht,⟨z,rfl,rfl⟩,hs,hQ⟩ := h
  have e := Session1.compatible_stalk hτ (genericPoint C.Y.S) z
  change C.Y.S.presheaf.stalkSpecializes (show genericPoint C.Y.S ⤳ genericPoint C.Y.S from
    specializes_refl _) (C.π.stalkMap (genericPoint C.Y.S) z) = _ at e
  rw [C.Y.S.presheaf.stalkSpecializes_refl] at e
  obtain ⟨u,hu,he⟩ := Session1.ratio_unit (normal C) hw ht
  have ho := Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (C.π.stalkMap Q.val).hom)
  change Scheme.ord (algebraMap _ C.Y.S.functionField (C.π.stalkMap Q.val u)) Q.val = 0 at ho
  have hw' : τ w ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr (by obtain ⟨_,_,h,_⟩ := hw; exact h)
  erw [Session1.compatible_stalk hτ,he,map_div₀,← e,Scheme.ord_div _ hw' hs,sub_eq_zero] at ho
  rw [hQ,ord,← ho]
  rfl

theorem full_sections [IsAlgClosed k] (C : Diagonal K r) (τ : X.F →+* C.Y.F)
    (hτ : C.Y.S.fromSpecStalk (genericPoint C.Y.S) ≫ C.π =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (φ : (X.F ⊗[k] X.F) →+* C.Y.F)
    (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap X.F C.Y.F a * τ b)
    (hi : Function.Injective φ) (m : ℕ) (z : C.Y.F) (hz : z ∈ complete C.L m) (hz₀ : z ≠ 0) :
    ∃ (s : Finset X.F) (b : X.F → X.F), (∀ a ∈ s, b a ∈ complete (-K) (m*r)) ∧
      z = ∑ a ∈ s, algebraMap X.F C.Y.F a * τ (b a) := by
  obtain ⟨U,hU,hg,h₀⟩ := over_open C
  have hr : z ∈ φ.range := by
    refine regular C τ hτ _ U hU hg _ ?_ ?_ z ?_
    · intro a
      exact ⟨a ⊗ₜ[k] (1:X.F),by rw [hpure,map_one,mul_one]⟩
    · intro a
      refine ⟨(1:X.F) ⊗ₜ[k] a,?_⟩
      rw [hpure,map_one,one_mul]
      change τ a = τ (X.S.presheaf.stalkSpecializes
        (show genericPoint X.S ⤳ genericPoint X.S from specializes_refl _) a)
      rw [X.S.presheaf.stalkSpecializes_refl]; rfl
    · intro P hP
      have ho := (unroundedSectionTest _ _ _ _ hz₀).mp hz P trivial
      rw [h₀ P hP,mul_zero,add_zero] at ho
      exact_mod_cast ho
  obtain ⟨x,rfl⟩ := hr
  let B := Module.Free.chooseBasis k X.F
  let v := TensorProduct.equivFinsuppOfBasisLeft B x
  let b := fun a : X.F => v (Function.invFun B a)
  refine ⟨v.support.image B,b,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp ha
    unfold b
    rw [Function.leftInverse_invFun B.injective]
    have hv := Finsupp.mem_support_iff.mp hi'
    refine (unroundedSectionTest _ _ _ _ hv).mpr fun P _ => ?_
    obtain ⟨n,hn,_,hc,hQ⟩ := C.pull
    obtain ⟨V,t,hPV,ht,hP⟩ := hc P.val
    obtain ⟨W,hW,hPW,hle⟩ := exists_isAffineOpen_mem_and_subset hPV
    letI := stalkScalar X P.val
    let ρ := stalkInclusion X P.val
    let ψ := Algebra.TensorProduct.map (AlgHom.id k X.F) ρ
    let T := (φ.comp ψ.toRingHom).range
    have hτt : τ t ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr ht
    have hreg : (φ x)^n*(τ t)^m ∈ T := by
      refine regular C τ hτ _ W hW hPW T ?_ ?_ _ ?_
      · intro a
        exact ⟨a ⊗ₜ[k] (1:X.S.presheaf.stalk P.val),by simp [ψ,hpure]⟩
      · intro a
        exact ⟨(1:X.F) ⊗ₜ[k] a,by simp [ψ,ρ,stalkInclusion,hpure]⟩
      · intro Q hq
        have he := pull_eq C τ hτ n Q t ⟨V,hle hq,ht,hP⟩ (hQ Q)
        have ho := (unroundedSectionTest _ _ _ _ hz₀).mp hz Q trivial
        rw [Finsupp.smul_apply,nsmul_eq_mul] at he
        unfold ord at *
        rw [Scheme.ord_mul (pow_ne_zero _ hz₀) (pow_ne_zero _ hτt),Scheme.ord_pow,Scheme.ord_pow]
        have : 0 ≤ (n:ℝ)*Scheme.ord (φ x) Q.val + m*(Scheme.ord (τ t) Q.val : ℝ) := by
          rw [← he]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ho]
        exact_mod_cast this
    obtain ⟨u,hu⟩ := hreg
    have ht' : ψ u = x^n*((1:X.F) ⊗ₜ[k] (t^m)) := by
      apply hi
      rw [map_mul,map_pow,hpure,map_one,one_mul,map_pow]
      exact hu
    have hcoef := coefficients (normal C) B P x n (t^m) (pow_ne_zero _ ht)
      (fun j => ⟨TensorProduct.equivFinsuppOfBasisLeft B u j,by rw [← ht']; exact
        (tensor_coord_left B ρ u j).symm⟩) i hv
    have he := hP P hPV
    rw [Finsupp.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,nsmul_eq_mul] at he
    unfold ord at *
    rw [Scheme.ord_pow] at hcoef
    have hcoef' : 0 ≤ (n:ℝ)*Scheme.ord (v i) P.val + m*(Scheme.ord t P.val : ℝ) := by
      exact_mod_cast hcoef
    rw [← he] at hcoef'
    apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
    rw [Nat.cast_mul]
    linarith only [hcoef']
  · rw [Finset.sum_image B.injective.injOn]
    have he := (TensorProduct.equivFinsuppOfBasisLeft B).symm_apply_apply x
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at he
    have hb (j) := Function.leftInverse_invFun B.injective j
    simpa [Finsupp.sum,b,v,hpure,hb] using
      (congrArg φ he).symm

end BCHM.Bounded.GraphChange
end
end

/-! The closed graph bounds the nilpotence of the maximal ideal on any
local scheme mapping through its generic point. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.GraphChange

theorem length_bound {R : Type u} [CommRing R] [IsLocalRing R]
    {D : ℕ} (h : Module.length R R ≤ D) : maximalIdeal R ^ D = ⊥ := by
  let I := maximalIdeal R
  have hf := Module.length_ne_top_iff.mp (lt_top_iff_ne_top.mp
    (h.trans_lt (WithTop.coe_lt_top D)))
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
  by_contra he
  have hge (i : ℕ) (hi : i ≤ D) : (i : ℕ∞) ≤ Order.coheight (I^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ht : I^(i+1) < I^i := by
        refine lt_of_le_not_ge (Ideal.pow_le_pow_right (Nat.le_succ _)) fun h' => ?_
        rw [pow_succ'] at h'
        have hz := Submodule.eq_bot_of_le_smul_of_le_jacobson I (I^i)
          (IsNoetherian.noetherian _) h' (by rw [ringJacobson_eq_maximalIdeal])
        exact he (bot_unique ((Ideal.pow_le_pow_right (Nat.le_of_succ_le hi)).trans hz.le))
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hi)) 1).trans (Order.coheight_add_one_le ht)
  have hlt : (⊥ : Ideal R) < I^D := bot_lt_iff_ne_bot.mpr he
  rw [Module.length_eq_coheight] at h
  have h' := (add_le_add_left (hge D le_rfl) 1).trans ((Order.coheight_add_one_le hlt).trans h)
  exact (Nat.not_succ_le_self D) (by exact_mod_cast h')

theorem from_local {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (f : Spec R ⟶ X) (x : X) (h : f (closedPoint R) = x) :
    ∃ u : X.presheaf.stalk x ⟶ R, Spec.map u ≫ X.fromSpecStalk x = f := by
  subst x
  exact ⟨Scheme.stalkClosedPointTo f,Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩

theorem from_generic {X : Scheme.{u}} [IsIntegral X] {R : CommRingCat.{u}} [IsLocalRing R]
    (f : Spec R ⟶ X) (h : f (closedPoint R) = genericPoint X) :
    ∃ u : X.functionField →+* R, Spec.map (CommRingCat.ofHom u) ≫
      X.fromSpecStalk (genericPoint X) = f := by
  obtain ⟨u,hu⟩ := from_local f _ h
  exact ⟨u.hom,hu⟩

theorem graph_length {X T : Scheme.{u}} (i : T ⟶ X) (hinj : Function.Injective i)
    (z : T) (D : ℕ) (hd : Module.length (T.presheaf.stalk z) (T.presheaf.stalk z) ≤ D)
    (I : Ideal (X.presheaf.stalk (i z))) (hi : I ≤ maximalIdeal _)
    (f : Spec (.of (X.presheaf.stalk (i z) ⧸ I)) ⟶ T)
    (he : f ≫ i = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫
      X.fromSpecStalk (i z)) :
    maximalIdeal _ ^ D ≤ I := by
  have : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hi
  have : Nontrivial (X.presheaf.stalk (i z) ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr this
  let Q := X.presheaf.stalk (i z) ⧸ I
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom q.hom := IsLocalHom.of_surjective q.hom Ideal.Quotient.mk_surjective
  have h : f (closedPoint Q) = z := by
    apply hinj
    erw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,
      Spec_closedPoint,Scheme.fromSpecStalk_closedPoint]
  obtain ⟨u,hu⟩ := from_local f z h
  have hb : i.stalkMap z ≫ u = q := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (i z))).mp
    rw [Spec.map_comp,Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Category.assoc,hu,he]
  have hn : (maximalIdeal _ ^ D).map (i.stalkMap z).hom = ⊥ := by
    rw [Ideal.map_pow]
    have hle : (maximalIdeal _).map (i.stalkMap z).hom ≤ maximalIdeal _ := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
      exact mem_nonunits_iff.mpr (fun hu => mem_nonunits_iff.mp hx (isUnit_of_map_unit _ x hu))
    exact bot_unique ((Ideal.pow_right_mono hle D).trans (length_bound hd).le)
  intro x hx
  have hz : i.stalkMap z x = 0 := by
    have h' := Ideal.mem_map_of_mem (i.stalkMap z).hom hx
    rwa [hn,Ideal.mem_bot] at h'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  rw [← hb,CommRingCat.comp_apply,hz,map_zero]

end BCHM.Bounded.GraphChange
end
end

/-! Localization along the graph at a local specialization. -/
@[expose] public section
noncomputable section
open IsLocalRing
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange
variable {k F L A R U : Type u} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [CommRing A] [CommRing R] [CommRing U]
  [IsLocalRing R] [IsLocalRing U]

theorem extend (l : F →+* A) (u : L →+* A) (t : F ⊗[k] L →+* A) (ρ : A →+* F)
    (h : ∀ x y, t (x ⊗ₜ[k] y) = l x * u y) (ht : Function.Injective t)
    (hu : ∀ s, ρ (t s) ≠ 0 → IsUnit (t s))
    (hf : ∀ a : A, ∃ z s, ρ (t s) ≠ 0 ∧ a * t s = t z)
    (α : F →+* R) (β : L →+* R) (v : R →+* U) [IsLocalHom v] (δ : F →+* U)
    (hc : ∀ c, α (algebraMap k F c) = β (algebraMap k L c))
    (h₁ : ∀ x, v (α x) = δ (ρ (l x))) (h₂ : ∀ y, v (β y) = δ (ρ (u y))) :
    ∃ a : A →+* R, a.comp l = α ∧ a.comp u = β ∧
      ∀ x, a x ∈ maximalIdeal R ↔ ρ x = 0 := by
  obtain ⟨f,hf'⟩ := tensor_hom k α β hc
  have he (z) : v (f z) = δ (ρ (t z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [hf',h,map_mul,map_mul,map_mul,h₁,h₂]
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,map_add,hx,hy]
  let B := F ⊗[k] L
  letI : Algebra B A := t.toAlgebra
  let P := RingHom.ker (ρ.comp t)
  have : P.IsPrime := RingHom.ker_isPrime _
  have : IsLocalization.AtPrime A P := by
    apply (isLocalization_iff P.primeCompl A).mpr
    refine ⟨fun s => hu _ s.property,fun a => ?_,fun {x y} h => ⟨1,by rw [ht h]⟩⟩
    obtain ⟨z,s,hs,hz⟩ := hf a
    exact ⟨⟨z,s,hs⟩,hz⟩
  have hunit (s : P.primeCompl) : IsUnit (f s) := by
    apply isUnit_of_map_unit v
    rw [he]
    exact (isUnit_iff_ne_zero.mpr s.property).map δ
  let a : A →+* R := IsLocalization.lift hunit
  have ha (z) : a (t z) = f z := IsLocalization.lift_eq hunit z
  refine ⟨a,RingHom.ext fun x => ?_,RingHom.ext fun y => ?_,fun x => ?_⟩
  · simpa only [RingHom.comp_apply,hf',h,map_one,mul_one] using ha (x ⊗ₜ[k] (1:L))
  · simpa only [RingHom.comp_apply,hf',h,map_one,one_mul] using ha ((1:F) ⊗ₜ[k] y)
  · obtain ⟨z,s,hs,hz⟩ := hf x
    have he' : v (a x) = δ (ρ x) := by
      apply (((hu s hs).map a).map v).mul_right_cancel
      rw [← map_mul,← map_mul,hz,ha,he,ha,he,← map_mul,← map_mul,hz]
    rw [mem_maximalIdeal,mem_nonunits_iff]
    constructor
    · intro h'
      by_contra h''
      exact h' (isUnit_of_map_unit v _ (he'.symm ▸ (isUnit_iff_ne_zero.mpr h'').map δ))
    · intro h' hv
      exact (hv.map v).ne_zero (by rw [he',h',map_zero])

end BCHM.Bounded.GraphChange
end
end

/-! The descended generic fibre as the base change of the graph. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Bounded.GraphChange
open GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars
variable {L : IntermediateField k X.F}

private theorem above_generic (C : Diagonal K r)
    (S : Variety L) (T : Scheme.{u}) (a : T ⟶ S.S) (i : T ⟶ C.Y.S) (z : T)
    (ht : IsPullback a (i ≫ C.Y.toSpec) S.toSpec (Spec.map (CommRingCat.ofHom L.subtype)))
    (hc : IsClosedImmersion i)
    (him : Set.range i = closure ({i z} : Set C.Y.S)) : a z = genericPoint S.S := by
  let f := Spec.map (CommRingCat.ofHom L.val.toRingHom)
  have : Surjective f := ⟨fun x => ⟨Classical.arbitrary _,Subsingleton.elim
    (α := PrimeSpectrum L) _ _⟩⟩
  have hs : Surjective a := MorphismProperty.of_isPullback ht.flip (inferInstance : Surjective f)
  obtain ⟨w,hw⟩ := hs.surj (genericPoint S.S)
  have hi : i w ∈ closure ({i z} : Set C.Y.S) := by rw [← him]; exact ⟨w,rfl⟩
  have hj : i w ∈ i '' closure ({z} : Set T) := by
    refine closure_minimal ?_ (i.isClosedEmbedding.isClosedMap _ isClosed_closure) hi
    exact Set.singleton_subset_iff.mpr ⟨z,subset_closure rfl,rfl⟩
  obtain ⟨w',hw',hw''⟩ := hj
  have h' := (specializes_iff_mem_closure.mpr hw').map a.continuous
  rw [i.isClosedEmbedding.injective hw'',hw] at h'
  exact (h'.antisymm (genericPoint_specializes _)).eq

theorem maps (C : Diagonal K r)
    (S : Variety L) (π : S.S ⟶ X.S) (e : X.F ≃+* S.F)
    (T : Scheme.{u}) (a : T ⟶ S.S) (i : T ⟶ C.Y.S) (z : T)
    (hπ : S.S.fromSpecStalk (genericPoint S.S) ≫ π =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (he : ∀ x : L, e x.val = algebraMap L S.F x)
    (ht : IsPullback a (i ≫ C.Y.toSpec) S.toSpec (Spec.map (CommRingCat.ofHom L.subtype)))
    (hi : i ≫ C.π = a ≫ π) (hc : IsClosedImmersion i)
    (him : Set.range i = closure ({i z} : Set C.Y.S)) :
    let R := C.Y.S.presheaf.stalk (i z)
    let U := T.presheaf.stalk z
    letI := stalkScalar C.Y (i z)
    let β := algebraMap X.F R
    ∃ (α : X.F →+* R) (δ : X.F →+* U),
      C.Y.S.fromSpecStalk (i z) ≫ C.π = Spec.map (CommRingCat.ofHom α) ≫
        X.S.fromSpecStalk (genericPoint X.S) ∧
      (∀ c, α (algebraMap k X.F c) = β (algebraMap k X.F c)) ∧
      (∀ x, i.stalkMap z (α x) = δ x) ∧
      ∀ x : L, i.stalkMap z (β x.val) = δ x.val := by
  let R := C.Y.S.presheaf.stalk (i z)
  let U := T.presheaf.stalk z
  letI := stalkScalar C.Y (i z)
  let β := algebraMap X.F R
  have hb := scalar_map C.Y (i z)
  have hg := above_generic C S T a i z ht hc him
  obtain ⟨γ,hγ⟩ := from_generic (T.fromSpecStalk z ≫ a)
    (by erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint,hg])
  obtain ⟨α,hα⟩ := from_generic (C.Y.S.fromSpecStalk (i z) ≫ C.π)
    (by erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint,
      ← Scheme.Hom.comp_apply,hi,Scheme.Hom.comp_apply,hg,Session1.generic_image hπ])
  refine ⟨α,γ.comp e.toRingHom,hα.symm,?_,?_,?_⟩
  · have h : CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom α =
        CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom β := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_comp,← generic_map X,← Category.assoc,hα,
        Category.assoc,C.base.w,← Category.assoc,hb,generic_map]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
  · have h : CommRingCat.ofHom α ≫ i.stalkMap z =
        CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom γ := by
      apply Spec.map_injective
      apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
      rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,hα,← hπ,
        ← Category.assoc,← Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,hγ,
        Category.assoc,hi,Category.assoc]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h)
  · have h : CommRingCat.ofHom L.subtype ≫ CommRingCat.ofHom β ≫ i.stalkMap z =
        CommRingCat.ofHom (algebraMap L S.F) ≫ CommRingCat.ofHom γ := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_comp,Spec.map_comp,← generic_map S,
        ← Category.assoc,hγ,← hb,← Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,
        Category.assoc,Category.assoc,Category.assoc,ht.w,Category.assoc]
    intro x
    change i.stalkMap z (β x.val) = γ (e x.val)
    rw [he]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x

theorem through (C : Diagonal K r)
    (S : Variety L) (π : S.S ⟶ X.S) (e : X.F ≃+* S.F)
    (T : Scheme.{u}) (a : T ⟶ S.S) (i : T ⟶ C.Y.S)
    (hπ : S.S.fromSpecStalk (genericPoint S.S) ≫ π =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (he : ∀ x : L, e x.val = algebraMap L S.F x)
    (ht : IsPullback a (i ≫ C.Y.toSpec) S.toSpec (Spec.map (CommRingCat.ofHom L.subtype)))
    (hi : i ≫ C.π = a ≫ π) {Q : Type u} [CommRing Q]
    (v : Spec (.of Q) ⟶ C.Y.S) (α β : X.F →+* Q)
    (hα : v ≫ C.π = Spec.map (CommRingCat.ofHom α) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hβ : v ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom β))
    (hm : ∀ x : L, α x.val = β x.val) :
    ∃ f : Spec (.of Q) ⟶ T, f ≫ i = v := by
  let δ := α.comp e.symm.toRingHom
  let u := Spec.map (CommRingCat.ofHom δ) ≫ S.S.fromSpecStalk (genericPoint S.S)
  have hu : u ≫ S.toSpec = (v ≫ C.Y.toSpec) ≫ Spec.map (CommRingCat.ofHom L.subtype) := by
    unfold u
    rw [Category.assoc,generic_map,hβ,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change α (e.symm (algebraMap L S.F x)) = β x.val
    rw [← he,e.symm_apply_apply,hm]
  refine ⟨ht.lift u (v ≫ C.Y.toSpec) hu,C.base.hom_ext ?_ ?_⟩
  · rw [Category.assoc,hi,← Category.assoc,ht.lift_fst]
    unfold u
    rw [Category.assoc,hπ,← Spec.map_comp_assoc,hα]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change α (e.symm (e x)) = α x
    rw [e.symm_apply_apply]
  · rw [Category.assoc,ht.lift_snd]

end BCHM.Bounded.GraphChange
end
end
