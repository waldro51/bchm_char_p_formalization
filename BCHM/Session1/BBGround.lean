module

public import BCHM.Session1.BBFamily
public import BCHM.Session1.BBTangent
public import BCHM.Session1.IntegralChange
public import BCHM.Session3.ParameterForms
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.QuasiProjective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE
public import StacksFrontier.RingTheory.KrullDimension.BaseChange

/-! Change of the algebraically closed ground field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BB.Line
attribute [local instance] Variety.scalars

theorem largeField (k : Type u) [Field k] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω), IsAlgClosed Ω ∧ Uncountable Ω := by
  let R := MvPolynomial ℝ k
  let K := FractionRing R
  let Ω := AlgebraicClosure K
  letI : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  let ι : ℝ → Ω := fun x => algebraMap K Ω (algebraMap R K (MvPolynomial.X x))
  have hi : Function.Injective ι := (algebraMap K Ω).injective.comp
    ((IsFractionRing.injective R K).comp MvPolynomial.X_injective)
  exact ⟨Ω,inferInstance,inferInstance,inferInstance,hi.uncountable⟩

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {X : Variety k} {Y : Variety Ω}

/-- The scheme obtained by changing constants, together with the induced map on
function fields. -/
structure Extension (X : Variety k) (Y : Variety Ω) [Algebra k Ω] where
  f : Y.S ⟶ X.S
  i : X.F →+* Y.F
  sourceNormal : IsNormal X.S
  normal : IsNormal Y.S
  projective : IsHProjective Y.toSpec
  square : IsPullback f Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
  generic : Compatible f i

theorem extendGround [IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (Ω : Type u) [Field Ω] [Algebra k Ω] : ∃ Y : Variety Ω, Nonempty (Extension X Y) := by
  let q := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let V := pullback X.toSpec q
  let f := pullback.fst X.toSpec q
  let g := pullback.snd X.toSpec q
  have hn : IsNormal V := pullbackNormal hx Ω
  have := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X.S X.toSpec
  have : IrreducibleSpace V := inferInstanceAs (IrreducibleSpace ((pullback X.toSpec q : Scheme)))
  have : IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced _
  have hg : IsProjectiveMorphism g := IsProjectiveMorphism.baseChange hp q
  have : IsProper g := isProper_of_isProjectiveMorphism _ hg
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian g
  let Y : Variety Ω := ⟨V,g,hg.isHQuasiProjective⟩
  have : Surjective q := ⟨fun x => ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩⟩
  have : Surjective f := inferInstanceAs (Surjective (pullback.fst X.toSpec q))
  exact ⟨Y,⟨f,functionFieldMap f,hx,hn,hg,IsPullback.of_hasPullback _ _,
    (functionFieldMap_fromSpecStalk _).symm⟩⟩

namespace Extension
private theorem isField_spec (k : Type u) [Field k] :
    IsField Γ(Spec (CommRingCat.of k),⊤) := by
  let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine ⟨⟨0,1,fun he => zero_ne_one (by simpa using congrArg e he : (0:k) = 1)⟩,
    mul_comm,fun {a} ha => ⟨e.symm ((e a)⁻¹),e.injective ?_⟩⟩
  simp [ha]

private theorem affine_dim (X : Variety k) (U : X.S.Opens) (hU : IsAffineOpen U)
    (hne : (U : Set X.S).Nonempty) :
    topologicalKrullDim X.S = ringKrullDim Γ(X.S,U) := by
  have := X.locallyFiniteType
  rw [topologicalKrullDim_eq_of_isOpen k X.S X.toSpec _ U.isOpen hne]
  exact (IsHomeomorph.topologicalKrullDim_eq _
    hU.isoSpec.hom.homeomorph.isHomeomorph).trans (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

private theorem pushout_dim {A B S T : CommRingCat.{u}} {f : A ⟶ S} {g : A ⟶ B}
    {i : S ⟶ T} {j : B ⟶ T} (h : IsPushout f g i j) (ha : IsField A) (hb : IsField B)
    (hf : f.hom.FiniteType) : ringKrullDim S = ringKrullDim T := by
  letI := ha.toField
  letI := hb.toField
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := i.hom.toAlgebra
  letI := j.hom.toAlgebra
  letI := (f ≫ i).hom.toAlgebra
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w)
  have : Algebra.IsPushout A B S T :=
    (CommRingCat.isPushout_iff_isPushout (R := A) (S := S) (R' := B) (S' := T)).mp h.flip
  have : Algebra.FiniteType A S := hf
  exact Algebra.IsPushout.ringKrullDim_eq A B S T

theorem dimension (C : Extension X Y) : topologicalKrullDim Y.S = topologicalKrullDim X.S := by
  have := X.locallyFiniteType
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show C.f (genericPoint Y.S) ∈ (⊤ : X.S.Opens) from trivial)
  let V := C.f ⁻¹ᵁ U
  have h : V = C.f ⁻¹ᵁ U ⊓ Y.toSpec ⁻¹ᵁ ⊤ := by simp [V]
  have hv := IsAffineOpen.inf_preimage_of_isPullback C.square (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  have hp := isPushout_appLE_of_isPullback C.square (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  rw [affine_dim X U hu ⟨_,hx⟩,affine_dim Y V hv ⟨(genericPoint Y.S),hx⟩]
  exact (pushout_dim hp (isField_spec k) (isField_spec Ω)
    (X.toSpec.finiteType_appLE (isAffineOpen_top _) hu _)).symm

variable (C : Extension X Y)
theorem primeImage (P : Prime Y) :
    C.f P.val = genericPoint X.S ∨ Order.coheight (C.f P.val) = 1 := by
  have : Flat C.f := MorphismProperty.of_isPullback C.square.flip
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
  have hg : C.f (genericPoint Y.S) = genericPoint X.S := Session1.generic_image C.generic
  by_cases he : C.f P.val = genericPoint X.S
  · exact Or.inl he
  right
  have hlt : C.f P.val < genericPoint X.S := by
    have h := genericPoint_specializes (C.f P.val)
    exact ⟨Scheme.le_iff_specializes.mpr h,fun h' =>
      he (h.antisymm (Scheme.le_iff_specializes.mp h')).eq.symm⟩
  refine le_antisymm ?_ (le_trans le_add_self (Order.coheight_add_one_le hlt))
  change Order.coheight _ ≤ ((1 : ℕ) : ℕ∞)
  rw [Order.coheight_le_coe_iff]
  intro y hy
  obtain ⟨z,hz,hze⟩ := Flat.generalizingMap C.f (Scheme.le_iff_specializes.mp hy.le)
  have hqz : P.val < z := by
    refine ⟨Scheme.le_iff_specializes.mpr hz,fun hh => hy.not_ge ?_⟩
    rw [← hze]
    exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hh).map C.f.continuous)
  have hq := Order.coheight_strictAnti hqz
    ((Order.coheight_anti hqz.le).trans_lt (by simp [P.property]))
  rw [P.property] at hq
  have hm : IsMax z := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp hq)
  have hz' : z = genericPoint Y.S := by
    have h := genericPoint_specializes z
    exact (h.antisymm (Scheme.le_iff_specializes.mp (hm (Scheme.le_iff_specializes.mpr h)))).eq.symm
  rw [← hze,hz',hg,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _]
  simp

end Extension
end BCHM.BB.Line
end

/-! Pullback of Weil divisors under extension of algebraically closed fields. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BB.Line.Extension
open Session1
attribute [local instance] Variety.scalars
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {X : Variety k} {Y : Variety Ω}
    (C : Extension X Y) {D : Divisor X}

def weight (P : Prime Y) (D : Divisor X) : ℝ :=
  if h : Order.coheight (C.f P.val) = 1 then
    (ramification_index C.sourceNormal C.normal C.generic P h).choose * D ⟨_,h⟩ else 0

theorem finiteWeights (D : Divisor X) : (Function.support fun P => C.weight P D).Finite := by
  have hclosed : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  let U : X.S.Opens := ⟨(support D)ᶜ,hclosed.isOpen_compl⟩
  have hη : C.f (genericPoint Y.S) ∈ U := by
    rw [generic_image C.generic]
    intro h
    obtain ⟨Q,_,hQ⟩ := Set.mem_iUnion₂.mp h
    have he : Q.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hQ).antisymm (genericPoint_specializes _)).eq
    have hh := Q.property
    rw [he,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hh
    exact zero_ne_one hh
  obtain ⟨S,hS⟩ := awayFinite (O := C.f ⁻¹ᵁ U) hη
  refine S.finite_toSet.subset fun P hp => ?_
  by_contra h
  have hm : C.f P.val ∉ support D := hS P h
  apply hp
  change C.weight P D = 0
  unfold weight
  split
  · rename_i he
    have hz : D ⟨_,he⟩ = 0 := by
      by_contra hne
      exact hm (Set.mem_iUnion₂.mpr ⟨⟨_,he⟩,Finsupp.mem_support_iff.mpr hne,
        subset_closure (Set.mem_singleton _)⟩)
    rw [hz,mul_zero]
  · rfl

def pull (C : Extension X Y) : Divisor X →ₗ[ℝ] Divisor Y where
  toFun D := Finsupp.ofSupportFinite _ (C.finiteWeights D)
  map_add' D G := by
    apply Finsupp.ext
    intro P
    rw [Finsupp.add_apply]
    change C.weight P (D+G) = C.weight P D + C.weight P G
    unfold weight
    split <;> simp [Finsupp.add_apply,mul_add]
  map_smul' c D := by
    apply Finsupp.ext
    intro P
    rw [Finsupp.smul_apply]
    change C.weight P (c • D) = c • C.weight P D
    unfold weight
    split
    · rw [Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
    · rw [smul_zero]

theorem pull_effective (h : 0 ≤ D) : 0 ≤ C.pull D := by
  intro P
  change 0 ≤ C.weight P D
  unfold weight
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (h _)
  · exact le_rfl

theorem pull_rational (h : RationalDiv D) : RationalDiv (C.pull D) := by
  intro P
  change ∃ c : ℚ, C.weight P D = (c : ℝ)
  unfold weight
  split
  · rename_i hd
    obtain ⟨c,hc⟩ := h ⟨_,hd⟩
    exact ⟨(ramification_index C.sourceNormal C.normal C.generic P hd).choose * c,
      by rw [hc,Rat.cast_mul,Rat.cast_natCast]⟩
  · exact ⟨0,Rat.cast_zero.symm⟩

private theorem orderGeneric (P : Prime Y) (hp : C.f P.val = genericPoint X.S)
    (a : X.F) (ha : a ≠ 0) : ord P (C.i a) = 0 := by
  let ι := algebraMap (X.S.presheaf.stalk (C.f P.val)) X.S.functionField
  have hi : Function.Surjective ι := by
    unfold ι
    rw [hp]
    intro x
    exact ⟨x,by
      change X.S.presheaf.stalkSpecializes (specializes_refl (genericPoint X.S)) x = x
      rw [TopCat.Presheaf.stalkSpecializes_refl];rfl⟩
  obtain ⟨u,hu⟩ := hi a
  obtain ⟨v,hv⟩ := hi a⁻¹
  have h : IsUnit u := isUnit_iff_exists_inv.mpr ⟨v,(IsFractionRing.injective _ X.S.functionField)
    (show ι (u*v) = ι 1 by rw [map_mul,hu,hv,mul_inv_cancel₀ ha,map_one])⟩
  have he := C.generic.germ P.val u
  rw [← hu]
  exact (congrArg (ord P) he).trans (Scheme.ord_algebraMap_eq_zero_of_isUnit
    (h.map (C.f.stalkMap P.val).hom))

theorem pull_frames (D : Divisor X) : ExtendedFrames C.f C.i D (C.pull D) := by
  rintro y a ⟨V,hv,ha,he⟩
  refine ⟨C.f ⁻¹ᵁ V,hv,(map_ne_zero_iff _ C.i.injective).mpr ha,fun P hp => ?_⟩
  change C.weight P D = _
  unfold weight
  split
  · rename_i hh
    have hi := (ramification_index C.sourceNormal C.normal C.generic P hh).choose_spec.2 a ha
    rw [he ⟨_,hh⟩ hp,ord,ord,hi,Int.cast_mul,Int.cast_natCast]
  · rename_i hh
    rw [C.orderGeneric _ ((C.primeImage _).resolve_right hh) _ ha,Int.cast_zero]

theorem pull_cartier (h : Cartier D) : Cartier (C.pull D) := by
  apply cartier_of_frames
  intro y
  obtain ⟨a,ha⟩ := frames_of_cartier h (C.f y)
  exact ⟨_,C.pull_frames D y a ha⟩

theorem pull_real (h : RCartier D) : RCartier (C.pull D) := by
  obtain ⟨r,c,A,hA,rfl⟩ := h
  exact ⟨r,c,fun j => C.pull (A j),fun j => C.pull_cartier (hA j),by simp⟩

theorem pull_QCartier (h : QCartier D) : QCartier (C.pull D) := by
  obtain ⟨m,hm,h⟩ := h
  exact ⟨m,hm,by rw [← map_nsmul];exact C.pull_cartier h⟩

end BCHM.BB.Line.Extension
end

/-! Ground-field extension of local differential frames. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.BB.Line.Extension
attribute [local instance] Variety.scalars

theorem pushout_mem {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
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

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {X : Variety k} {Y : Variety Ω}
    (C : Extension X Y) {n : ℕ}

theorem stalkScalarsSpec (X : Variety k) (x : X.S) :
    letI := X.stalkScalars x
    X.S.fromSpecStalk x ≫ X.toSpec =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.S.presheaf.stalk x))) := by
  letI := X.stalkScalars x
  rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
    Spec.map (Scheme.ΓSpecIso (.of k)).inv by
      rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
  rfl

theorem scalarStalk (y : Y.S) :
    letI := X.stalkScalars (C.f y)
    letI := Y.stalkScalars y
    ∀ a, C.f.stalkMap y (algebraMap k (X.S.presheaf.stalk (C.f y)) a) =
      algebraMap Ω (Y.S.presheaf.stalk y) (algebraMap k Ω a) := by
  letI := X.stalkScalars (C.f y)
  letI := Y.stalkScalars y
  have h : Spec.map (CommRingCat.ofHom (algebraMap k (X.S.presheaf.stalk (C.f y))) ≫
      C.f.stalkMap y) = Spec.map (CommRingCat.ofHom (algebraMap k Ω) ≫
      CommRingCat.ofHom (algebraMap Ω (Y.S.presheaf.stalk y))) := by
    rw [Spec.map_comp,Spec.map_comp,← stalkScalarsSpec,← stalkScalarsSpec,
      ← Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,C.square.w,
      Category.assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h))

set_option maxHeartbeats 800000 in
theorem localGeneration (y : Y.S) (S : Subring (Y.S.presheaf.stalk y))
    (hl : ∀ a, C.f.stalkMap y a ∈ S)
    (hr : letI := Y.stalkScalars y
          ∀ c : Ω, algebraMap Ω (Y.S.presheaf.stalk y) c ∈ S)
    (hs : ∀ a b, a ∈ S → IsUnit a → a*b ∈ S → b ∈ S) :
    ∀ a, a ∈ S := by
  letI := Y.stalkScalars y
  obtain ⟨U,hu,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show C.f y ∈ (⊤ : X.S.Opens) from trivial)
  let V := C.f ⁻¹ᵁ U
  have hy : y ∈ V := hx
  have h : V = C.f ⁻¹ᵁ U ⊓ Y.toSpec ⁻¹ᵁ ⊤ := by simp [V]
  have hv := IsAffineOpen.inf_preimage_of_isPullback C.square (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  have hp := isPushout_appLE_of_isPullback C.square (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) h
  have hmem (b : Γ(Y.S,V)) : Y.S.presheaf.germ V y hy b ∈ S := by
    refine pushout_mem hp (Y.S.presheaf.germ V y hy).hom S ?_ ?_ b
    · intro c
      change Y.S.presheaf.germ V y hy (C.f.appLE U (C.f ⁻¹ᵁ U) le_rfl c) ∈ S
      erw [Scheme.Hom.appLE_eq_app,← C.f.germ_stalkMap_apply U y hx]
      exact hl _
    · intro c
      let e := Scheme.ΓSpecIso (.of Ω)
      obtain ⟨d,rfl⟩ : ∃ a, e.inv a = c := ⟨e.hom c,by simp⟩
      change Y.S.presheaf.germ V y hy
        (Y.toSpec.appLE ⊤ V (h.le.trans inf_le_right) (e.inv d)) ∈ S
      rw [Scheme.Hom.appLE,CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]
      exact hr d
  let p : V := ⟨y,hy⟩
  let M := (hv.primeIdealOf p).asIdeal.primeCompl
  let A := Y.S.presheaf.stalk p.val
  letI : Algebra Γ(Y.S,V) A := Y.S.presheaf.algebra_section_stalk p
  have : IsLocalization M A := hv.isLocalization_stalk p
  intro a
  obtain ⟨⟨b,s⟩,he⟩ := IsLocalization.surj M (show A from a)
  change a * algebraMap Γ(Y.S,V) A s.val = algebraMap Γ(Y.S,V) A b at he
  apply hs _ a (hmem s.val) (IsLocalization.map_units A s)
  change algebraMap Γ(Y.S,V) A s.val * a ∈ S
  rw [mul_comm,he]
  exact hmem b

private theorem derivativeSpan {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra Ω B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [IsScalarTower k Ω B]
    (s : Fin n → A) (h : Submodule.span A (Set.range fun i => D k A (s i)) = ⊤)
    (hg : ∀ S : Subring B, (∀ a, algebraMap A B a ∈ S) → (∀ c : Ω, algebraMap Ω B c ∈ S) →
      (∀ a b, a ∈ S → IsUnit a → a*b ∈ S → b ∈ S) → ∀ a, a ∈ S) :
    Submodule.span B (Set.range fun i => D Ω B (algebraMap A B (s i))) = ⊤ := by
  let M := Submodule.span B (Set.range fun i => D Ω B (algebraMap A B (s i)))
  let S : Subring B :=
    { carrier := {a | D Ω B a ∈ M}
      zero_mem' := by change D Ω B 0 ∈ M; simp
      one_mem' := by change D Ω B 1 ∈ M; simp
      add_mem' := by intro a b ha hb;change D Ω B (a+b) ∈ M;rw [map_add];exact M.add_mem ha hb
      neg_mem' := by intro a ha;change D Ω B (-a) ∈ M;rw [map_neg];exact M.neg_mem ha
      mul_mem' := by
        intro a b ha hb
        change D Ω B (a*b) ∈ M
        rw [Derivation.leibniz]
        exact M.add_mem (M.smul_mem _ hb) (M.smul_mem _ ha) }
  have hl (a) : algebraMap A B a ∈ S := by
    change D Ω B _ ∈ M
    rw [← map_D (R := k)]
    have hx : D k A a ∈ Submodule.span A (Set.range fun i => D k A (s i)) := by rw [h];trivial
    generalize D k A a = z at hx ⊢
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      rw [map_D]
      exact Submodule.subset_span ⟨j,rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add];exact M.add_mem ha hb
    | smul c a _ ha => rw [map_smul,← IsScalarTower.algebraMap_smul B];exact M.smul_mem _ ha
  have hr (c : Ω) : algebraMap Ω B c ∈ S := by
    change D Ω B _ ∈ M
    simp
  have hs (a b) (ha : a ∈ S) (hu : IsUnit a) (hb : a*b ∈ S) : b ∈ S := by
    change D Ω B (a*b) ∈ M at hb
    rw [Derivation.leibniz] at hb
    have hx : a • D Ω B b ∈ M := (M.add_mem_iff_left (M.smul_mem b ha)).mp hb
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
    change D Ω B b ∈ M
    simpa [smul_smul,mul_comm t a,ht] using M.smul_mem t hx
  apply top_unique
  rw [← span_range_derivation Ω B,Submodule.span_le]
  rintro _ ⟨a,rfl⟩
  exact hg S hl hr hs a

theorem spanning (y : Y.S) (s : Fin n → X.S.presheaf.stalk (C.f y))
    (h : letI := X.stalkScalars (C.f y)
         Submodule.span (X.S.presheaf.stalk (C.f y)) (Set.range fun i => D k _ (s i)) = ⊤) :
    letI := Y.stalkScalars y
    Submodule.span (Y.S.presheaf.stalk y)
      (Set.range fun i => D Ω _ (C.f.stalkMap y (s i))) = ⊤ := by
  let A := X.S.presheaf.stalk (C.f y)
  let B := Y.S.presheaf.stalk y
  letI := X.stalkScalars (C.f y)
  letI := Y.stalkScalars y
  letI : Algebra A B := (C.f.stalkMap y).hom.toAlgebra
  letI : Algebra k B := ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (C.scalarStalk y c).symm
  have : IsScalarTower k Ω B := IsScalarTower.of_algebraMap_eq' rfl
  exact derivativeSpan (Ω := Ω) (k := k) (A := A) (B := B) s h (C.localGeneration y)

end BCHM.BB.Line.Extension
end

/-! Compatibility of the normalized canonical lattice with scalar extension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open scoped Classical
universe u
namespace BCHM.BB.Line.Extension
attribute [local instance] Variety.scalars
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    {X : Variety k} {Y : Variety Ω} (C : Extension X Y) {n : ℕ}

theorem scalars (c : k) : C.i (algebraMap k X.F c) =
    algebraMap Ω Y.F (algebraMap k Ω c) := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k X.F) ≫ CommRingCat.ofHom C.i) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω) ≫ CommRingCat.ofHom (algebraMap Ω Y.F)) := by
    rw [Spec.map_comp,Spec.map_comp,← genericScalars,← genericScalars,← Category.assoc,
      ← show Y.S.fromSpecStalk (genericPoint Y.S) ≫ C.f = _ from C.generic,Category.assoc,
      C.square.w,Category.assoc]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) c

theorem transport (n : ℕ) :
    ∃ g : (⋀[X.F]^n (KaehlerDifferential k X.F)) → (⋀[Y.F]^n (KaehlerDifferential Ω Y.F)),
      (∀ (x : X.F) v, g (x • v) = C.i x • g v) ∧
      (∀ t : Fin n → X.F,
        g (exteriorPower.ιMulti X.F n fun i => D k X.F (t i)) =
          exteriorPower.ιMulti Y.F n fun i => D Ω Y.F (C.i (t i))) := by
  letI : Algebra X.F Y.F := C.i.toAlgebra
  letI : Algebra k Y.F := ((algebraMap Ω Y.F).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k X.F Y.F := IsScalarTower.of_algebraMap_eq fun c => (C.scalars c).symm
  have : IsScalarTower k Ω Y.F := IsScalarTower.of_algebraMap_eq' rfl
  letI : Module X.F (⋀[Y.F]^n (KaehlerDifferential Ω Y.F)) :=
    Module.compHom (⋀[Y.F]^n (KaehlerDifferential Ω Y.F)) (algebraMap X.F Y.F)
  let w' := exteriorPower.ιMulti Y.F n (M := KaehlerDifferential Ω Y.F)
  let w : KaehlerDifferential Ω Y.F [⋀^Fin n]→ₗ[X.F] (⋀[Y.F]^n (KaehlerDifferential Ω Y.F)) :=
    { toFun := w'
      map_update_add' := w'.toMultilinearMap.map_update_add
      map_update_smul' := fun m i c x => by
        rw [← IsScalarTower.algebraMap_smul Y.F c x]
        exact w'.map_update_smul m i (algebraMap X.F Y.F c) x
      map_eq_zero_of_eq' := w'.map_eq_zero_of_eq' }
  let a := w.compLinearMap (KaehlerDifferential.map k Ω X.F Y.F)
  refine ⟨exteriorPower.alternatingMapLinearEquiv a,fun x v => ?_,fun t => ?_⟩
  · exact map_smul _ x v
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp only [a,AlternatingMap.compLinearMap_apply,KaehlerDifferential.map_D]
  rfl

variable [IsAlgClosed k] [IsAlgClosed Ω]

set_option maxHeartbeats 1200000 in
theorem pull_canonical {K : Divisor X} (hK : IsCanonical K) : IsCanonical (C.pull K) := by
  obtain ⟨n,hd,ω,hω,h⟩ := hK
  obtain ⟨g,hg,hg'⟩ := C.transport n
  have hy : topologicalKrullDim Y.S = n := C.dimension.trans hd
  have frame (y : Y.S) (hr : IsRegularLocalRing (X.S.presheaf.stalk (C.f y))) :
      letI := Y.stalkScalars y
      ∃ (s : Fin n → Y.S.presheaf.stalk y) (a : Y.F),
        Submodule.span (Y.S.presheaf.stalk y) (Set.range fun j => D Ω _ (s j)) = ⊤ ∧
        a ≠ 0 ∧ LocalEquation (C.pull K) y a⁻¹ ∧ g ω ≠ 0 ∧
        exteriorPower.ιMulti Y.F n (fun j => D Ω Y.F (algebraMap _ Y.S.functionField (s j))) =
          a • g ω := by
    letI := X.stalkScalars (C.f y)
    letI := Y.stalkScalars y
    obtain ⟨s,e,a,he,ha,ha',hfr⟩ := parameterBasis C.sourceNormal hd _ hr ω hω h
    have hs : Submodule.span (X.S.presheaf.stalk (C.f y)) (Set.range fun j =>
        D k _ (s j)) = ⊤ := by rw [← funext he];exact e.span_eq
    have hs' := C.spanning y s hs
    let t := fun j => C.f.stalkMap y (s j)
    have heq : exteriorPower.ιMulti Y.F n
        (fun j => D Ω Y.F (algebraMap _ Y.S.functionField (t j))) = C.i a • g ω := by
      have hw := congrArg g hfr
      rw [hg',hg] at hw
      simp only [C.generic.germ] at hw
      exact hw
    refine ⟨t,C.i a,hs',(map_ne_zero_iff _ C.i.injective).mpr ha,?_,?_,heq⟩
    · rw [← map_inv₀]
      exact C.pull_frames K y _ ha'
    let R := Y.S.presheaf.stalk y
    have : IsScalarTower Ω R Y.S.functionField := IsScalarTower.of_algebraMap_eq fun _ =>
      (Y.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top y) _).symm
    have hne := generator_nonzero t hs' (Y.topLine n hy)
    intro hz
    exact hne (by rw [heq,hz,smul_zero])
  have hreg : IsRegularLocalRing (X.S.presheaf.stalk (C.f (genericPoint Y.S))) := by
    rw [Session1.generic_image C.generic]
    exact inferInstanceAs (IsRegularLocalRing X.S.functionField)
  obtain ⟨_,_,_,_,_,hn,_⟩ := frame (genericPoint Y.S) hreg
  refine ⟨n,hy,g ω,hn,fun P => ?_⟩
  have hr : IsRegularLocalRing (X.S.presheaf.stalk (C.f P.val)) := by
    rcases C.primeImage P with he|he
    · rw [he];exact inferInstanceAs (IsRegularLocalRing X.S.functionField)
    have : IsDiscreteValuationRing (X.S.presheaf.stalk (C.f P.val)) :=
      primeStalkDVR C.sourceNormal ⟨_,he⟩
    infer_instance
  obtain ⟨s,a,hs,ha,⟨V,hv,_,hV⟩,_,he⟩ := frame P.val hr
  refine ⟨-ord P a,?_,?_⟩
  · rw [hV P hv,ord,Scheme.ord_inv]
    rfl
  rw [neg_neg]
  exact parameter_frame_order C.normal P.val s hs _ hn ha he P (specializes_refl _)

end BCHM.BB.Line.Extension
end
