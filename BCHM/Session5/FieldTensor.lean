module

public import BCHM.Basic
public import BCHM.Session1.BoundedTensor
public import BCHM.Session5.FieldRational
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes
import StacksFrontier.AlgebraicGeometry.Varieties.FunctionFieldEquivalence.Basic
import BCHM.Session1.ChartClearing
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! The constants on a scalar extension are linearly disjoint from the
original function field. Compute on the generic fibre of the projection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.ScalarExtension
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {X : Variety k} {Y : Variety L}
attribute [local instance] Variety.scalars

private theorem genericScalars {F : Type u} [Field F] (X : Variety F) :
    X.S.fromSpecStalk (genericPoint X.S) ≫ X.toSpec =
      Spec.map (CommRingCat.ofHom (algebraMap F X.F)) := by
  rw [show X.toSpec = X.S.toSpecΓ ≫ Spec.map X.toSpec.appTop ≫
    Spec.map (Scheme.ΓSpecIso (.of F)).inv by
      rw [← Scheme.toSpecΓ_naturality_assoc]; simp]
  rw [← Category.assoc,Scheme.fromSpecStalk_toSpecΓ,← Spec.map_comp,← Spec.map_comp]
  rfl

private lemma genericMapAt {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) (x : X) (h : f y = x) :
    ∃ e : X.presheaf.stalk x →+* Y.presheaf.stalk y,
      Y.fromSpecStalk y ≫ f = Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk x := by
  subst x
  exact ⟨(f.stalkMap y).hom,(Scheme.SpecMap_stalkMap_fromSpecStalk f).symm⟩

theorem tensorInjective {R : CommRingCat.{u}} [IsDomain R] (a : Spec R ⟶ Y.S)
    [Mono a] (φ : R ⟶ Y.S.functionField)
    (he : Spec.map φ ≫ a = Y.S.fromSpecStalk (genericPoint Y.S)) : Function.Injective φ := by
  let y : Spec Y.S.functionField := IsLocalRing.closedPoint Y.S.functionField
  have hh : a (Spec.map φ y) = genericPoint Y.S := by
    rw [← Scheme.Hom.comp_apply,he]
    exact Scheme.fromSpecStalk_closedPoint
  have ht : a (genericPoint (Spec R)) = genericPoint Y.S := by
    have h := (genericPoint_specializes (Spec.map φ y)).map a.continuous
    rw [hh] at h
    exact (h.antisymm (genericPoint_specializes _)).eq
  have h₀ : Spec.map φ y = (⊥ : PrimeSpectrum R) := by
    rw [← genericPoint_eq_bot_of_affine]
    exact a.injective (hh.trans ht.symm)
  intro x z hxz
  have h : x-z ∈ (Spec.map φ y : PrimeSpectrum R).asIdeal := by
    change φ.hom (x-z) ∈ y.asIdeal
    rw [map_sub,show φ.hom x = φ.hom z from hxz,sub_self]
    exact y.asIdeal.zero_mem
  rw [h₀,PrimeSpectrum.asIdeal_bot,Ideal.mem_bot,sub_eq_zero] at h
  exact h

theorem tensorMap [IsAlgClosed k] (i : Y.S ⟶ X.S)
    (h : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    [IsDominant i] :
    ∃ (τ : X.F →+* Y.F) (φ : L ⊗[k] X.F →+* Y.F),
      Y.S.fromSpecStalk (genericPoint Y.S) ≫ i =
        Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S) ∧
      Function.Injective φ ∧ ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap L Y.F a * τ b := by
  let u := X.S.fromSpecStalk (genericPoint X.S)
  let v := Y.S.fromSpecStalk (genericPoint Y.S)
  obtain ⟨τ,hτ⟩ := genericMapAt i _ _ (map_genericPoint_of_isDominant i)
  let R := L ⊗[k] X.F
  have : IsDomain R := Bounded.tensorDomain k L X.F
  let d : CommRingCat.of L ⟶ CommRingCat.of R := CommRingCat.ofHom (algebraMap L R)
  let e : CommRingCat.of X.F ⟶ CommRingCat.of R :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have sq : IsPullback (Spec.map e) (Spec.map d) (u ≫ X.toSpec)
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [show u ≫ X.toSpec = _ from genericScalars X]
    exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k L X.F).flip
  let a := h.lift (Spec.map e ≫ u) (Spec.map d) (by rw [Category.assoc,sq.w])
  have ha : IsPullback (Spec.map e) a u i := sq.of_bot' h
  have : Mono a := ha.mono_snd_of_mono
  let q := Spec.map (CommRingCat.ofHom τ)
  have hq : q ≫ u = v ≫ i := hτ.symm
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (ha.lift q v hq)
  have he : Spec.map φ ≫ a = v := by rw [hφ,ha.lift_snd]
  have he' : e ≫ φ = CommRingCat.ofHom τ := by
    apply Spec.map_injective
    rw [Spec.map_comp,hφ,ha.lift_fst]
  have hd : d ≫ φ = CommRingCat.ofHom (algebraMap L Y.F) := by
    apply Spec.map_injective
    rw [Spec.map_comp,← genericScalars Y,← show a ≫ Y.toSpec = Spec.map d from h.lift_snd _ _ _,
      ← Category.assoc,he]
  refine ⟨τ,φ.hom,hτ,tensorInjective a φ he,fun x z => ?_⟩
  have hn : x ⊗ₜ[k] z = d x * e z := by
    change x ⊗ₜ[k] z = (x ⊗ₜ[k] (1:X.F)) * ((1:L) ⊗ₜ[k] z)
    simp
  rw [hn,map_mul]
  exact congrArg₂ (· * ·) (congrArg (fun m : CommRingCat.of L ⟶ Y.S.functionField => m x) hd)
    (congrArg (fun m : CommRingCat.of X.F ⟶ Y.S.functionField => m z) he')

end BCHM.NV.ScalarExtension
end

/-! Coefficients of a regular section on a scalar extension. Use the
affine pushout to test the section against the stalk at each old prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.ScalarExtension
open BCHM.Bounded
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {X : Variety k} {Y : Variety L}
attribute [local instance] Variety.scalars

private abbrev stalkScalar (X : Variety k) (x : X.S) : Algebra k (X.S.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra

private def stalkInclusion (X : Variety k) (x : X.S) :
    letI := stalkScalar X x
    X.S.presheaf.stalk x →ₐ[k] X.F :=
  letI := stalkScalar X x
  { algebraMap (X.S.presheaf.stalk x) X.F with
    commutes' c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)
      (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) }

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

variable {f : Y.S ⟶ X.S} {i : X.F →+* Y.F}

omit [Algebra k L] in
theorem compatible_stalk (h : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom i) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (y : Y.S) (t : X.S.presheaf.stalk (f y)) :
    algebraMap (Y.S.presheaf.stalk y) Y.S.functionField (f.stalkMap y t) =
      i (algebraMap (X.S.presheaf.stalk (f y)) X.S.functionField t) := by
  have hy : genericPoint Y.S ⤳ y := (genericPoint_spec Y.S).specializes trivial
  have hx : genericPoint X.S ⤳ f y := (genericPoint_spec X.S).specializes trivial
  have e (φ : X.S.presheaf.stalk (genericPoint X.S) ⟶ Y.S.presheaf.stalk (genericPoint Y.S))
      (hφ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
        Spec.map φ ≫ X.S.fromSpecStalk (genericPoint X.S)) :
      f.stalkMap y ≫ Y.S.presheaf.stalkSpecializes hy =
        X.S.presheaf.stalkSpecializes hx ≫ φ := by
    apply Spec.map_injective
    rw [← cancel_mono (X.S.fromSpecStalk (f y))]
    simp only [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hφ]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (e _ h)) t


variable {p : Y.S ⟶ X.S}

theorem regular (hy : IsNormal Y.S)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hs : Function.Surjective p) (τ : X.F →+* Y.F)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (x : X.S) (U : X.S.Opens) (hu : IsAffineOpen U) (hx : x ∈ U)
    (T : Subring Y.F) (hc : ∀ c, algebraMap L Y.F c ∈ T)
    (ht : ∀ a : X.S.presheaf.stalk x, τ (algebraMap _ X.S.functionField a) ∈ T)
    (z : Y.F) (hz : ∀ P : Prime Y, p P.val ∈ U → 0 ≤ ord P z) : z ∈ T := by
  obtain ⟨y,hyx⟩ := hs x
  let V := p ⁻¹ᵁ U
  have hym : y ∈ V := show p y ∈ U by rwa [hyx]
  have : Nonempty V := ⟨⟨y,hym⟩⟩
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  obtain ⟨s,rfl,_⟩ := regularInCodimensionOne hy V z hz
  have hv : V = p ⁻¹ᵁ U ⊓ Y.toSpec ⁻¹ᵁ ⊤ := by simp [V]
  have hp := isPushout_appLE_of_isPullback h (isAffineOpen_top _) hu
    (by simp) (isAffineOpen_top _) (by simp) hv
  refine pushout_mem hp (Y.S.germToFunctionField V).hom T ?_ ?_ s
  · intro b
    change Y.S.germToFunctionField V (p.appLE U (p ⁻¹ᵁ U) le_rfl b) ∈ T
    erw [Scheme.Hom.appLE_eq_app,← Y.S.algebraMap_germ_eq_germToFunctionField hym,
      ← p.germ_stalkMap_apply U y hym,compatible_stalk hτ,
      X.S.algebraMap_germ_eq_germToFunctionField]
    rw [← X.S.algebraMap_germ_eq_germToFunctionField hx]
    exact ht _
  · intro b
    let e := Scheme.ΓSpecIso (.of L)
    obtain ⟨a,rfl⟩ : ∃ a, e.inv a = b := ⟨e.hom b,by simp⟩
    change Y.S.germToFunctionField V
      (Y.toSpec.appLE ⊤ V (hv.le.trans inf_le_right) (e.inv a)) ∈ T
    rw [← Y.S.algebraMap_germ_eq_germToFunctionField hym,Scheme.Hom.appLE,
      CommRingCat.comp_apply,TopCat.Presheaf.germ_res_apply]
    exact (show algebraMap _ Y.S.functionField
      (Y.S.presheaf.germ ⊤ y trivial (Y.toSpec.appTop (e.inv a))) ∈ T by
        erw [Y.S.algebraMap_germ_eq_germToFunctionField]
        exact hc a)

theorem coefficients {ι : Type u} (hy : IsNormal Y.S)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hs : Function.Surjective p) {τ : X.F →+* Y.F}
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    {φ : L ⊗[k] X.F →+* Y.F} (hi : Function.Injective φ)
    (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap L Y.F a * τ b)
    (B : Module.Basis ι k L) (z : L ⊗[k] X.F) (j : ι) (x : X.S)
    (U : X.S.Opens) (hu : IsAffineOpen U) (hx : x ∈ U)
    (hz : ∀ P : Prime Y, p P.val ∈ U → 0 ≤ ord P (φ z)) :
    TensorProduct.equivFinsuppOfBasisLeft B z j ∈
      Set.range (algebraMap (X.S.presheaf.stalk x) X.S.functionField) := by
  let := stalkScalar X x
  let ρ := stalkInclusion X x
  let ψ := Algebra.TensorProduct.map (AlgHom.id k L) ρ
  let T := (φ.comp ψ.toRingHom).range
  have hm : φ z ∈ T := by
    refine regular hy h hs τ hτ _ U hu hx T ?_ ?_ _ hz
    · intro a
      exact ⟨a ⊗ₜ[k] (1:X.S.presheaf.stalk x),by simp [ψ,hpure]⟩
    · intro a
      exact ⟨(1:L) ⊗ₜ[k] a,by simp [ψ,ρ,stalkInclusion,hpure]⟩
  obtain ⟨w,hw⟩ := hm
  have he : ψ w = z := hi hw
  rw [← he]
  exact ⟨TensorProduct.equivFinsuppOfBasisLeft B w j,(tensor_coord_left B ρ w j).symm⟩

lemma scalar_right {ι : Type u} (B : Module.Basis ι k L) (x : L ⊗[k] X.F)
    (c : X.F) (i : ι) :
    TensorProduct.equivFinsuppOfBasisLeft B (x * ((1:L) ⊗ₜ[k] c)) i =
      TensorProduct.equivFinsuppOfBasisLeft B x i * c := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => simp [add_mul,ha,hb]

end BCHM.NV.ScalarExtension
end

/-! Descend a nonzero generic section using a coefficient with respect to
a basis of the enlarged constant field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.NV.ScalarExtension
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
variable {X U : Variety k} {Y V : Variety L}
attribute [local instance] Variety.scalars
variable {π : X.S ⟶ U.S} {q : Y.S ⟶ V.S} {p : Y.S ⟶ X.S}
variable {τ : X.F →+* Y.F} {φ : L ⊗[k] X.F →+* Y.F}

/-- Compatibility of equations on the original charts after base change. -/
def ExtendsEquation (p : Y.S ⟶ X.S) (τ : X.F →+* Y.F)
    (D : Divisor X) (E : Divisor Y) : Prop :=
  ∀ Q : Prime Y, ∀ t : X.F, LocalEquation D (p Q.val) t → E Q = (ord Q (τ t) : ℝ)

theorem sectionTensor (hy : IsNormal Y.S)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hs : Function.Surjective p)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap L Y.F a * τ b)
    {D : Divisor X} (hd : Cartier D) {E : Divisor Y} (he : ExtendsEquation p τ D E)
    (A : X.S.Opens) (ha : genericPoint X.S ∈ A) {s : Y.F}
    (hz : ∀ Q : Prime Y, p Q.val ∈ A → 0 ≤ (ord Q s : ℝ) + E Q) :
    s ∈ φ.range := by
  obtain ⟨O,t,ho,ht,heq⟩ := hd (genericPoint X.S)
  obtain ⟨U,hu,hη,hle⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X.S ∈ O ⊓ A from ⟨ho,ha⟩)
  have ht' : τ t ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr ht
  have hreg : s * τ t ∈ φ.range := by
    refine regular hy h hs τ hτ _ U hu hη _ ?_ ?_ _ ?_
    · intro a
      exact ⟨a ⊗ₜ[k] (1:X.F),by rw [hpure,map_one,mul_one]⟩
    · intro a
      refine ⟨(1:L) ⊗ₜ[k] (a:X.F),?_⟩
      rw [hpure,map_one,one_mul]
      change τ a = τ ((X.S.presheaf.stalkSpecializes (specializes_refl _)).hom a)
      rw [TopCat.Presheaf.stalkSpecializes_refl]
      rfl
    intro Q hQ
    by_cases hs' : s = 0
    · simp [hs',ord]
    have h₀ := hz Q (hle hQ).2
    rw [he Q t ⟨O,(hle hQ).1,ht,heq⟩] at h₀
    rw [ord,Scheme.ord_mul hs' ht']
    exact_mod_cast h₀
  obtain ⟨z,hz'⟩ := hreg
  exact ⟨z * ((1:L) ⊗ₜ[k] t⁻¹),by rw [map_mul,hz',hpure,map_one,one_mul,
    map_inv₀,mul_assoc,mul_inv_cancel₀ ht',mul_one]⟩

theorem descendedSection (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hs : Function.Surjective p)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hi : Function.Injective φ) (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap L Y.F a * τ b)
    {D : Divisor X} (hd : Cartier D) {E : Divisor Y} (he : ExtendsEquation p τ D E)
    (A : X.S.Opens) (ha : genericPoint X.S ∈ A) {s : Y.F} (hs' : s ≠ 0)
    (hz : ∀ Q : Prime Y, p Q.val ∈ A → 0 ≤ (ord Q s : ℝ) + E Q) :
    ∃ f : X.F, f ≠ 0 ∧ ∀ P : Prime X, P.val ∈ A → 0 ≤ (ord P f : ℝ) + D P := by
  obtain ⟨z,rfl⟩ := sectionTensor hy h hs hτ hpure hd he A ha hz
  let B := Module.Free.chooseBasis k L
  let v := TensorProduct.equivFinsuppOfBasisLeft B z
  have hv : v ≠ 0 := (map_ne_zero_iff _ (TensorProduct.equivFinsuppOfBasisLeft B).injective).mpr
    (fun e => hs' (by rw [e,map_zero]))
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hv
  have hn : v j ≠ 0 := Finsupp.mem_support_iff.mp hj
  refine ⟨v j,hn,fun P hP => ?_⟩
  obtain ⟨O,t,ho,ht,heq⟩ := hd P.val
  obtain ⟨U,hu,hx',hle⟩ := exists_isAffineOpen_mem_and_subset
    (show P.val ∈ O ⊓ A from ⟨ho,hP⟩)
  have ht' : τ t ≠ 0 := (map_ne_zero_iff _ τ.injective).mpr ht
  have hreg := coefficients hy h hs hτ hi hpure B (z * ((1:L) ⊗ₜ[k] t)) j P.val U hu hx'
    (fun Q hQ => by
      have h₀ := hz Q (hle hQ).2
      rw [he Q t ⟨O,(hle hQ).1,ht,heq⟩] at h₀
      rw [map_mul,hpure,map_one,one_mul,ord,Scheme.ord_mul hs' ht']
      exact_mod_cast h₀)
  rw [scalar_right] at hreg
  have := primeStalkDVR hx P
  have hnn : 0 ≤ Scheme.ord (v j * t) P.val :=
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp hreg
  rw [Scheme.ord_mul hn ht] at hnn
  rw [heq P ho]
  exact_mod_cast hnn

theorem descends (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (h : IsPullback p Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (hs : Function.Surjective p) (j : V.S ⟶ U.S)
    (hV : IsPullback j V.toSpec U.toSpec (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (he : p ≫ π = q ≫ j)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (hi : Function.Injective φ) (hpure : ∀ a b, φ (a ⊗ₜ[k] b) = algebraMap L Y.F a * τ b)
    (T : Divisor X →ₗ[ℝ] Divisor Y) (hT : ∀ D, Cartier D → ExtendsEquation p τ D (T D)) :
    DescendsSections π q T := by
  intro D hd s hs' h₀
  obtain ⟨W,hw,hη,-⟩ := exists_isAffineOpen_mem_and_subset
    (show π (genericPoint X.S) ∈ (⊤ : U.S.Opens) from trivial)
  have : IsAffine W.toScheme := hw
  have ha : IsAffineOpen (j ⁻¹ᵁ W) := IsAffine.of_isPullback
    ((isPullback_morphismRestrict j W).paste_vert hV)
  have : Surjective p := ⟨hs⟩
  have heη : q (genericPoint Y.S) ∈ j ⁻¹ᵁ W := by
    change (q ≫ j) (genericPoint Y.S) ∈ W
    rw [← he,Scheme.Hom.comp_apply,map_genericPoint_of_isDominant]
    exact hη
  obtain ⟨t,ht,hf⟩ := sectionOnChart hy ha heη s hs' h₀
  obtain ⟨f,hf',hsec⟩ := descendedSection hx hy h hs hτ hi hpure hd (hT D hd)
    (π ⁻¹ᵁ W) hη ht (fun Q hQ => hf Q (show (q ≫ j) Q.val ∈ W by rw [← he];exact hQ))
  exact effectiveOfSection hx _ hf' (fun P hP => hsec P (show π P.val ∈ W by rwa [hP]))

end BCHM.NV.ScalarExtension
end

/-! Extension of divisors through a flat projection with reduced
codimension-one fibres. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.ScalarExtension
variable {k L : Type u} [Field k] [Field L]
variable {X : Variety k} {Y : Variety L}
variable (p : Y.S ⟶ X.S) (τ : X.F →+* Y.F)

def UnramifiedPrime : Prop :=
  ∀ Q : Prime Y, Order.coheight (p Q.val) = 1 →
    ∀ t : X.S.presheaf.stalk (p Q.val), Irreducible t → Irreducible (p.stalkMap Q.val t)

lemma oneLe {S : Scheme.{u}} [IrreducibleSpace S] (x : S) (hx : x ≠ genericPoint S) :
    1 ≤ Order.coheight x := by
  by_contra hn
  have h₀ : Order.coheight x = 0 := by
    by_contra h
    have hl := lt_of_le_of_ne (show 0 ≤ Order.coheight x from bot_le) (Ne.symm h)
    exact hn (by simpa using (ENat.add_one_le_iff (by decide : (0:ℕ∞) ≠ ⊤)).mpr hl)
  exact hx ((genericPoint_specializes x).antisymm ((Order.coheight_eq_zero.mp h₀)
    (genericPoint_specializes x))).eq.symm

lemma imagePrime [Flat p] [IsDominant p] (Q : Prime Y)
    (hv : p Q.val ≠ genericPoint X.S) : Order.coheight (p Q.val) = 1 := by
  refine le_antisymm ?_ (oneLe _ hv)
  change Order.coheight (p Q.val) ≤ ((1 : ℕ) : ℕ∞)
  rw [Order.coheight_le_coe_iff]
  intro y hy
  obtain ⟨z,hz,hze⟩ := Flat.generalizingMap p (Scheme.le_iff_specializes.mp hy.le)
  have hlt : Q.val < z := by
    refine ⟨Scheme.le_iff_specializes.mpr hz,fun hh => hy.not_ge ?_⟩
    rw [← hze]
    exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hh).map p.continuous)
  have hz0 := Order.coheight_strictAnti hlt
    ((Order.coheight_anti hlt.le).trans_lt (by simp [Q.property]))
  have he : z = genericPoint Y.S := by
    by_contra hn
    rw [Q.property] at hz0
    exact hz0.not_ge (oneLe z hn)
  rw [← hze,he,map_genericPoint_of_isDominant,
    show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _]
  simp

variable {p τ}

theorem primeOrder (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (he : UnramifiedPrime p) (Q : Prime Y) (hq : Order.coheight (p Q.val) = 1)
    (f : X.F) (hf : f ≠ 0) : ord Q (τ f) = Scheme.ord f (p Q.val) := by
  have := primeStalkDVR hy Q
  have : IsDiscreteValuationRing (X.S.presheaf.stalk (p Q.val)) := primeStalkDVR hx ⟨_,hq⟩
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk (p Q.val))
  let a := algebraMap (X.S.presheaf.stalk (p Q.val)) X.S.functionField
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht hf
  rw [Units.smul_def,Algebra.smul_def] at hu
  have ht0 : a t ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht.ne_zero
  have hu0 : a u ≠ 0 := Scheme.algebraMap_functionField_ne_zero u.isUnit.ne_zero
  have hup : Scheme.ord (τ (a u)) Q.val = 0 := by
    rw [← compatible_stalk hτ]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (u.isUnit.map (p.stalkMap Q.val).hom)
  have htp : Scheme.ord (τ (a t)) Q.val = 1 := by
    rw [← compatible_stalk hτ]
    exact Scheme.ord_algebraMap_irreducible (he Q hq _ ht)
  rw [hu,map_mul,map_zpow₀,ord,Scheme.ord_mul ((map_ne_zero_iff _ τ.injective).mpr hu0)
    (zpow_ne_zero _ ((map_ne_zero_iff _ τ.injective).mpr ht0)),hup,zero_add,Scheme.ord_zpow,
    htp,mul_one,Scheme.ord_mul hu0 (zpow_ne_zero _ ht0),
    Scheme.ord_algebraMap_eq_zero_of_isUnit u.isUnit,zero_add,
    Scheme.ord_zpow_algebraMap_irreducible ht]

theorem genericOrder (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (Q : Prime Y) (hq : p Q.val = genericPoint X.S)
    (f : X.F) (hf : f ≠ 0) : ord Q (τ f) = 0 := by
  have h : ∃ u : X.S.presheaf.stalk (p Q.val), IsUnit u ∧
      algebraMap _ X.S.functionField u = f := by
    rw [hq]
    refine ⟨f,(isUnit_iff_ne_zero (G₀:=X.F)).mpr hf,?_⟩
    change (X.S.presheaf.stalkSpecializes (specializes_refl _)).hom f = f
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨u,hu,rfl⟩ := h
  rw [← compatible_stalk hτ]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit (hu.map (p.stalkMap Q.val).hom)

structure ExtendsDivisor (p : Y.S ⟶ X.S) (T : Divisor X →ₗ[ℝ] Divisor Y) : Prop where
  generic : ∀ D (Q : Prime Y), p Q.val = genericPoint X.S → T D Q = 0
  prime : ∀ D (Q : Prime Y) (P : Prime X), p Q.val = P.val → T D Q = D P

theorem divisorMap [Flat p] [IsDominant p] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (hτ : Y.S.fromSpecStalk (genericPoint Y.S) ≫ p =
      Spec.map (CommRingCat.ofHom τ) ≫ X.S.fromSpecStalk (genericPoint X.S))
    (he : UnramifiedPrime p) :
    ∃ T : Divisor X →ₗ[ℝ] Divisor Y, ExtendsDivisor p T ∧
      ∀ D, ExtendsEquation p τ D (T D) := by
  have h (P : Prime X) : ∃ f : X.F, f ≠ 0 ∧ ord P f = 1 := by
    have := primeStalkDVR hx P
    obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk P.val)
    exact ⟨_,Scheme.algebraMap_functionField_ne_zero ht.ne_zero,Scheme.ord_algebraMap_irreducible ht⟩
  choose s hs ho using h
  let g (D : Divisor X) (Q : Prime Y) :=
    if h : p Q.val = genericPoint X.S then 0 else D ⟨_,imagePrime p Q h⟩
  have hfin (D) : (Function.support (g D)).Finite := by
    apply (D.support.finite_toSet.biUnion fun P _ => finiteOrderSupport (τ (s P))).subset
    intro Q hQ
    change g D Q ≠ 0 at hQ
    unfold g at hQ
    split at hQ
    · contradiction
    next hu =>
      let P : Prime X := ⟨_, imagePrime p Q hu⟩
      refine Set.mem_iUnion₂.mpr ⟨P,Finsupp.mem_support_iff.mpr hQ,?_⟩
      change ord Q (τ (s P)) ≠ 0
      rw [primeOrder hx hy hτ he Q P.property _ (hs P)]
      exact (ho P).trans_ne one_ne_zero
  let T : Divisor X →ₗ[ℝ] Divisor Y := {
    toFun D := Finsupp.ofSupportFinite _ (hfin D)
    map_add' D E := by
      ext Q
      change g (D+E) Q = g D Q + g E Q
      unfold g
      split <;> simp
    map_smul' c D := by
      ext Q
      change g (c • D) Q = c * g D Q
      unfold g
      split <;> simp }
  have ht : ExtendsDivisor p T := by
    refine ⟨fun D Q h => dite_eq_left h,fun D Q P h => ?_⟩
    have hn : p Q.val ≠ genericPoint X.S := by
      intro e
      have hq := P.property
      rw [← h,e,show Order.coheight (genericPoint X.S) = 0 from Order.coheight_top _] at hq
      contradiction
    exact (dite_eq_right hn).trans (congrArg D (Subtype.ext h))
  refine ⟨T,ht,fun D Q t h => ?_⟩
  obtain ⟨O,hO,ht',h'⟩ := h
  by_cases hg : p Q.val = genericPoint X.S
  · rw [ht.generic D Q hg,genericOrder hτ Q hg t ht',Int.cast_zero]
  let P : Prime X := ⟨_,imagePrime p Q hg⟩
  rw [ht.prime D Q P rfl,primeOrder hx hy hτ he Q P.property _ ht']
  exact h' P hO

end BCHM.NV.ScalarExtension
end
