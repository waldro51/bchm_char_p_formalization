module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Finiteness
import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.Noetherian
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Polynomial.Degree.Support
public import BCHM.Divisors
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Localization.Integral

universe u

/-! Generic freeness detects a failed divisibility at a closed point of
a finitely generated ring of constants. This lets us specialize rational
functions together with a monic equation for them. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open Polynomial
namespace BCHM.Session3.Specialization

variable {k R A : Type u} [Field k] [IsAlgClosed k]
  [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
  [CommRing A] [Algebra k A]

theorem avoid {x : R} (hx : x ≠ 0) : ∃ f : R →ₐ[k] k, f x ≠ 0 := by
  let B := Localization.Away x
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx))
  obtain ⟨I,hI⟩ := Ideal.exists_maximal B
  let : Field (B ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite k (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing k _
  let e := (IsAlgClosed.lift : B ⧸ I →ₐ[k] k).comp (Ideal.Quotient.mkₐ k I)
  exact ⟨e.comp (IsScalarTower.toAlgHom k R B),((IsLocalization.Away.algebraMap_isUnit x
    (S := B)).map e).ne_zero⟩

theorem detect {S M : Type u} [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M]
    (x : M) (hx : ∀ r : R, r ≠ 0 → r • x ≠ 0) :
    ∃ (e : R →ₐ[k] k) (g : M →+ k), g x ≠ 0 ∧ ∀ r : R, ∀ y : M, g (r • y) = e r * g y := by
  have := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨f,hf,hfree⟩ := Module.exists_ne_zero_free_localizedModule_away
    (R := R) (S := S) (M := M)
  let B := Localization.Away f
  have : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf))
  let N := LocalizedModule (Submonoid.powers f) M
  let j : M →ₗ[R] N := LocalizedModule.mkLinearMap _ _
  have : Module.Free B N := hfree B N j
  have hn : j x ≠ 0 := by
    intro h
    obtain ⟨⟨r,n,hr⟩,he⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) j).mp h
    exact hx r (hr ▸ pow_ne_zero n hf) he
  let b := Module.Free.chooseBasis B N
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr
    ((map_ne_zero_iff _ b.repr.injective).mpr hn)
  let c := b.coord i
  obtain ⟨v,hv⟩ := avoid (k := k) (x := c (j x)) (Finsupp.mem_support_iff.mp hi)
  let e := v.comp (IsScalarTower.toAlgHom k R B)
  refine ⟨e,v.toRingHom.toAddMonoidHom.comp (c.toAddMonoidHom.comp j.toAddMonoidHom),hv,?_⟩
  intro r y
  change v (c (j (r • y))) = v (algebraMap R B r) * v (c (j y))
  rw [map_smul,← IsScalarTower.algebraMap_smul B r (j y),map_smul,smul_eq_mul,map_mul]

def specialize (e : R →ₐ[k] k) : R ⊗[k] A →ₐ[k] A :=
  Algebra.TensorProduct.lift ((Algebra.ofId k A).comp e) (AlgHom.id k A)
    (fun _ _ => Commute.all ..)

theorem specialize_tmul (e : R →ₐ[k] k) (r : R) (a : A) :
    specialize e (r ⊗ₜ[k] a) = e r • a := by
  simp [specialize,Algebra.smul_def]

theorem divides (k : Type u) [Field k] [IsAlgClosed k] {R A : Type u}
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (a b : R ⊗[k] A)
    (h : ∀ e : R →ₐ[k] k, specialize e b ∣ specialize e a) :
    ∃ r : R, r ≠ 0 ∧ b ∣ r • a := by
  let S := R ⊗[k] A
  let I := Ideal.span ({b} : Set S)
  let q := Ideal.Quotient.mkₐ R I
  by_contra! hn
  have hx (r : R) (hr : r ≠ 0) : r • q a ≠ 0 := by
    rw [← map_smul]
    exact fun h => hn r hr (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨e,g,hg,hg'⟩ := detect (k := k) (R := R) (S := S) (q a) hx
  have he (x : S) : g (q x) = g (q (1 ⊗ₜ[k] specialize e x)) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul r z =>
      rw [specialize_tmul,TensorProduct.tmul_smul,TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
      have hh (s : R) : g (q (s ⊗ₜ[k] z)) = e s * g (q (1 ⊗ₜ[k] z)) := by
        rw [← hg',← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [hh r,hh (algebraMap k R (e r)),e.commutes] <;> rfl
  obtain ⟨t,ht⟩ := h e
  have hz : q b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply hg
  have ht' : specialize e (1 ⊗ₜ[k] t) = t := by rw [specialize_tmul,map_one,one_smul]
  rw [he,ht,← ht',← map_mul,← he,map_mul,hz,zero_mul,map_zero]

theorem monic_divides {D : Type u} [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    (a b : D) (P : D[X]) (hp : P.Monic) (he : (P.scaleRoots b).eval a = 0) : b ∣ a := by
  by_cases hb : b = 0
  · rw [hb,scaleRoots_zero,hp.leadingCoeff,one_smul,eval_pow,eval_X] at he
    have h : a = 0 := by_contra fun h => pow_ne_zero _ h he
    rw [h]
    exact dvd_zero _
  let F := FractionRing D
  let j := algebraMap D F
  have hi := IsFractionRing.injective D F
  have hb' : j b ≠ 0 := (map_ne_zero_iff _ hi).mpr hb
  have hv : IsIntegral D (j a / j b) := by
    refine ⟨P,hp,?_⟩
    have h := congrArg j he
    rw [← eval₂_at_apply,map_zero,← mul_div_cancel₀ (j a) hb',scaleRoots_eval₂_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hb')
  obtain ⟨u,hu⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed D) hv
  change j u = j a / j b at hu
  refine ⟨u,hi ?_⟩
  change j a = j (b*u)
  rw [map_mul,hu,mul_div_cancel₀ _ hb']

end BCHM.Session3.Specialization
end

/-! Normality after extension of an algebraically closed ground field. -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open Polynomial
namespace BCHM.Session3.Specialization
variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]

def extension (A : Type u) [CommRing A] [Algebra k A] (R : Subalgebra k K) :
    R ⊗[k] A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.map R.val (AlgHom.id k A)

theorem extension_injective (R : Subalgebra k K) : Function.Injective (extension A R) :=
  TensorProduct.map_injective_of_flat_flat R.val.toLinearMap (LinearMap.id (R := k) (M := A))
    Subtype.val_injective Function.injective_id

theorem coefficients (x : K ⊗[k] A) :
    ∃ s : Finset K, ∀ R : Subalgebra k K, (s : Set K) ⊆ R → x ∈ (extension A R).range := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    refine ⟨{c},fun R h => ⟨(⟨c,h (Finset.mem_singleton_self _)⟩ : R) ⊗ₜ[k] a,?_⟩⟩
    simp [extension]
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s ∪ t,fun R h => Subalgebra.add_mem _
      (hs R (fun _ hh => h (Finset.mem_union_left _ hh)))
      (ht R (fun _ hh => h (Finset.mem_union_right _ hh)))⟩

theorem polynomial_coefficients (p : (K ⊗[k] A)[X]) :
    ∃ s : Finset K, ∀ R : Subalgebra k K, (s : Set K) ⊆ R →
      ∃ q : (R ⊗[k] A)[X], q.map (extension A R).toRingHom = p := by
  choose s hs using fun i => coefficients (p.coeff i)
  let I := Finset.range (p.natDegree + 1)
  refine ⟨I.biUnion s,fun R h => ?_⟩
  have ht (i : ℕ) : ∃ a, i ∈ I → extension A R a = p.coeff i := by
    by_cases hi : i ∈ I
    · obtain ⟨a,ha⟩ := hs i R (fun _ hh => h (Finset.mem_biUnion.mpr ⟨i,hi,hh⟩))
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun hh => False.elim (hi hh)⟩
  choose a ha using ht
  refine ⟨∑ i ∈ I, C (a i) * Polynomial.X^i,?_⟩
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ (as_sum_range_C_mul_X_pow p).symm
  exact Finset.sum_congr rfl fun i hi => by simp [ha i hi]

theorem transport_monic {S T : Type u} [CommRing S] [CommRing T] [Nontrivial T]
    (e : S →+* T) {a b : S} {P : S[X]} (hp : P.Monic) :
    ((P.map e).scaleRoots (e b)).eval (e a) = e ((P.scaleRoots b).eval a) := by
  rw [← map_scaleRoots _ _ _ (by rw [hp.leadingCoeff,map_one]; exact one_ne_zero),
    eval_map,eval₂_at_apply]

theorem descends_dvd [IsAlgClosed k] [IsDomain A] [IsIntegrallyClosed A] [Algebra.FiniteType k A]
    (a b : K ⊗[k] A) (P : (K ⊗[k] A)[X]) (hp : P.Monic)
    (he : (P.scaleRoots b).eval a = 0) : b ∣ a := by
  obtain ⟨s,hs⟩ := coefficients a
  obtain ⟨t,ht⟩ := coefficients b
  obtain ⟨d,hd⟩ := polynomial_coefficients P
  let R := Algebra.adjoin k (↑(s ∪ t ∪ d : Finset K) : Set K)
  obtain ⟨x,rfl⟩ := hs R (fun _ hh => Algebra.subset_adjoin
    (Finset.mem_union_left _ (Finset.mem_union_left _ hh)))
  obtain ⟨y,rfl⟩ := ht R (fun _ hh => Algebra.subset_adjoin
    (Finset.mem_union_left _ (Finset.mem_union_right _ hh)))
  obtain ⟨Q,rfl⟩ := hd R (fun _ hh => Algebra.subset_adjoin (Finset.mem_union_right _ hh))
  let f := extension A R
  have hi : Function.Injective f.toRingHom := extension_injective R
  have hq : Q.Monic := Polynomial.monic_of_injective hi hp
  have hxy : (Q.scaleRoots y).eval x = 0 := by
    apply hi
    rw [map_zero,← transport_monic f.toRingHom hq]
    exact he
  obtain ⟨r,hr,z,hz⟩ := divides k x y (fun e => monic_divides _ _ (Q.map (specialize e).toRingHom)
    (hq.map _) ((transport_monic (specialize e).toRingHom (a := x) (b := y) hq).trans
      (by rw [hxy,map_zero])))
  let i : K →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeLeft
  have hn : r.val ≠ 0 := fun h => hr (Subtype.ext h)
  have hu : IsUnit (i r.val) := (isUnit_iff_ne_zero.mpr hn).map i
  have hmul : i r.val * f x = f y * f z := by
    rw [← map_mul,← hz,Algebra.smul_def,map_mul]
    exact congrArg (· * f x) (by simp [f,extension,i,Algebra.TensorProduct.algebraMap_apply])
  exact (hu.dvd_mul_left).mp ⟨_,hmul⟩

theorem normal_tensor [IsAlgClosed k] [IsDomain A] [IsIntegrallyClosed A] [Algebra.FiniteType k A]
    [IsDomain (K ⊗[k] A)] : IsIntegrallyClosed (K ⊗[k] A) := by
  let B := K ⊗[k] A
  let F := FractionRing B
  let j := algebraMap B F
  have hi := IsFractionRing.injective B F
  apply (isIntegrallyClosed_iff F).mpr
  intro x hx
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective B x
  obtain ⟨P,hp,he⟩ := hx
  rw [← h] at he
  have h' : (P.scaleRoots b).eval a = 0 := by
    apply hi
    rw [map_zero,← eval₂_at_apply]
    exact scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero hi he hb
  obtain ⟨c,hc⟩ := descends_dvd a b P hp h'
  exact ⟨c,by rw [← h,hc,map_mul,mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero hb))]⟩

end BCHM.Session3.Specialization
end

/-! The affine charts of a scalar extension are free over the original
charts. Over an algebraically closed field they preserve normality. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical TensorProduct
namespace BCHM.Session3.Specialization

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed k]
  {X : Variety k} {Y : Variety K}

theorem pushout_free {A B : CommRingCat.{u}} (f : CommRingCat.of k ⟶ A)
    (g : CommRingCat.of k ⟶ CommRingCat.of K) (j : A ⟶ B) (l : CommRingCat.of K ⟶ B)
    (h : IsPushout f g j l) (hf : f.hom.FiniteType) [IsDomain A] [IsDomain B]
    [IsIntegrallyClosed A] :
    IsIntegrallyClosed B ∧ (letI := j.hom.toAlgebra; Module.Free A B) := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := j.hom.toAlgebra
  have : Algebra.FiniteType k A := hf
  let e : A ⊗[k] K ≃+* B :=
    ((CommRingCat.isPushout_tensorProduct k A K).isoIsPushout A (CommRingCat.of K) h).commRingCatIsoToRingEquiv
  let e' : K ⊗[k] A ≃+* B := (Algebra.TensorProduct.comm k K A).toRingEquiv.trans e
  have : IsDomain (K ⊗[k] A) := Function.Injective.isDomain e' e'.injective
  have : IsIntegrallyClosed (K ⊗[k] A) := normal_tensor
  refine ⟨.of_equiv e',?_⟩
  let E : A ⊗[k] K ≃ₐ[A] B := AlgEquiv.ofCommutes e (by
    intro a
    exact congrArg (fun m : A ⟶ B => m a)
      ((CommRingCat.isPushout_tensorProduct k A K).inl_isoIsPushout_hom A (CommRingCat.of K) h))
  exact Module.Free.of_equiv E.toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
theorem affine_base (e : k →+* K) (i : Y.S ⟶ X.S)
    (h : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hx : IsNormal X.S) (U : X.S.Opens) (hu : IsAffineOpen U)
    [Nonempty (i ⁻¹ᵁ U)] :
    IsAffineOpen (i ⁻¹ᵁ U) ∧ IsIntegrallyClosed Γ(Y.S,i ⁻¹ᵁ U) ∧
      (letI := (i.app U).hom.toAlgebra; Module.Free Γ(X.S,U) Γ(Y.S,i ⁻¹ᵁ U)) := by
  let V := i ⁻¹ᵁ U
  obtain ⟨y⟩ := (inferInstance : Nonempty V)
  have hne : Nonempty U := ⟨⟨i y.val,y.property⟩⟩
  have : IsIntegrallyClosed Γ(X.S,U) :=
    (isNormal_iff_forall_affineOpen_normal _).mp hx ⟨U,hu⟩ hne
  have : IsAffine U.toScheme := hu
  have := X.locallyFiniteType
  have sq := (isPullback_morphismRestrict i U).paste_vert h
  have hv : IsAffine V.toScheme := IsAffine.of_isPullback sq
  let j := Spec.map (CommRingCat.ofHom e)
  let f := U.ι ≫ X.toSpec
  let g := V.ι ≫ Y.toSpec
  let a := Scheme.ΓSpecIso (CommRingCat.of k)
  let b := Scheme.ΓSpecIso (CommRingCat.of K)
  let r := a.inv ≫ f.appTop ≫ U.topIso.hom
  let t := a.inv ≫ j.appTop ≫ b.hom
  let z := b.inv ≫ g.appTop ≫ V.topIso.hom
  have po : IsPushout r t (i.app U) z := by
    refine (isPushout_appTop_of_isPullback sq).of_iso a U.topIso b V.topIso
      (by simp [r,f]) (by simp [t,j]) ?_ (by simp [z,g])
    rw [← Scheme.Hom.resLE_eq_morphismRestrict,Scheme.Hom.appTop,Scheme.Hom.resLE_app_top,
      Scheme.Hom.appLE_eq_app]
    simp [V]
  have hr : r.hom.FiniteType := by
    have hf : f.appTop.hom.FiniteType := by
      have ht := f.finiteType_appLE (isAffineOpen_top _) (V := f ⁻¹ᵁ ⊤) (isAffineOpen_top _) le_rfl
      rw [Scheme.Hom.appLE_eq_app] at ht
      exact ht
    have ha : a.inv.hom.FiniteType := .of_surjective _ (ConcreteCategory.bijective_of_isIso a.inv).2
    have hb : U.topIso.hom.hom.FiniteType :=
      .of_surjective _ (ConcreteCategory.bijective_of_isIso U.topIso.hom).2
    exact (hb.comp hf).comp ha
  exact ⟨hv,pushout_free r t _ z po hr⟩

theorem normal_base (e : k →+* K) (i : Y.S ⟶ X.S)
    (h : IsPullback i Y.toSpec X.toSpec (Spec.map (CommRingCat.ofHom e)))
    (hx : IsNormal X.S) : IsNormal Y.S := by
  refine ⟨fun _ => inferInstance,fun y => ?_⟩
  obtain ⟨U,hu,hy,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (i y))
  let V := i ⁻¹ᵁ U
  let z : V := ⟨y,hy⟩
  have : Nonempty (i ⁻¹ᵁ U) := ⟨z⟩
  obtain ⟨hv,hn,_⟩ := affine_base e i h hx U hu
  let R := Y.S.presheaf.stalk y
  let := Y.S.presheaf.algebra_section_stalk z
  let P := hv.primeIdealOf z
  have : IsLocalization P.asIdeal.primeCompl R := hv.isLocalization_stalk z
  exact isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors

end BCHM.Session3.Specialization
end
