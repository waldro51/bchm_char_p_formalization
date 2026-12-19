module

public import BCHM.Session1.BoundedTensor
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.TorsionFree

/-! # The geometric generic fibre in the absence of algebraic constants

We allow inseparability. Over the separable closure the tensor is a field,
since every monic factor would descend. Extending further to an algebraic
closure may introduce nilpotents but every non-nilpotent remains a unit.
-/

@[expose] public section
open Algebra Polynomial IntermediateField
open scoped Classical TensorProduct
noncomputable section
universe u
namespace BCHM.Bounded.GraphChange

variable {L F S K : Type u} [Field L] [Field F] [Field S] [Field K]
  [Algebra L F] [Algebra L S] [Algebra L K]

private lemma irreducible_map
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    {p : L[X]} (hm : p.Monic) (hp : Irreducible p) :
    Irreducible (p.map (algebraMap L F)) := by
  have h (q : F[X]) (hq : q.Monic) (hd : q ∣ p.map (algebraMap L F)) :
      ∃ r : L[X], r.map (algebraMap L F) = q :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i => ha _ (isIntegral_coeff_of_dvd p q hm hq hd i).isAlgebraic)
  have hi := Polynomial.map_injective (algebraMap L F) (algebraMap L F).injective
  apply (irreducible_of_monic (hm.map _) (fun he => hp.ne_one (hi
    (he.trans (Polynomial.map_one _).symm)))).mpr
  intro f g hf hg hfg
  obtain ⟨r,rfl⟩ := h _ hf ⟨_,hfg.symm⟩
  obtain ⟨s,rfl⟩ := h _ hg ⟨_,hfg.symm.trans (mul_comm _ _)⟩
  have hrs : p = r*s := hi (by rw [Polynomial.map_mul,hfg])
  rcases hp.isUnit_or_isUnit hrs with h' | h'
  · exact Or.inl (hf.eq_one_of_isUnit (h'.map (Polynomial.mapRingHom _)))
  · exact Or.inr (hg.eq_one_of_isUnit (h'.map (Polynomial.mapRingHom _)))

private lemma simple [Infinite L] [Algebra.IsSeparable L S] (x : F ⊗[L] S) :
    ∃ a : S, x ∈ Algebra.adjoin F {(1 : F) ⊗ₜ[L] a} := by
  have le {a b : S} (h : a ∈ L⟮b⟯) :
      Algebra.adjoin F {(1 : F) ⊗ₜ[L] a} ≤ Algebra.adjoin F {(1 : F) ⊗ₜ[L] b} := by
    change a ∈ L⟮b⟯.toSubalgebra at h
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsSeparable.isIntegral L b).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨p,rfl⟩ := h
    refine Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_)
    let t : S →ₐ[L] F ⊗[L] S := Algebra.TensorProduct.includeRight
    change t (aeval b p) ∈ Algebra.adjoin F {t b}
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap F]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  induction x using TensorProduct.inductionOn with
  | tmul f s =>
    refine ⟨s,?_⟩
    have h := (Algebra.adjoin F {(1 : F) ⊗ₜ[L] s}).mul_mem
      (Subalgebra.algebraMap_mem _ f) (Algebra.self_mem_adjoin_singleton _ _)
    simpa [Algebra.TensorProduct.algebraMap_apply] using h
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    obtain ⟨c,hc⟩ := Field.primitive_element_inf_aux L a b
    refine ⟨c,Subalgebra.add_mem _ (le ?_ ha) (le ?_ hb)⟩
    · rw [← hc]
      exact IntermediateField.subset_adjoin _ _ (by simp)
    · rw [← hc]
      exact IntermediateField.subset_adjoin _ _ (by simp)

private lemma separable [Infinite L] [Algebra.IsSeparable L S]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (x : F ⊗[L] S) : x = 0 ∨ IsUnit x := by
  obtain ⟨a,h⟩ := simple x
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,rfl⟩ := h
  let t : S →ₐ[L] F ⊗[L] S := Algebra.TensorProduct.includeRight
  let f := (minpoly L a).map (algebraMap L F)
  have h₀ : aeval (t a) f = 0 := by
    unfold f
    rw [Polynomial.aeval_map_algebraMap,Polynomial.aeval_algHom_apply,
      minpoly.aeval,map_zero]
  have hI : Irreducible f := irreducible_map ha (minpoly.monic
    (Algebra.IsSeparable.isIntegral L a)) (minpoly.irreducible (Algebra.IsSeparable.isIntegral L a))
  change aeval (t a) p = 0 ∨ IsUnit (aeval (t a) p)
  rcases hI.isCoprime_or_dvd p with ⟨u,v,h⟩ | ⟨v,rfl⟩
  · right
    have h' := congrArg (aeval (t a)) h
    rw [map_add,map_mul,map_mul,h₀,mul_zero,zero_add,map_one] at h'
    exact IsUnit.of_mul_eq_one_right _ h'
  · left
    rw [map_mul,h₀,zero_mul]

private lemma inseparable {E R : Type u} [Field E] [CommRing R] [Algebra E R]
    [Algebra E K] [IsPurelyInseparable E K] (h : ∀ a : R, a = 0 ∨ IsUnit a)
    (x : R ⊗[E] K) : IsUnit x ∨ IsNilpotent x := by
  obtain ⟨n,hn,y,hy⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct x
  rcases h y with rfl | hu
  · exact Or.inr ⟨n,by rw [← hy,map_zero]⟩
  · left
    have hu' := hu.map (algebraMap R (R ⊗[E] K))
    rw [hy] at hu'
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ] at hu'
    exact isUnit_of_mul_isUnit_right hu'

private theorem extension {E : Type u} [Field E] [Algebra L E] [Algebra E K] [IsScalarTower L E K]
    [Algebra.IsSeparable L E] [IsPurelyInseparable E K] [Infinite L]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (x : K ⊗[L] F) : IsUnit x ∨ IsNilpotent x := by
  let e := (Algebra.TensorProduct.cancelBaseChange L E E K F).symm.trans
    (Algebra.TensorProduct.comm E K (E ⊗[L] F))
  have h (y : E ⊗[L] F) : y = 0 ∨ IsUnit y := by
    let c := Algebra.TensorProduct.comm L F E
    obtain ⟨z,rfl⟩ := c.surjective y
    rcases separable ha z with rfl | hu
    · exact Or.inl (map_zero c)
    · exact Or.inr (hu.map c)
  rcases inseparable h (e x) with hu | ⟨n,hn⟩
  · exact Or.inl (by simpa using hu.map e.symm)
  · exact Or.inr ⟨n,e.injective (by rw [map_pow,hn,map_zero])⟩

theorem algebraic [Infinite L] [Algebra.IsAlgebraic L K]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (x : K ⊗[L] F) : IsUnit x ∨ IsNilpotent x :=
  extension (E := separableClosure L K) ha x

end BCHM.Bounded.GraphChange
end
end

/-! # Non-zero-divisors off the multiplication kernel -/

@[expose] public section
open Algebra
open scoped Classical TensorProduct
noncomputable section
universe u
namespace BCHM.Bounded.GraphChange

theorem coord_right {L F A R : Type u} [Field L] [Field F] [Algebra L F] [CommRing A]
    [CommRing R] [Algebra L A] [Algebra L R] {ι : Type u} (B : Module.Basis ι L F)
    (σ : A →ₐ[L] R) (x : A ⊗[L] F) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight B
      (Algebra.TensorProduct.map σ (AlgHom.id L F) x) i =
      σ (TensorProduct.equivFinsuppOfBasisRight B x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [map_smul]
  | add a b ha hb => simp [ha,hb]

private lemma nilpotent {L F A R : Type u} [Field L] [Field F] [Algebra L F] [CommRing A]
    [Field R] [Algebra L A] [Algebra L R] (σ : A →ₐ[L] R)
    (ha : ∀ a : A, IsUnit a ∨ IsNilpotent a) (x : A ⊗[L] F)
    (h : Algebra.TensorProduct.map σ (AlgHom.id L F) x = 0) : IsNilpotent x := by
  let B := Module.Free.chooseBasis L F
  let y := TensorProduct.equivFinsuppOfBasisRight B x
  have hn (i) : IsNilpotent (y i) := by
    have he := coord_right B σ x i
    rw [h,map_zero,Finsupp.zero_apply] at he
    exact (ha (y i)).resolve_left (fun hu => (hu.map σ).ne_zero he.symm)
  rw [← mem_nilradical, ← (TensorProduct.equivFinsuppOfBasisRight B).symm_apply_apply x,
    TensorProduct.equivFinsuppOfBasisRight_symm_apply]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [mem_nilradical]
  obtain ⟨n,hn⟩ := hn i
  refine ⟨n,?_⟩
  rw [Algebra.TensorProduct.tmul_pow,hn,TensorProduct.zero_tmul]

variable {L F : Type u} [Field L] [Field F] [Algebra L F]

private lemma extend_regular {K Ω A R : Type u}
    [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω]
    [CommRing A] [Algebra K A] [CommRing R]
    (σ : A →ₐ[K] Ω) (ha : ∀ a : A, IsUnit a ∨ IsNilpotent a)
    (φ : R →+* A ⊗[K] Ω) (hi : Function.Injective φ)
    (x y : R) (hx : ¬ IsNilpotent x) (h : x*y = 0) : y = 0 := by
  have hx' : Algebra.TensorProduct.map σ (AlgHom.id K Ω) (φ x) ≠ 0 := by
    intro hh
    obtain ⟨n,hn⟩ := nilpotent σ ha _ hh
    exact hx ⟨n,hi (by rw [map_pow,hn,map_zero])⟩
  have hy := geometric σ ha (φ x) (φ y) hx' (by rw [← map_mul,h,map_zero])
  exact hi (by rw [hy,map_zero])

private theorem diagonal_aux [Infinite L] (K Ω : Type u) [Field K] [IsAlgClosed K] [Field Ω]
    [Algebra L Ω] [Algebra F Ω] [IsScalarTower L F Ω] [Algebra L K] [Algebra K Ω]
    [IsScalarTower L K Ω] [Algebra.IsAlgebraic L K]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (x y : F ⊗[L] F) (hx : ¬ IsNilpotent x)
    (h : x*y = 0) : y = 0 := by
  let u : F →ₐ[L] Ω := IsScalarTower.toAlgHom L F Ω
  let A := K ⊗[L] F
  let σ : A →ₐ[K] Ω := AlgHom.liftEquiv L K F Ω u
  let ι := Algebra.TensorProduct.map (AlgHom.id L F) u
  let c := Algebra.TensorProduct.comm L F Ω
  let e := (Algebra.TensorProduct.cancelBaseChange L K K Ω F).symm.trans
    (Algebra.TensorProduct.comm K Ω A)
  have hi : Function.Injective ι := by
    intro a b hab
    let B := Module.Free.chooseBasis L F
    apply (TensorProduct.equivFinsuppOfBasisLeft B).injective
    apply Finsupp.ext
    intro i
    apply (show Function.Injective u from u.injective)
    unfold ι at hab
    rw [← tensor_coord_left,← tensor_coord_left,hab]
  exact extend_regular σ (algebraic ha) (e.toRingEquiv.toRingHom.comp
    (c.toRingEquiv.toRingHom.comp ι.toRingHom))
    (e.injective.comp (c.injective.comp hi)) x y hx h

/-- A function field with relatively algebraically closed constants has
a primary diagonal tensor product, including over imperfect constants. -/
theorem diagonal [Infinite L]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (x y : F ⊗[L] F) (hx : ¬ IsNilpotent x)
    (h : x*y = 0) : y = 0 :=
  letI : IsAlgClosed (algebraicClosure L (AlgebraicClosure F)) := IsAlgClosure.isAlgClosed L
  diagonal_aux (algebraicClosure L (AlgebraicClosure F)) (AlgebraicClosure F) ha x y hx h

end BCHM.Bounded.GraphChange
end
end

/-! Membership after a flat map to a local ring. -/

@[expose] public section
noncomputable section
open IsLocalRing
universe u
namespace BCHM.Bounded.GraphChange

theorem saturation {S R : Type u} [CommRing S] [CommRing R] [IsLocalRing R]
    (p : S →+* R) (hf : p.Flat) (I : Ideal S) (x : S) (h : p x ∈ I.map p) :
    ∃ s, IsUnit (p s) ∧ s*x ∈ I := by
  let P := (maximalIdeal R).comap p
  have : P.IsPrime := Ideal.comap_isPrime _ _
  let T := Localization.AtPrime P
  have hp (s : P.primeCompl) : IsUnit (p s) := notMem_maximalIdeal.mp s.property
  let f : T →+* R := IsLocalization.lift hp
  have he : f.comp (algebraMap S T) = p := RingHom.ext (IsLocalization.lift_eq hp)
  letI : Algebra S R := p.toAlgebra
  letI : Algebra T R := f.toAlgebra
  have : IsScalarTower S T R := IsScalarTower.of_algebraMap_eq fun x =>
    DFunLike.congr_fun he.symm x
  have : Module.Flat T R := (Module.flat_iff_of_isLocalization T P.primeCompl R).mpr hf
  have : IsLocalHom (algebraMap T R) := by
    constructor
    intro z hz
    obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    have h' := hz.mul ((IsLocalization.map_units T b).map (algebraMap T R))
    rw [← map_mul,IsLocalization.mk'_spec] at h'
    exact notMem_maximalIdeal.mpr (show IsUnit (p a) from
      (DFunLike.congr_fun he a) ▸ (show IsUnit (f (algebraMap S T a)) from h'))
  have : Module.FaithfullyFlat T R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J := I.map (algebraMap S T)
  have hJ : algebraMap S T x ∈ J := by
    rw [← J.comap_map_eq_self_of_faithfullyFlat (B := R)]
    change f (algebraMap S T x) ∈ J.map f
    unfold J
    rw [Ideal.map_map,he,← RingHom.comp_apply,he]
    exact h
  obtain ⟨s,hs,hs'⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl T I x).mp hJ
  exact ⟨s,hp ⟨s,hs⟩,hs'⟩

end BCHM.Bounded.GraphChange
end
end

/-! Extension of the primary diagonal property to all infinitesimal
neighbourhoods, by separating coefficients in the graded pieces. -/

@[expose] public section
noncomputable section
open Algebra
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange

variable {L F A R : Type u} [Field L] [Field F] [Algebra L F]
  [CommRing A] [Algebra L A] [CommRing R] [IsLocalRing R]
  {ι : Type u}

theorem coordinates (I : Ideal A) (B : Module.Basis ι L F) (x : A ⊗[L] F) :
    x ∈ I.map (algebraMap A (A ⊗[L] F)) ↔ ∀ i, TensorProduct.equivFinsuppOfBasisRight B x i ∈ I := by
  let c := TensorProduct.equivFinsuppOfBasisRight B (M := A)
  constructor
  · intro hx i
    have h (z : A ⊗[L] F) (hz : z ∈ I.map (algebraMap A (A ⊗[L] F))) :
        ∀ w : A ⊗[L] F, c (w*z) i ∈ I := by
      change z ∈ Submodule.span (A ⊗[L] F) ((algebraMap A (A ⊗[L] F)) '' (I : Set A)) at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a,ha,rfl⟩ := hz
        intro w
        induction w using TensorProduct.inductionOn with
        | tmul b t =>
          rw [Algebra.TensorProduct.algebraMap_apply,Algebra.TensorProduct.tmul_mul_tmul]
          change c ((b*a) ⊗ₜ[L] (t*1)) i ∈ I
          unfold c
          rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
          exact (I.restrictScalars L).smul_mem _ (Ideal.mul_mem_left I b ha)
        | add u v hu hv => rw [add_mul,map_add,Finsupp.add_apply]; exact I.add_mem hu hv
      | zero => simp
      | add x y _ _ hx hy =>
        intro w
        rw [mul_add,map_add,Finsupp.add_apply]
        exact I.add_mem (hx w) (hy w)
      | smul a x _ hx =>
        intro w
        rw [smul_eq_mul,← mul_assoc]
        exact hx _
    simpa [c] using h x hx 1
  · intro h
    rw [← c.symm_apply_apply x]
    unfold c
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    apply Ideal.sum_mem
    intro i _
    have ht := Ideal.mul_mem_right ((1:A) ⊗ₜ[L] B i) _ (Ideal.mem_map_of_mem
      (algebraMap A (A ⊗[L] F)) (h i))
    simpa using ht

private theorem separate (l : F →+* A) (ρ : A →ₐ[L] F)
    (hl : ∀ x, ρ (l x) = x) (n : ℕ)
    (a : A) (ha : a ∈ RingHom.ker ρ ^ n) (ha' : a ∉ RingHom.ker ρ ^ (n+1)) :
    ∃ r : A →ₗ[L] F, r a ≠ 0 ∧
    (∀ x ∈ RingHom.ker ρ ^ (n+1), r x = 0) ∧
    ∀ x y, y ∈ RingHom.ker ρ ^ n → r (x*y) = ρ x * r y := by
  let I := RingHom.ker ρ
  letI : Algebra F A := l.toAlgebra
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_le_ker_of_notMem
    (p := (I^(n+1)).restrictScalars F) ha'
  have hm (x y : A) (hy : y ∈ I^n) : u (x*y) = ρ x * u y := by
    have h : x-l (ρ x) ∈ I := by
      change ρ (x-l (ρ x)) = 0
      rw [map_sub,hl,sub_self]
    have h' : (x-l (ρ x))*y ∈ I^(n+1) :=
      by rw [pow_succ']; exact Ideal.mul_mem_mul h hy
    have hz : u ((x-l (ρ x))*y) = 0 := hu' h'
    rw [sub_mul,map_sub,sub_eq_zero] at hz
    exact hz.trans (u.map_smul (ρ x) y)
  let P := (I^n).restrictScalars L
  let v : P →ₗ[L] F := {
    toFun := fun z => u z.val
    map_add' := fun _ _ => map_add u _ _
    map_smul' := by
      intro c z
      change u (c • z.val) = c • u z.val
      rw [Algebra.smul_def,hm _ _ z.property,ρ.commutes,Algebra.smul_def] }
  obtain ⟨r,hr⟩ := v.exists_extend
  have he (x) (hx : x ∈ I^n) : r x = u x := DFunLike.congr_fun hr ⟨x,hx⟩
  refine ⟨r,by rw [he a ha]; exact hu,fun x hx => ?_,fun x y hy => ?_⟩
  · rw [he _ (Ideal.pow_le_pow_right (Nat.le_succ n) hx)]
    exact hu' hx
  · rw [he _ (Ideal.mul_mem_left _ x hy),he _ hy,hm x y hy]

end BCHM.Bounded.GraphChange
end
end

/-! Descent along the coefficient extension on all primary jets. -/
@[expose] public section
noncomputable section
open Algebra IsLocalRing
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange

variable {L F A R : Type u} [Field L] [Field F] [Algebra L F]
  [CommRing A] [Algebra L A] [CommRing R] [IsLocalRing R]
  {ι : Type u}

private lemma coord_linear (B : Module.Basis ι L F) (f : A →ₗ[L] F)
    (x : A ⊗[L] F) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight B
      (TensorProduct.map f (LinearMap.id : F →ₗ[L] F) x) i =
      f (TensorProduct.equivFinsuppOfBasisRight B x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp
  | add a b ha hb => simp [ha,hb]

private lemma compute (ρ : A →ₐ[L] F) (B : Module.Basis ι L F) (f : A →ₗ[L] F)
    (I : Ideal A) (h : ∀ x y, y ∈ I → f (x*y) = ρ x * f y)
    (x y : A ⊗[L] F) (hy : y ∈ I.map (algebraMap A (A ⊗[L] F))) :
    TensorProduct.map f (LinearMap.id : F →ₗ[L] F) (x*y) =
      Algebra.TensorProduct.map ρ (AlgHom.id L F) x *
        TensorProduct.map f (LinearMap.id : F →ₗ[L] F) y := by
  have hc := (coordinates I B y).mp hy
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [add_mul,map_add,map_add,add_mul,hx,hz]
  | tmul a b =>
    rw [← (TensorProduct.equivFinsuppOfBasisRight B).symm_apply_apply y,
      TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    simp only [Finsupp.sum,Finset.mul_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.TensorProduct.tmul_mul_tmul,TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,AlgHom.id_apply,LinearMap.id_apply,h _ _ (hc i)]

theorem primary_power [Infinite L]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (l : F →+* A) (ρ : A →ₐ[L] F) (hl : ∀ x, ρ (l x) = x)
    (x y : A ⊗[L] F) (hx : ¬ IsNilpotent (Algebra.TensorProduct.map ρ (AlgHom.id L F) x))
    (n : ℕ) (h : x*y ∈ (RingHom.ker ρ ^ n).map (algebraMap A (A ⊗[L] F))) :
    y ∈ (RingHom.ker ρ ^ n).map (algebraMap A (A ⊗[L] F)) := by
  let B := Module.Free.chooseBasis L F
  let I := RingHom.ker ρ
  let c := TensorProduct.equivFinsuppOfBasisRight B (M := A)
  induction n with
  | zero => exact (coordinates _ B y).mpr fun i => by simp
  | succ n ih =>
    have hy := ih (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_succ n)) h)
    refine (coordinates _ B y).mpr fun i => ?_
    by_contra he
    obtain ⟨f,hf,hf',hf''⟩ := separate l ρ hl n (c y i) ((coordinates _ B _).mp hy i) he
    let t := TensorProduct.map f (LinearMap.id : F →ₗ[L] F)
    have hz : t (x*y) = 0 := by
      apply (TensorProduct.equivFinsuppOfBasisRight B).injective
      apply Finsupp.ext
      intro j
      rw [map_zero,Finsupp.zero_apply,coord_linear]
      exact hf' _ ((coordinates _ B _).mp h j)
    have he' : t y = 0 := diagonal ha _ _ hx ((compute ρ B f (I^n) hf'' x y hy).symm.trans hz)
    exact hf (by unfold t at he'; unfold c; rw [← coord_linear B f,he',map_zero,Finsupp.zero_apply])

theorem descend_power [Infinite L]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (l : F →+* A) (ρ : A →ₐ[L] F) (hl : ∀ x, ρ (l x) = x)
    (p : (A ⊗[L] F) →+* R) (hp : p.Flat)
    (hloc : ∀ a, ρ a = 0 → p (algebraMap A (A ⊗[L] F) a) ∈ maximalIdeal R)
    (n : ℕ) (y : A ⊗[L] F)
    (h : p y ∈ (RingHom.ker ρ ^ n).map (p.comp (algebraMap A (A ⊗[L] F)))) :
    y ∈ (RingHom.ker ρ ^ n).map (algebraMap A (A ⊗[L] F)) := by
  rw [← Ideal.map_map] at h
  obtain ⟨x,hx,hxy⟩ := saturation p hp _ _ h
  refine primary_power ha l ρ hl x y ?_ n hxy
  rintro ⟨m,hm⟩
  let B := Module.Free.chooseBasis L F
  rw [← map_pow] at hm
  have hI : x^m ∈ (RingHom.ker ρ).map (algebraMap A (A ⊗[L] F)) := by
    refine (coordinates _ B _).mpr fun i => ?_
    rw [RingHom.mem_ker,← coord_right B ρ,hm,map_zero,Finsupp.zero_apply]
  have hle : ((RingHom.ker ρ).map (algebraMap A (A ⊗[L] F))).map p ≤ maximalIdeal R := by
    rw [Ideal.map_map]
    exact Ideal.map_le_iff_le_comap.mpr (fun a h => hloc a h)
  exact notMem_maximalIdeal.mpr (hx.pow m) (by rw [← map_pow]; exact hle (Ideal.mem_map_of_mem p hI))

end BCHM.Bounded.GraphChange
end
end

/-! Extending the parameter ring to all constants is again a partial
localization of the tensor product of the two function fields. -/
@[expose] public section
noncomputable section
open Algebra
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange

variable {k F L A R : Type u} [Field k] [Field F] [Field L] [Algebra k F]
  [Algebra k L] [CommRing A] [CommRing R]

theorem tensor_hom (k : Type u) [Field k] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (a : A →+* R) (b : B →+* R)
    (h : ∀ x, a (algebraMap k A x) = b (algebraMap k B x)) :
    ∃ f : (A ⊗[k] B) →+* R, ∀ x y, f (x ⊗ₜ[k] y) = a x * b y := by
  letI : Algebra k R := (a.comp (algebraMap k A)).toAlgebra
  let u : A →ₐ[k] R := { a with commutes' := fun _ => rfl }
  let v : B →ₐ[k] R := { b with commutes' := fun x => (h x).symm }
  exact ⟨(Algebra.TensorProduct.lift u v (fun _ _ => mul_comm _ _)).toRingHom,
    fun _ _ => rfl⟩

theorem common (l : F →+* A) (u : L →+* A) (t : F ⊗[k] L →+* A)
    (h : ∀ x y, t (x ⊗ₜ[k] y) = l x * u y) (c : k) :
    l (algebraMap k F c) = u (algebraMap k L c) := by
  have he := congrArg t (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := F) (B := L) c)
  simpa only [h,map_one,mul_one,one_mul] using he

theorem extension_tensor [Algebra L F] [IsScalarTower k L F] [Algebra L A]
    (l : F →+* A) (t : F ⊗[k] L →+* A)
    (h : ∀ x y, t (x ⊗ₜ[k] y) = l x * algebraMap L A y)
    (hf : ∀ a : A, ∃ z s, IsUnit (t s) ∧ a * t s = t z) :
    ∃ f : F ⊗[k] F →+* (A ⊗[L] F),
      (∀ x y, f (x ⊗ₜ[k] y) = algebraMap A _ (l x) * Algebra.TensorProduct.includeRight y) ∧
      ∀ a, ∃ z s, IsUnit (f s) ∧ a * f s = f z := by
  let i := algebraMap A (A ⊗[L] F)
  let j := (Algebra.TensorProduct.includeRight : F →ₐ[L] A ⊗[L] F).toRingHom
  have he (c : L) : i (algebraMap L A c) = j (algebraMap L F c) :=
    Algebra.TensorProduct.tmul_one_eq_one_tmul c
  obtain ⟨f,hf'⟩ := tensor_hom k (i.comp l) j (fun c => by
    rw [RingHom.comp_apply,common l _ t h,he,IsScalarTower.algebraMap_apply k L F])
  have hmem (z) : i (t z) ∈ f.range := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact ⟨x ⊗ₜ[k] algebraMap L F y,by rw [hf',h,map_mul,he]; rfl⟩
    | add x y hx hy => rw [map_add,map_add]; exact f.range.add_mem hx hy
  refine ⟨f,hf',?_⟩
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨z,s,hs,hz⟩ := hf x
    obtain ⟨z',hz'⟩ := hmem z
    obtain ⟨s',hs'⟩ := hmem s
    have hxy : x ⊗ₜ[L] y = i x * j y := by simp [i,j]
    have hj : j y = f ((1:F) ⊗ₜ[k] y) := by simp [hf']
    refine ⟨z'*((1:F) ⊗ₜ[k] y),s',hs'.symm ▸ hs.map i,?_⟩
    rw [hxy,hs',mul_right_comm,← map_mul,hz,map_mul,hz',hj]
  | add x y hx hy =>
    obtain ⟨a,b,hb,hx⟩ := hx
    obtain ⟨c,d,hd,hy⟩ := hy
    refine ⟨a*d+c*b,b*d,by rw [map_mul]; exact hb.mul hd,?_⟩
    rw [map_mul,add_mul,← mul_assoc,hx,mul_comm (f b),← mul_assoc,hy,map_add,map_mul,map_mul]

theorem injective [IsDomain A] [Nontrivial R] (p : A →+* R) (h : p.Flat) :
    Function.Injective p := by
  letI : Algebra A R := p.toAlgebra
  have : Module.Flat A R := h
  exact FaithfulSMul.algebraMap_injective A R

end BCHM.Bounded.GraphChange
end
end

/-! Descending the actual subspace of sections, after extending the
coefficient field. -/
@[expose] public section
noncomputable section
open Algebra IsLocalRing
open scoped TensorProduct Classical
universe u
namespace BCHM.Bounded.GraphChange

variable {L F A R : Type u} [Field L] [Field F] [Algebra L F]
  [CommRing A] [Algebra L A] [CommRing R] [IsLocalRing R]

theorem powered [Infinite L]
    (ha : ∀ x : F, IsAlgebraic L x → x ∈ Set.range (algebraMap L F))
    (l : F →+* A) (ρ : A →ₐ[L] F) (hl : ∀ x, ρ (l x) = x)
    (p : (A ⊗[L] F) →+* R) (hp : p.Flat)
    (hloc : ∀ a, ρ a = 0 → p (algebraMap A (A ⊗[L] F) a) ∈ maximalIdeal R)
    (n : ℕ) (D : Set A) (hzero : (0:A) ∈ D) (hadd : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D)
    (s : Finset F) (b : F → F)
    (hb : ∀ i ∈ s, ∀ c : L, l (b i) * algebraMap L A c ∈ D)
    (h : p (∑ a ∈ s, l (b a) ⊗ₜ[L] a) ∈
      (RingHom.ker ρ ^ n).map (p.comp (algebraMap A (A ⊗[L] F)))) :
    p (∑ a ∈ s, l (b a) ⊗ₜ[L] a) ∈ (Ideal.span (D ∩ ((RingHom.ker ρ ^ n : Ideal A) : Set A))).map
      (p.comp (algebraMap A (A ⊗[L] F))) := by
  let B := Module.Free.chooseBasis L F
  let z := ∑ a ∈ s, l (b a) ⊗ₜ[L] a
  have h' := descend_power ha l ρ hl p hp hloc n z h
  rw [← Ideal.map_map]
  refine Ideal.mem_map_of_mem p ((coordinates _ B _).mpr fun i => Ideal.subset_span
    ⟨?_,(coordinates _ B _).mp h' i⟩)
  have hsum (s : Finset F) (h : ∀ a ∈ s, ∀ c : L, l (b a)*algebraMap L A c ∈ D) :
      TensorProduct.equivFinsuppOfBasisRight B (∑ a ∈ s,l (b a) ⊗ₜ[L] a) i ∈ D := by
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert a s hs ih =>
      rw [Finset.sum_insert hs,map_add,Finsupp.add_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,Algebra.smul_def,mul_comm]
      exact hadd _ (h _ (Finset.mem_insert_self ..) _) _
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
  exact hsum _ hb

end BCHM.Bounded.GraphChange
end
end
