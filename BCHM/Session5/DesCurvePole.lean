module

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Positivity
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import BCHM.Session5.DesExceptionSign
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Linear independence over a rational function field, detected by
the common reductions of polynomial relations at zero. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
universe u
namespace BCHM.NV.Cutting
variable {k L : Type u} [Field k] [Field L] [Algebra k L]
    {ι : Type*} [Fintype ι]

lemma independentPole (z : L) (hz : z ≠ 0) (b : ι → L)
    (h : ∀ p : ι → k[X], ∑ i, aeval z (p i) * b i = 0 → ∀ i, (p i).coeff 0 = 0) :
    LinearIndependent (IntermediateField.adjoin k ({z} : Set L)) b := by
  let R := Algebra.adjoin k ({z} : Set L)
  suffices LinearIndependent R b from this.localization _ R⁰
  have hall (m : ℕ) (p : ι → k[X]) (hp : ∑ i, aeval z (p i) * b i = 0) :
      ∀ i, (p i).coeff m = 0 := by
    induction m generalizing p with
    | zero => exact h p hp
    | succ n ih =>
      let q (i) := divX (p i)
      have eq (i) : z * aeval z (q i) = aeval z (p i) := by
        have e := congrArg (aeval z) (X_mul_divX_add (p i))
        simpa [h p hp i] using e
      have hq : ∑ i, aeval z (q i) * b i = 0 := by
        apply mul_left_cancel₀ hz
        rw [mul_zero,Finset.mul_sum]
        simp only [← mul_assoc,eq,hp]
      intro i
      simpa [q,coeff_divX] using ih q hq i
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  have hr (i) : (w i).val ∈ (aeval z : k[X] →ₐ[k] L).range :=
    (Algebra.adjoin_singleton_eq_range_aeval k z).le (w i).property
  choose p hp using hr
  change ∀ i, aeval z (p i) = (w i).val at hp
  have h' : ∑ i, aeval z (p i) * b i = 0 := by
    simp only [hp]
    exact hw
  intro i
  have hp' : p i = 0 := by ext n; rw [hall n p h' i,coeff_zero]
  exact Subtype.ext ((hp i).symm.trans (by rw [hp',map_zero];rfl))

end BCHM.NV.Cutting
end

/-! Local lengths measured over the ground field. -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.Cutting
variable (k R : Type u) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]

lemma fieldLength : ∀ (M : Type u) [AddCommGroup M] [Module R M] (_ : IsFiniteLength R M)
      [Module k M] [IsScalarTower k R M],
      Module.length k M = Module.length R M * Module.length k (ResidueField R) := by
  intro M _ _ hm
  induction hm with
  | @of_subsingleton M _ _ _ =>
    intro _ _
    have h₁ : Module.length k M = 0 := Module.length_eq_zero_iff.mpr ‹Subsingleton M›
    have h₂ : Module.length R M = 0 := Module.length_eq_zero_iff.mpr ‹Subsingleton M›
    rw [h₁,h₂,zero_mul]
  | @of_simple_quotient M _ _ P hsimp _ ih =>
    intro _ _
    have he : Module.length k (M ⧸ P) = Module.length k (ResidueField R) := by
      obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
      obtain rfl : I = maximalIdeal R := eq_maximalIdeal hI
      exact (e.restrictScalars k).length_eq
    rw [Module.length_eq_add_of_exact (P.subtype.restrictScalars k) (P.mkQ.restrictScalars k)
      P.subtype_injective P.mkQ_surjective (LinearMap.exact_subtype_mkQ P),
      Module.length_eq_add_of_exact P.subtype P.mkQ P.subtype_injective P.mkQ_surjective
        (LinearMap.exact_subtype_mkQ P), ih, he, Module.length_eq_one_iff.mpr hsimp,
        add_mul,one_mul]

lemma jetLength [IsDomain R] [IsDiscreteValuationRing R]
    [Module.Finite k (ResidueField R)] (e : ℕ) :
    Module.Finite k (R ⧸ maximalIdeal R ^ e) ∧
      Module.finrank k (R ⧸ maximalIdeal R ^ e) = e * Module.finrank k (ResidueField R) := by
  have hd := IsDiscreteValuationRing.length_quotient_pow_maximalIdeal R e
  have hf := Module.length_ne_top_iff.mp (ne_of_eq_of_ne hd (ENat.natCast_ne_top e))
  have he := fieldLength k R _ hf
  rw [hd,Module.length_eq_finrank k (ResidueField R)] at he
  have hn : Module.length k (R ⧸ maximalIdeal R ^ e) ≠ ⊤ := by
    rw [he,← Nat.cast_mul]
    exact ENat.natCast_ne_top _
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hn)).1
  have : Module.Finite k (R ⧸ maximalIdeal R ^ e) := inferInstance
  rw [Module.length_eq_finrank] at he
  exact ⟨this,by exact_mod_cast he⟩

end BCHM.NV.Cutting
end

/-! Bounding a simultaneous space of jets by the degree of a finite
extension of the rational function field. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
universe u
namespace BCHM.NV.Cutting
variable {k A K : Type u} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]

lemma jetMapBound {ι : Type*} [Fintype ι] {R : ι → Type u}
    [∀ i, CommRing (R i)] [∀ i, Algebra k (R i)]
    (I : ∀ i, Ideal (R i)) [∀ i, Module.Finite k (R i ⧸ I i)]
    (s : A →ₐ[k] K) (v : ∀ i, A →ₐ[k] R i) (u : ∀ i, R i →ₐ[k] K)
    (hu : ∀ i, Function.Injective (u i)) (hc : ∀ i a, u i (v i a) = s a)
    (hs : ∀ b : ∀ i, R i ⧸ I i, ∃ a, ∀ i, Ideal.Quotient.mk (I i) (v i a) = b i)
    (z : K) (hz : z ≠ 0) (ht : ∀ i, ∃ t ∈ I i, u i t = z)
    [Module.Finite (IntermediateField.adjoin k ({z} : Set K)) K] :
    ∑ i, Module.finrank k (R i ⧸ I i) ≤
      Module.finrank (IntermediateField.adjoin k ({z} : Set K)) K := by
  let Q := ∀ i, R i ⧸ I i
  let B := Module.finBasis k Q
  choose b hb using fun j => hs (B j)
  have hi : LinearIndependent (IntermediateField.adjoin k ({z} : Set K)) (s ∘ b) := by
    apply independentPole z hz (k:=k)
    intro p hp
    apply Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => (p j).coeff 0)
    ext i
    obtain ⟨t,ht,hz'⟩ := ht i
    have he : ∑ j, aeval t (p j) * v i (b j) = 0 := by
      apply hu i
      simp only [map_sum,map_mul,← aeval_algHom_apply,hz',hc,map_zero]
      exact hp
    let f := Ideal.Quotient.mkₐ k (I i)
    have hf (j) : f (aeval t (p j)) = algebraMap k _ ((p j).coeff 0) := by
      have h₁ := congrArg f (congrArg (aeval t) (X_mul_divX_add (p j)))
      have h₀ : f t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ht
      simpa only [map_add,map_mul,aeval_X,aeval_C,h₀,zero_mul,zero_add,AlgHom.commutes] using h₁.symm
    have hh := congrArg f he
    simp only [map_sum,map_mul,hf,map_zero] at hh
    rw [Finset.sum_apply]
    change ∑ j, (p j).coeff 0 • (B j i) = 0
    simp only [Algebra.smul_def,← hb]
    exact hh
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  rw [← Module.finrank_pi_fintype]
  exact hh

end BCHM.NV.Cutting
end

/-! Simultaneous lifting of jets on an affine open. -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
universe u
namespace BCHM.NV.Cutting
variable {A R : Type u} [CommRing A] [CommRing R] [IsLocalRing R]

lemma inverseJet (f : A →+* R) (hf : Function.Surjective ((residue R).comp f))
    (e : ℕ) (d : A) (hd : IsUnit (f d)) :
    ∃ b : A, Ideal.Quotient.mk (maximalIdeal R ^ e) (f (d*b)) = 1 := by
  obtain ⟨a,ha⟩ := hf ((residue R (f d))⁻¹)
  let t := 1-d*a
  have ht : f t ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp only [t,map_sub,map_one,map_mul,show residue R (f a) = _ from ha,
      mul_inv_cancel₀ ((residue_ne_zero_iff_isUnit _).mpr hd),sub_self]
  have h := one_sub_dvd_one_sub_pow t e
  have h' : d ∣ 1-t^e := dvd_trans (show d ∣ 1-t by simp [t]) h
  obtain ⟨b,hb⟩ := h'
  refine ⟨b,?_⟩
  rw [← hb,map_sub,map_one,map_pow,map_sub,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow ht e),sub_zero]

variable {ι : Type*} [Fintype ι] {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]

lemma jetsOnAffine (e : ι → ℕ) (f : ∀ i, A →+* S i)
    (hf : ∀ i, Function.Surjective ((residue (S i)).comp (f i)))
    (hd : ∀ i (s : S i), ∃ x y : A, IsUnit (f i y) ∧ s * f i y = f i x)
    (hs : ∀ i j, i ≠ j → ∃ a, IsUnit (f i a) ∧ f j a ∈ maximalIdeal (S j))
    (b : ∀ i, S i ⧸ maximalIdeal (S i) ^ e i) :
    ∃ a, ∀ i, Ideal.Quotient.mk (maximalIdeal (S i) ^ e i) (f i a) = b i := by
  let q (i) := Ideal.Quotient.mk (maximalIdeal (S i) ^ e i)
  have aux (i) : ∃ a, q i (f i a) = b i ∧ ∀ j, i ≠ j → q j (f j a) = 0 := by
    choose t ht ht' using fun j : {j // i ≠ j} => hs i j.val j.property
    let d := ∏ j, t j ^ e j.val
    have hu : IsUnit (f i d) := by
      unfold d
      rw [map_prod]
      exact IsUnit.prod_univ_iff.mpr fun j => by rw [map_pow]; exact (ht j).pow _
    have hz (j) (hne : i ≠ j) : q j (f j d) = 0 := by
      unfold d
      rw [map_prod,map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨j,hne⟩ : {j // i ≠ j}))
      rw [map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (ht' ⟨j,hne⟩) (e j))
    obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective (b i)
    obtain ⟨x,y,hy,hxy⟩ := hd i w
    obtain ⟨z,hz'⟩ := inverseJet (f i) (hf i) (e i) (y*d) (by rw [map_mul]; exact hy.mul hu)
    refine ⟨x*(d*z),?_,fun j hj => ?_⟩
    · rw [map_mul,← hxy,mul_assoc,← map_mul,← mul_assoc,map_mul,show q i _ = 1 from hz',
        mul_one]
      exact hw
    rw [map_mul,map_mul,map_mul,map_mul,hz j hj,zero_mul,mul_zero]
  choose a ha h using aux
  refine ⟨∑ i, a i,fun i => ?_⟩
  rw [map_sum,map_sum,Finset.sum_eq_single i]
  · exact ha i
  · exact fun j _ hn => h j i hn
  · simp

end BCHM.NV.Cutting
end

/-! The degree bound on an affine open of a parametrized curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.Cutting
open Session1
variable {k : Type u} [Field k] {X : Variety k}
attribute [local instance] Variety.scalars

lemma affineApprox {Y : Scheme.{u}} {U : Y.Opens} (hu : IsAffineOpen U)
    {ι : Type*} [Fintype ι] (x : ι → U) (hi : Function.Injective x)
    (hc : ∀ i, IsClosed ({(x i).val} : Set Y))
    (e : ι → ℕ) (b : ∀ i, Y.presheaf.stalk (x i).val ⧸ maximalIdeal _ ^ e i) :
    ∃ a : Γ(Y,U), ∀ i, Ideal.Quotient.mk (maximalIdeal _ ^ e i)
      (Y.presheaf.germ U (x i).val (x i).property a) = b i := by
  let f (i) := (Y.presheaf.germ U (x i).val (x i).property).hom
  let P (i) := (hu.primeIdealOf (x i)).asIdeal
  have hm (i) : (P i).IsMaximal := hu.primeIdealOf_isMaximal_of_isClosed _ (hc i)
  have hun (i) (t : Γ(Y,U)) : IsUnit (f i t) ↔ t ∉ P i :=
    (Y.mem_basicOpen' t (x i)).symm.trans (hu.mem_basicOpen_iff_notMem_primeIdealOf _ _)
  have hmem (i) (t : Γ(Y,U)) : f i t ∈ maximalIdeal _ ↔ t ∈ P i := by
    rw [← not_iff_not,notMem_maximalIdeal,hun]
  have hd (i) (s : Y.presheaf.stalk (x i).val) :
      ∃ a d, IsUnit (f i d) ∧ s * f i d = f i a := by
    have : IsLocalization (P i).primeCompl (Y.presheaf.stalk (x i).val) :=
      hu.isLocalization_stalk (x i)
    obtain ⟨⟨a,d⟩,he⟩ := IsLocalization.surj (P i).primeCompl s
    exact ⟨a,d.val,(hun _ _).mpr d.property,he⟩
  refine jetsOnAffine e f ?_ hd ?_ b
  · intro i t
    obtain ⟨s,rfl⟩ := residue_surjective t
    obtain ⟨a,d,hd,he⟩ := hd i s
    letI := Ideal.Quotient.field (P i)
    have hne := mt Ideal.Quotient.eq_zero_iff_mem.mp ((hun _ _).mp hd)
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (P i) d)⁻¹
    have h1 : f i (d*y-1) ∈ maximalIdeal _ := by
      rw [hmem,← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_one,hy,
        mul_inv_cancel₀ hne,sub_self]
    rw [← residue_eq_zero_iff,map_sub,map_one,map_sub,map_one,sub_eq_zero] at h1
    refine ⟨a*y,?_⟩
    rw [RingHom.comp_apply,map_mul,← he,mul_assoc,← map_mul,map_mul,h1,mul_one]
  intro i j hne
  have hn : ¬ P j ≤ P i := by
    intro h
    have he : hu.primeIdealOf (x j) = hu.primeIdealOf (x i) :=
      PrimeSpectrum.ext ((hm j).eq_of_le (hm i).isPrime.ne_top h)
    apply hne
    apply hi
    exact Subtype.ext (by rw [← hu.fromSpec_primeIdealOf (x j),he,hu.fromSpec_primeIdealOf])
  obtain ⟨a,ha,hb⟩ := Set.not_subset.mp hn
  exact ⟨a,(hun _ _).mpr hb,(hmem _ _).mpr ha⟩

lemma orderJet (C : Curve X) (P : Prime C.T) (z : C.T.F)
    (hz : z ≠ 0) (hp : 0 ≤ ord P z) :
    ∃ t ∈ maximalIdeal (C.T.S.presheaf.stalk P.val) ^ (ord P z).toNat,
      algebraMap (C.T.S.presheaf.stalk P.val) C.T.F t = z := by
  have := primeStalkDVR C.normal P
  obtain ⟨t,rfl⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x:=P.val) z).mpr hp
  obtain ⟨w,hw⟩ := IsDiscreteValuationRing.exists_irreducible (C.T.S.presheaf.stalk P.val)
  have ht : t ≠ 0 := fun h => hz (by rw [h,map_zero])
  obtain ⟨n,u,he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hw
  refine ⟨t,?_,rfl⟩
  rw [ord,Scheme.ord_algebraMap_eq_of_eq_unit_mul_pow t u hw n he,Int.toNat_natCast,he]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (show w ∈ maximalIdeal _ by
    rw [mem_maximalIdeal,mem_nonunits_iff]; exact hw.not_isUnit) n)


abbrev stalkScalar (X : Variety k) (x : X.S) : Algebra k (X.S.presheaf.stalk x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop ≫ X.S.presheaf.germ ⊤ x trivial).hom.toAlgebra

def stalkInclusion (X : Variety k) (x : X.S) :
    letI := stalkScalar X x
    X.S.presheaf.stalk x →ₐ[k] X.F :=
  letI := stalkScalar X x
  { algebraMap (X.S.presheaf.stalk x) X.F with
    commutes' c := X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x)
      (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) }

set_option maxHeartbeats 1000000 in
lemma affineDegreeBound (C : Curve X) (z : C.T.F) (hz : z ≠ 0)
    [Module.Finite (IntermediateField.adjoin k ({z} : Set C.T.F)) C.T.F]
    {U : C.T.S.Opens} (hu : IsAffineOpen U)
    (s : Finset (Prime C.T)) (hs : ∀ P ∈ s, P.val ∈ U)
    (hp : ∀ P ∈ s, 0 ≤ ord P z) :
    ∑ P ∈ s, fieldDegree C.T P * (ord P z).toNat ≤
      Module.finrank (IntermediateField.adjoin k ({z} : Set C.T.F)) C.T.F := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨P,hP⟩ := hn
  have : Nonempty U := ⟨⟨_,hs _ hP⟩⟩
  have := isProper_of_isProjectiveMorphism C.T.toSpec C.proper
  let X := C.T
  let x (i : s) : U := ⟨i.val.val,hs _ i.property⟩
  have hi : Function.Injective x := fun i j h => Subtype.ext (Subtype.ext (congrArg (fun y : U => y.val) h))
  let e (i : s) := (ord i.val z).toNat
  let R (i : s) := X.S.presheaf.stalk (x i).val
  letI : ∀ i, Algebra k (R i) := fun i => stalkScalar X (x i).val
  let I (i) := maximalIdeal (R i) ^ e i
  have hlen (i : s) : Module.Finite k (R i ⧸ I i) ∧
      Module.finrank k (R i ⧸ I i) = fieldDegree C.T i.val * (ord i.val z).toNat := by
    have : IsDiscreteValuationRing (R i) := primeStalkDVR C.normal i.val
    have : Module.Finite k (ResidueField (R i)) :=
      residueFinite C.T i.val.val (curve_prime_closed C i.val)
    rw [mul_comm]
    exact jetLength k (R i) (e i)
  have : ∀ i, Module.Finite k (R i ⧸ I i) := fun i => (hlen i).1
  let a := X.toSpec.appLE ⊤ U (by simp)
  let g := a.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  letI : Algebra k Γ(X.S,U) := g.toAlgebra
  let v (i : s) : Γ(X.S,U) →ₐ[k] R i :=
    { (X.S.presheaf.germ U (x i).val (x i).property).hom with
      commutes' c := X.S.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top))
        _ (x i).property (X.toSpec.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) }
  let u (i : s) : R i →ₐ[k] X.F := stalkInclusion X (x i).val
  let b := (u ⟨P,hP⟩).comp (v ⟨P,hP⟩)
  have hall (i t) : u i (v i t) = X.S.germToFunctionField U t :=
    X.S.algebraMap_germ_eq_germToFunctionField (x i).property t
  rw [← Finset.sum_attach]
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => (hlen i).2.symm)))
    (jetMapBound I b v u ?_ ?_ ?_ z hz ?_)
  · exact fun i => FaithfulSMul.algebraMap_injective (R i) X.F
  · exact fun i t => (hall i t).trans (hall ⟨P,hP⟩ t).symm
  · exact affineApprox hu x hi (fun i => curve_prime_closed C i.val) e
  · exact fun i => orderJet C i.val z hz (hp _ i.property)

end BCHM.NV.Cutting
end

/-! A finite set of trivializations and a uniform bound for the degree
of the corresponding line bundle on curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.Cutting
open Session1
variable {k : Type u} [Field k] {X : Variety k} {D : Divisor X}
attribute [local instance] Variety.scalars

structure Atlas (D : Divisor X) (q : X.S) where
  ι : Type u
  [fin : Fintype ι]
  U : ι → X.S.Opens
  t : ι → X.F
  frame : X.F
  trivial : LocalEquation D q frame
  affine : ∀ i, IsAffineOpen (U i)
  contains : ∀ i, q ∈ U i
  covers : ∀ y, q ⤳ y → ∃ i, y ∈ U i
  eqn : ∀ i, EquationOn D (U i) (t i)

attribute [instance] Atlas.fin

lemma atlasExists (hd : Cartier D) (q : X.S) : Nonempty (Atlas D q) := by
  obtain ⟨V,t,hq,ht⟩ := hd q
  have hall (y : X.S) : ∃ (U : X.S.Opens) (t : X.F), IsAffineOpen U ∧ y ∈ U ∧ EquationOn D U t := by
    obtain ⟨O,t,hy,ht,he⟩ := hd y
    obtain ⟨U,hu,hy,hU⟩ := exists_isAffineOpen_mem_and_subset hy
    exact ⟨U,t,hu,hy,ht,fun P h => he P (hU h)⟩
  choose U a hu hy he using hall
  have := X.compact
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set X.S))
    (fun i => (U i).isOpen) fun y _ => Set.mem_iUnion.mpr ⟨y,hy y⟩
  let J := s.filter fun i => q ∈ U i
  refine ⟨⟨J,fun i => U i.val,fun i => a i.val,t,⟨V,hq,ht⟩,fun _ => hu _,
    fun i => (Finset.mem_filter.mp i.property).2,fun y h => ?_,fun _ => he _⟩⟩
  obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨⟨i,Finset.mem_filter.mpr ⟨hi,h.mem_open (U i).isOpen hyi⟩⟩,hyi⟩

def Small (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (z : K) (d : ℕ) : Prop :=
  IsAlgebraic k z ∨ (Module.Finite (IntermediateField.adjoin k ({z} : Set K)) K ∧
    Module.finrank (IntermediateField.adjoin k ({z} : Set K)) K ≤ d)

lemma smallBound (C : Curve X) (z : C.T.F) (hz : z ≠ 0) {d : ℕ} (h : Small k z d)
    {U : C.T.S.Opens} (hu : IsAffineOpen U)
    (s : Finset (Prime C.T)) (hs : ∀ P ∈ s, P.val ∈ U) :
    ∑ P ∈ s, (fieldDegree C.T P : ℝ) * (ord P z : ℝ) ≤ d := by
  rcases h with h|⟨hfin,hb⟩
  · refine le_trans (Finset.sum_nonpos fun P _ => mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) ?_) (Nat.cast_nonneg _)
    have := primeStalkDVR C.normal P
    letI := stalkScalar C.T P.val
    have : IsScalarTower k (C.T.S.presheaf.stalk P.val) C.T.F :=
      IsScalarTower.of_algebraMap_eq fun c => ((stalkInclusion C.T P.val).commutes c).symm
    have hle := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x:=P.val) z⁻¹).mp
      (IsIntegrallyClosed.isIntegral_iff.mp h.inv.isIntegral.tower_top)
    rw [Scheme.ord_inv,neg_nonneg] at hle
    exact_mod_cast hle
  let u := s.filter fun P => 0 ≤ ord P z
  have hsub : u ⊆ s := Finset.filter_subset _ _
  have hu' (P) (hP : P ∈ u) := (Finset.mem_filter.mp hP).2
  have hl := (affineDegreeBound C z hz hu u (fun i h => hs i (hsub h)) hu').trans hb
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonpos hsub ?_) ?_
  · exact fun P hP hn => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (by exact_mod_cast le_of_not_ge (fun h => hn (Finset.mem_filter.mpr ⟨hP,h⟩)))
  · have he : ∀ P ∈ u, (ord P z : ℝ) = ((ord P z).toNat : ℝ) := fun P hP =>
      by exact_mod_cast (Int.toNat_of_nonneg (hu' _ hP)).symm
    refine le_trans (le_of_eq (Finset.sum_congr rfl (f:=fun P => (fieldDegree C.T P : ℝ) *
      (ord P z : ℝ)) (fun P hP => congrArg ((fieldDegree C.T P : ℝ) * ·) (he _ hP)))) ?_
    exact_mod_cast hl

lemma smallInverse {K : Type u} [Field K] [Algebra k K] {z : K} {d : ℕ} (h : Small k z d) :
    Small k z⁻¹ d := by
  rcases h with h|⟨h,hd⟩
  · exact Or.inl h.inv
  have he (x : K) : IntermediateField.adjoin k ({x⁻¹} : Set K) ≤
      IntermediateField.adjoin k ({x} : Set K) :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      ((IntermediateField.adjoin k ({x} : Set K)).inv_mem (IntermediateField.subset_adjoin k _
        (Set.mem_singleton x))))
  have heq := le_antisymm (he z) (show IntermediateField.adjoin k ({z} : Set K) ≤
      IntermediateField.adjoin k ({z⁻¹} : Set K) by simpa using he z⁻¹)
  right
  rw [heq]
  exact ⟨h,hd⟩

def PairBound {K : Type u} [Field K] (k : Type u) [Field k] [Algebra k K]
    (x : K) (d : ℕ) : Prop :=
  ∃ a b, a ≠ (0:K) ∧ b ≠ 0 ∧ x = a/b ∧ Small k a d ∧ Small k b d

lemma pairBound (C : Curve X) (z : C.T.F) {d : ℕ} (h : PairBound k z d)
    {U : C.T.S.Opens} (hu : IsAffineOpen U)
    (s : Finset (Prime C.T)) (hs : ∀ P ∈ s, P.val ∈ U) :
    ∑ P ∈ s, (fieldDegree C.T P : ℝ) * (ord P z : ℝ) ≤ (d:ℝ) + d := by
  obtain ⟨a,b,ha,hb,rfl,h₁,h₂⟩ := h
  have hle := add_le_add (smallBound C a ha h₁ hu s hs)
    (smallBound C b⁻¹ (inv_ne_zero hb) (smallInverse h₂) hu s hs)
  rw [← Finset.sum_add_distrib] at hle
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hle
  intro P _
  rw [div_eq_mul_inv,ord,Scheme.ord_mul ha (inv_ne_zero hb),Int.cast_add,mul_add]
  rfl

variable {q : X.S}

set_option maxHeartbeats 1000000 in
lemma atlasBound (hx : IsNormal X.S) (A : Atlas D q) (C : Curve X) [IsAffineHom C.f]
    (hs : q ⤳ C.f (genericPoint C.T.S)) (hv : LocalEquation D (C.f (genericPoint C.T.S)) A.frame)
    {d : ℕ} (v : A.ι → C.T.F)
    (hr : ∀ i, RestrictsFunction C.f (A.t i/A.frame) (v i))
    (hn : ∀ i, v i ≠ 0) (hb : ∀ i, PairBound k (v i) d)
    (E : Divisor C.T) (hE : RestrictsCartier C.f D E) :
    weighted C.T E ≤ (Fintype.card A.ι : ℝ) * ((d:ℝ) + d) := by
  obtain ⟨_,_,t,s,ht,hs',h⟩ := hE
  obtain ⟨b,hrb,hb'⟩ := restrict_ratio hx hv ht
  obtain ⟨G,hG,_⟩ := principalExists (X:=C.T) (s*b) (mul_ne_zero hs' hb')
  choose i hi using fun P : Prime C.T =>
    A.covers _ (hs.trans ((genericPoint_specializes P.val).map C.f.continuous))
  have he (P : Prime C.T) : (E-G) P = ord P (v (i P)) := by
    obtain ⟨a,r,ha,hr',hr0,hp⟩ := h P
    have hframe : A.frame ≠ 0 := by obtain ⟨_,_,h,_⟩ := hv; exact h
    have h₁ := restrict_mul (hr (i P)) hrb
    rw [div_mul_div_cancel₀ hframe] at h₁
    have h₂ := order_agreement hx P ha ⟨A.U (i P),hi P,A.eqn (i P)⟩
      (A.eqn (i P)).1 hr' h₁ (mul_ne_zero (hn _) hb')
    rw [Finsupp.sub_apply,hp,hG.2,ord,ord,ord,Scheme.ord_mul hs' hr0,Scheme.ord_mul hs' hb']
    rw [ord,ord,Scheme.ord_mul (hn _) hb'] at h₂
    rw [h₂]
    push_cast
    ring
  rw [show weighted C.T E = weighted C.T (E-G) by rw [map_sub,weightedPrincipal C hG,sub_zero]]
  rw [weighted_eq,Finsupp.sum,← Finset.sum_fiberwise _ i]
  have hle (j : A.ι) := pairBound C (v j) (hb j) ((A.affine j).preimage C.f)
    ((E-G).support.filter (fun P => i P = j))
    (fun P hP => by rw [← (Finset.mem_filter.mp hP).2]; exact hi P)
  refine le_trans (Finset.sum_le_sum (g:=fun _ => (d:ℝ)+d) fun j _ => ?_) (by simp [mul_add])
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hle j)
  intro P hP
  rw [he,(Finset.mem_filter.mp hP).2]

end BCHM.NV.Cutting
end
