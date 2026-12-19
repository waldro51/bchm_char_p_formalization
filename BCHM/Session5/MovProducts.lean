module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Tactic.Ring
import StacksFrontier.RingTheory.Nagata.Examples
import StacksFrontier.RingTheory.Nagata.Universes
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension
import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders

/-! A lower bound for dimensions of spaces of products. The factor that
depends on the field is a fixed finite set of rational functions. -/
@[expose] public noncomputable section
open Module Submodule
open scoped Classical
universe u
namespace BCHM.NV.Products
variable {k R L : Type u} [Field k] [CommRing R] [Algebra k R] [Field L] [Algebra k L]

def Holds (V W : Submodule k R) (T : Set R) (q : ℕ) : Prop :=
  ∀ x : Fin q → R, (∀ i, x i ∈ V) → ∀ t : Fin q → R, (∀ i, t i ∈ T) →
    (∏ i, x i) * (∏ i, t i) ∈ W

def Packed (k K : Type u) [Field k] [CommRing K] [Algebra k K] (n : ℕ) : Prop :=
  ∃ T : Set K, T.Finite ∧ ∀ (V W : Submodule k K), Module.Finite k V → Module.Finite k W →
    ∀ q : ℕ, 0 < q → Holds V W T q → q^n * finrank k V ≤ finrank k W

theorem initial (k L : Type u) [Field k] [Field L] [Algebra k L] : Packed k L 0 := by
  refine ⟨{1},Set.finite_singleton 1,fun V W hv hw q hq h => ?_⟩
  by_cases h0 : V = ⊥
  · rw [h0,finrank_bot,mul_zero]
    exact Nat.zero_le _
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  cases q with
  | zero => contradiction
  | succ q =>
    let f := LinearMap.mulLeft k (x^q)
    have hi : Function.Injective f := fun _ _ e => mul_left_cancel₀ (pow_ne_zero _ hx0) e
    have hm : V.map f ≤ W := by
      rintro _ ⟨y,hy,rfl⟩
      have h' := h (Fin.cons y (fun _ => x)) (Fin.cases hy (fun _ => hx))
        (fun _ => 1) (fun _ => rfl)
      simpa [f,Fin.prod_univ_succ,mul_comm] using h'
    rw [pow_zero,one_mul,(Submodule.equivMapOfInjective f hi V).finrank_eq]
    exact Submodule.finrank_mono hm

theorem comapInj {K : Type u} [AddCommGroup K] [Module k K] {f : K →ₗ[k] R}
    (hf : Function.Injective f) (V : Submodule k R) [Module.Finite k V] :
    Module.Finite k (V.comap f) ∧ finrank k (V.comap f) ≤ finrank k V := by
  let g := (f.comp (V.comap f).subtype).codRestrict V (fun x => x.property)
  have hi : Function.Injective g := fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))
  exact ⟨Module.Finite.of_injective g hi,LinearMap.finrank_le_finrank_of_injective hi⟩

variable [IsDomain R] [IsDiscreteValuationRing R]
variable {π : R} {ρ : R →ₐ[k] L}

def shifted (π : R) (W : Submodule k R) (j : ℕ) : Submodule k R :=
  W.comap (LinearMap.mulLeft k (π^j))

omit [IsDiscreteValuationRing R] in
theorem shiftedFinite (hπ : Irreducible π) (W : Submodule k R) [Module.Finite k W]
    (j : ℕ) : Module.Finite k (shifted π W j) :=
  (comapInj (fun _ _ e => mul_left_cancel₀ (pow_ne_zero j hπ.ne_zero) e :
    Function.Injective (LinearMap.mulLeft k (π^j))) W).1

omit [IsDomain R] [IsDiscreteValuationRing R] in
@[simp] theorem shifted_zero (π : R) (W : Submodule k R) : shifted π W 0 = W := by
  ext x
  change π^0*x ∈ W ↔ _
  rw [pow_zero,one_mul]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem shifted_add (π : R) (W : Submodule k R) (i j : ℕ) :
    shifted π (shifted π W i) j = shifted π W (i+j) := by
  ext x
  change π^i*(π^j*x) ∈ W ↔ π^(i+j)*x ∈ W
  rw [pow_add,mul_assoc]

theorem shifted_exhausted (hπ : Irreducible π) (V : Submodule k R) [Module.Finite k V] :
    ∃ n : ℕ, shifted π V n = ⊥ := by
  let D (n : ℕ) := (LinearMap.range (LinearMap.mulLeft k (π^n))).comap V.subtype
  have hd (n : ℕ) (x : V) : x ∈ D n ↔ π^n ∣ x.val := by
    change (∃ y, π^n*y = x.val) ↔ ∃ y, x.val = π^n*y
    exact exists_congr fun _ => eq_comm
  obtain ⟨_,⟨n,rfl⟩,h⟩ := wellFounded_lt.has_min (Set.range D) (Set.range_nonempty D)
  refine ⟨n,eq_bot_iff.mpr fun x hx => ?_⟩
  let y : V := ⟨π^n*x,hx⟩
  have hy : y ∈ D n := (hd _ _).mpr (dvd_mul_right _ _)
  have hh : y.val = 0 := by
    rw [← IsDiscreteValuationRing.addVal_eq_top_iff,ENat.eq_top_iff_forall_ge]
    intro i
    have hm : D (n+i) ≤ D n := fun z hz => (hd _ _).mpr
      ((pow_dvd_pow π (Nat.le_add_right _ _)).trans ((hd _ _).mp hz))
    have he : D n ≤ D (n+i) := (hm.eq_of_not_lt (fun ht => h _ (Set.mem_range_self _) ht)).ge
    rw [← hπ.addVal_pow,IsDiscreteValuationRing.addVal_le_iff_dvd]
    exact (pow_dvd_pow π (Nat.le_add_left _ _)).trans ((hd _ _).mp (he hy))
  exact (Submodule.mem_bot _).mpr ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero n hπ.ne_zero))

omit [IsDiscreteValuationRing R] in
theorem layer (hπ : Irreducible π) (hρ : ∀ x, ρ x = 0 ↔ π ∣ x)
    (V : Submodule k R) [Module.Finite k V] :
    finrank k (V.map ρ.toLinearMap) + finrank k (shifted π V 1) = finrank k V := by
  let f := ρ.toLinearMap.comp V.subtype
  have he : LinearMap.range f = V.map ρ.toLinearMap := by
    ext y
    exact ⟨fun ⟨x,h⟩ => ⟨x,x.property,h⟩,fun ⟨x,h,h'⟩ => ⟨⟨x,h⟩,h'⟩⟩
  let g : shifted π V 1 →ₗ[k] LinearMap.ker f := LinearMap.codRestrict _
    (LinearMap.codRestrict V ((LinearMap.mulLeft k π).comp (shifted π V 1).subtype) (fun x => by
      have hx : π^1*x.val ∈ V := x.property
      rwa [pow_one] at hx)) (fun x => (hρ _).mpr (dvd_mul_right _ _))
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => Subtype.ext (mul_left_cancel₀ hπ.ne_zero
      (congrArg (fun z : LinearMap.ker f => z.val.val) h)),fun x => ?_⟩
    obtain ⟨y,hy⟩ := (hρ _).mp (show ρ x.val.val = 0 from x.property)
    refine ⟨⟨y,?_⟩,Subtype.ext (Subtype.ext hy.symm)⟩
    change π^1*y ∈ V
    rw [pow_one,← hy]
    exact x.val.property
  rw [← he,(LinearEquiv.ofBijective g hg).finrank_eq]
  exact f.finrank_range_add_finrank_ker

end BCHM.NV.Products
end

/-! The dimension inequality passes from a residue field to its DVR,
then to the field of fractions. -/
@[expose] public noncomputable section
open Module Submodule
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.NV.Products
variable {k R L : Type u} [Field k] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
variable [IsDomain R] {n : ℕ}

section
variable [IsDiscreteValuationRing R] {π : R} {ρ : R →ₐ[k] L}

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem holdsResidue (ρ : R →ₐ[k] L) (π : R) (s : L → R) (hs : ∀ x, ρ (s x) = x)
    {T : Set L} {V W : Submodule k R} {q j : ℕ} (hj : j ≤ q)
    (h : Holds V W (s '' T ∪ (π * ·) '' (s '' T)) q) :
    Holds (V.map ρ.toLinearMap) ((shifted π W j).map ρ.toLinearMap) T q := by
  intro x hx t ht
  choose y hy hy' using hx
  obtain ⟨I,-,hi⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin q)) (n := j)
    (by simpa using hj)
  let u := fun i => (if i ∈ I then π else 1) * s (t i)
  have hu (i) : u i ∈ s '' T ∪ (π * ·) '' (s '' T) := by
    unfold u
    split
    · exact .inr ⟨_,⟨_,ht i,rfl⟩,rfl⟩
    rw [one_mul]
    exact .inl ⟨_,ht i,rfl⟩
  refine ⟨(∏ i, y i) * ∏ i, s (t i),?_,?_⟩
  · specialize h y hy u hu
    unfold u at h
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_mem,Finset.prod_const,hi] at h
    change π^j * _ ∈ W
    rwa [mul_left_comm]
  · change ρ _ = _
    have hp : (fun i => ρ (y i)) = x := funext hy'
    simp only [map_mul,map_prod,hs,hp]

theorem lifts (hπ : Irreducible π) (hρ : ∀ x, ρ x = 0 ↔ π ∣ x)
    (hs : Function.Surjective ρ) (h : Packed k L n) : Packed k R (n+1) := by
  choose s hs using hs
  obtain ⟨T,ht,hl⟩ := h
  let U := s '' T ∪ (π * ·) '' (s '' T)
  refine ⟨U,(ht.image s).union ((ht.image s).image _),fun V W hv hw q hq hh => ?_⟩
  obtain ⟨m,hm⟩ := shifted_exhausted hπ V
  induction m generalizing V W with
  | zero =>
    rw [shifted_zero] at hm
    rw [hm,finrank_bot,mul_zero]
    exact Nat.zero_le _
  | succ m ih =>
    have hw' (j) := shiftedFinite hπ W j
    have hdim (j : ℕ) (hj : j ≤ q) :
        j * (q^n * finrank k (V.map ρ.toLinearMap)) + finrank k (shifted π W j) ≤
          finrank k W := by
      induction j with
      | zero => rw [shifted_zero,zero_mul,zero_add]
      | succ j hj' =>
        have hle := hl _ _ inferInstance inferInstance q hq
          (holdsResidue ρ π s hs (Nat.le_of_succ_le hj) hh)
        have e := layer hπ hρ (shifted π W j)
        rw [shifted_add] at e
        specialize hj' (Nat.le_of_succ_le hj)
        rw [Nat.succ_mul]
        omega
    have hstep : Holds (shifted π V 1) (shifted π W q) U q := by
      intro x hx t ht
      have h := hh (fun i => π*x i) (fun i => by
        have h : π^1*x i ∈ V := hx i
        rwa [pow_one] at h) t ht
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        mul_assoc] at h
      exact h
    have he : shifted π (shifted π V 1) m = ⊥ := by rw [shifted_add,Nat.add_comm,hm]
    have hi := ih (shifted π V 1) (shifted π W q) (shiftedFinite hπ V _) (hw' _) hstep he
    rw [← layer hπ hρ V,mul_add,pow_succ',mul_assoc]
    rw [pow_succ'] at hi
    exact (Nat.add_le_add_left hi _).trans (hdim q le_rfl)

end

theorem fraction [Algebra R L] [IsFractionRing R L] [IsScalarTower k R L]
    (h : Packed k R n) : Packed k L n := by
  obtain ⟨T,ht,hd⟩ := h
  let r := IsScalarTower.toAlgHom k R L
  have hr : Function.Injective r.toLinearMap := IsFractionRing.injective _ _
  refine ⟨r '' T,ht.image _,fun V W hv hw q hq h => ?_⟩
  obtain ⟨S,hS⟩ := Module.Finite.iff_fg.mp hv
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ S
  let a := algebraMap R L b.val
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  let f := LinearMap.mulLeft k a
  have hi : Function.Injective f := fun _ _ e => mul_left_cancel₀ ha e
  have he : V.map f ≤ LinearMap.range r.toLinearMap := by
    rw [← hS,Submodule.map_le_iff_le_comap,Submodule.span_le]
    intro x hx
    obtain ⟨y,hy⟩ := hb x hx
    rw [Algebra.smul_def] at hy
    exact ⟨y,hy⟩
  let A := (V.map f).comap r.toLinearMap
  let g := LinearMap.mulLeft k (a^q)
  let B := (W.map g).comap r.toLinearMap
  have hg : Function.Injective g := fun _ _ e => mul_left_cancel₀ (pow_ne_zero _ ha) e
  have hv' := (comapInj hr (V.map f)).1
  have hw' := comapInj hr (W.map g)
  rw [(Submodule.equivMapOfInjective f hi V).finrank_eq,
    ← (Submodule.comap_equiv_self_of_inj_of_le hr he).finrank_eq,
    (Submodule.equivMapOfInjective g hg W).finrank_eq]
  refine (hd A B hv' hw'.1 q hq ?_).trans hw'.2
  intro x hx t ht
  have hh (i) : ∃ y ∈ V, a*y = r (x i) := hx i
  choose y hy hey using hh
  refine ⟨_,h y hy (r ∘ t) (fun i => ⟨_,ht i,rfl⟩),?_⟩
  change a^q * _ = r _
  simp only [map_mul,map_prod,← hey,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,mul_assoc,Function.comp_apply]

end BCHM.NV.Products
end

/-! Every function field has a valuation flag of full dimension. -/
@[expose] public noncomputable section
open Module Submodule
open scoped Classical nonZeroDivisors
universe u
namespace BCHM.NV.Products
open Stacks.Spectrum.LocalDimensionFormula
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem normalModel (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Algebra.EssFiniteType k L] :
    ∃ S : Subalgebra k L, Algebra.FiniteType k S ∧ IsFractionRing S L ∧ IsIntegrallyClosed S := by
  obtain ⟨E,hE⟩ := IntermediateField.fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType k L)
  let R := Algebra.adjoin k (E : Set L)
  have hft : Algebra.FiniteType k R := R.fg_iff_finiteType.mp ⟨E,rfl⟩
  have hf : IsFractionRing R L := by
    refine IsFractionRing.of_field R L fun z => ?_
    obtain ⟨x,hx,y,hy,e⟩ := IntermediateField.mem_adjoin_iff_div.mp
      (show z ∈ IntermediateField.adjoin k (E : Set L) by rw [hE];trivial)
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,e⟩
  have hn : IsNagataRing R := IsNagataRing.of_finiteType (A := k) IsNagataRing.of_field
  have hj : IsJapaneseRing R :=
    IsJapaneseRing.of_ringEquiv (RingEquiv.quotientBot R) (hn.isJapaneseRing_quotient ⊥)
  have hfin : Module.Finite R (integralClosure R L) :=
    module_finite_integralClosure_of_isJapaneseRing hj L L
  let S := integralClosure R L
  have hs : Algebra.FiniteType k S := Algebra.FiniteType.trans hft
    (inferInstanceAs (Algebra.FiniteType R S))
  have hf' : IsFractionRing S L := by
    refine IsFractionRing.of_field S L fun z => ?_
    obtain ⟨x,y,_,h⟩ := IsFractionRing.div_surjective R z
    exact ⟨⟨_,isIntegral_algebraMap (x := x)⟩,⟨_,isIntegral_algebraMap (x := y)⟩,h.symm⟩
  have hi : IsIntegrallyClosed S := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mpr
    (inferInstanceAs (IsIntegrallyClosedIn S L))
  exact ⟨S.restrictScalars k,hs,hf',hi⟩

theorem primeOfPositiveDim (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (h : ringKrullDim A ≠ 0) : ∃ p : Ideal A, p.IsPrime ∧ p.height = 1 := by
  have hn : ¬ IsField A := fun e => h (ringKrullDim_eq_zero_of_isField e)
  obtain ⟨p,hp,h⟩ := Ring.not_isField_iff_exists_prime.mp hn
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨q,hq,-⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)
  exact ⟨q,hq.isPrime,(Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq).antisymm
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hx0)).trans (Ideal.height_mono hq.le))⟩

theorem viaPrime {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra A L] [IsFractionRing A L]
    [IsScalarTower k A L] (p : Ideal A) [p.IsPrime] (hp : p.height = 1) {n : ℕ}
    (h : Packed k p.ResidueField n) : Packed k L (n+1) := by
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    Stacks.RingTheory.HeightOneOrders.isDiscreteValuationRing_of_height_eq_one p hp R
  have hu (x : p.primeCompl) : IsUnit (algebraMap A L x.val) :=
    IsLocalization.map_units (M := A⁰) L ⟨x.val,p.primeCompl_le_nonZeroDivisors x.property⟩
  let r : R →+* L := IsLocalization.lift (M := p.primeCompl) hu
  let : Algebra R L := r.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq
    fun x => (IsLocalization.lift_eq hu x).symm
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    p.primeCompl R L
  have : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k A R,← IsScalarTower.algebraMap_apply A R L,
      ← IsScalarTower.algebraMap_apply k A L]
  let ρ := IsScalarTower.toAlgHom k R p.ResidueField
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hr (x : R) : ρ x = 0 ↔ π ∣ x := by
    change IsLocalRing.residue R x = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
  exact fraction (lifts hπ hr IsLocalRing.residue_surjective h)

theorem full (k L : Type u) [Field k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    (n : ℕ) (h : Cardinal.toENat (Algebra.trdeg k L) = n) : Packed k L n := by
  induction n generalizing L with
  | zero => exact initial _ _
  | succ n ih =>
    obtain ⟨A,hA,hf,hi⟩ := normalModel k L
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have e := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u,u,u,0}
      k A L).1
    rw [h] at e
    obtain ⟨p,hp,hp'⟩ := primeOfPositiveDim A (by
      rw [e,← WithBot.coe_zero,Ne,WithBot.coe_inj]
      exact_mod_cast Nat.succ_ne_zero n)
    have : Algebra.EssFiniteType k p.ResidueField := Algebra.EssFiniteType.comp k A _
    refine viaPrime p hp' (ih p.ResidueField ?_)
    rw [ringKrullDim_eq_height_add_ringKrullDim_quotient k A p,hp',
      ringKrullDim_quotient_eq_trdeg_residueField k p,← WithBot.coe_add,
      WithBot.coe_inj,Nat.cast_succ,add_comm] at e
    exact le_antisymm ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp e.le)
      ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp e.ge)

end BCHM.NV.Products
end
