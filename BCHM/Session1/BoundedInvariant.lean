module

import BCHM.Session3.Frames
public import BCHM.Session1.BoundedMoving
public import BCHM.Session1.BoundedAdic
public import BCHM.Session1.BoundedHasse
public import BCHM.Session1.BoundedHilbert
public import BCHM.Session1.BoundedSeparation
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.TensorProduct.Maps
import BCHM.Session1.BoundedAmple
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Descent of the locus of a tensor relation

The rational point of an integral component gives an augmentation of its
coordinate ring. An element of the scalar extension which is nonzero at
that point is a non-zero-divisor, by the Krull intersection theorem.
-/
@[expose] public noncomputable section
open Algebra IsLocalRing
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Invariant
variable {F A Ω : Type u} [Field F] [CommRing A] [Field Ω] [Algebra F A] [Algebra F Ω]

theorem augmentation_regular [IsNoetherianRing A] [IsDomain A]
    (ε : A →ₐ[F] F) (ρ : A ⊗[F] Ω →+* Ω)
    (he : ∀ a b, ρ (a ⊗ₜ[F] b) = algebraMap F Ω (ε a) * b)
    (s : A ⊗[F] Ω) (hs : ρ s ≠ 0) (x : A ⊗[F] Ω) (hx : s*x = 0) : x = 0 := by
  let I := RingHom.ker ε
  let J := I.map (algebraMap A (A ⊗[F] Ω))
  let l := (Algebra.TensorProduct.includeRight : Ω →ₐ[F] A ⊗[F] Ω).toRingHom
  have h (z) : l (ρ z) - z ∈ J := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have ha : algebraMap F A (ε a) - a ∈ I := by
        rw [RingHom.mem_ker,map_sub,ε.commutes,Algebra.algebraMap_self_apply,sub_self]
      have hh := J.mul_mem_right (l b) (Ideal.mem_map_of_mem (algebraMap A (A ⊗[F] Ω)) ha)
      rw [he,map_mul]
      convert hh using 1
      change (1:A) ⊗ₜ[F] algebraMap F Ω (ε a) * ((1:A) ⊗ₜ[F] b) - a ⊗ₜ[F] b =
        ((algebraMap F A (ε a) - a) ⊗ₜ[F] (1:Ω)) * ((1:A) ⊗ₜ[F] b)
      rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        mul_one,mul_one,one_mul,TensorProduct.sub_tmul]
    | add a b ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact J.add_mem ha hb
  have hall (n : ℕ) : x ∈ J^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := Ideal.mul_mem_mul (h s) ih
      rw [sub_mul,hx,sub_zero,← pow_succ'] at hh
      have h' := Ideal.mul_mem_left _ (l (ρ s)⁻¹) hh
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at h'
      exact h'
  have hI : I ≠ ⊤ := RingHom.ker_ne_top _
  let B := Module.Free.chooseBasis F Ω
  apply (TensorProduct.equivFinsuppOfBasisRight B).injective
  apply Finsupp.ext
  intro i
  rw [map_zero,Finsupp.zero_apply]
  apply (Ideal.mem_bot : _ ↔ _).mp
  rw [← Ideal.iInf_pow_eq_bot_of_isDomain I hI]
  rw [Submodule.mem_iInf]
  exact fun n =>
    (GraphChange.coordinates _ B x).mp (by rw [Ideal.map_pow]; exact hall n) i

theorem local_primary {T R B : Type u} [CommRing T] [CommRing R] [CommRing B]
    [IsLocalRing R] (t : T →+* R)
    (hi : Function.Injective t) (hf : ∀ r, ∃ z s, IsUnit (t s) ∧ r * t s = t z)
    (Z : Set T) (n : ℕ) (hm : maximalIdeal R ^ n ≤ Ideal.span (t '' Z))
    (v : T →+* B) (hv : ∀ z ∈ Z, v z = 0)
    (hreg : ∀ s, IsUnit (t s) → ∀ x, v s * x = 0 → x = 0)
    (x : T) (hx : t x ∈ maximalIdeal R) : IsNilpotent (v x) := by
  let P := (maximalIdeal R).comap t
  letI : Algebra T R := t.toAlgebra
  have : IsLocalization.AtPrime R P := by
    refine (isLocalization_iff P.primeCompl R).mpr ⟨fun z => notMem_maximalIdeal.mp z.property,fun r => ?_,
      fun {x y} h => ⟨1,by rw [hi h]⟩⟩
    obtain ⟨z,s,hs,hr⟩ := hf r
    exact ⟨⟨z,⟨s,notMem_maximalIdeal.mpr hs⟩⟩,hr⟩
  have h : t (x^n) ∈ (Ideal.span Z).map t := by
    rw [Ideal.map_span,map_pow]
    exact hm (Ideal.pow_mem_pow hx n)
  obtain ⟨s,hs,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl R
    (Ideal.span Z) (x^n)).mp h
  have hle : Ideal.span Z ≤ RingHom.ker v := Ideal.span_le.mpr fun z hz => RingHom.mem_ker.mpr (hv z hz)
  have h' := RingHom.mem_ker.mp (hle he)
  rw [map_mul,map_pow] at h'
  exact ⟨n,hreg s (notMem_maximalIdeal.mp hs) _ h'⟩

theorem nilpotent_rank {R B : Type u} [CommRing R] [IsDomain R] [CommRing B]
    [Algebra R B] [Module.Finite R B] [Module.Free R B]
    {D : ℕ} (h : Module.finrank R B ≤ D) (x : B) (hx : IsNilpotent x) : x^D = 0 := by
  let f := Algebra.lmul R B
  have h' := (hx.map f).charpoly_eq_X_pow_finrank
  have h'' : (f x)^(Module.finrank R B) = 0 := by
    rw [← @Polynomial.aeval_X_pow R,← h',LinearMap.aeval_self_charpoly]
  rw [← map_pow] at h''
  have he := DFunLike.congr_fun h'' (1:B)
  change x^(Module.finrank R B) * 1 = 0 at he
  rw [mul_one] at he
  exact pow_eq_zero_of_le h he

theorem tensor_independent {E : Type u} [Field E] [Algebra F E] {ι : Type*} [Fintype ι]
    {x : ι → E} (hi : LinearIndependent F x) {c : ι → Ω} (he : ∑ i, x i ⊗ₜ[F] c i = 0) (i : ι) :
    c i = 0 := by
  let B := Module.Free.chooseBasis F Ω
  apply B.repr.injective
  apply Finsupp.ext
  intro j
  rw [map_zero,Finsupp.zero_apply]
  have h := congrArg (fun z => TensorProduct.equivFinsuppOfBasisRight (M := E) B z j) he
  simp only [map_sum,map_zero,Finsupp.zero_apply,Finsupp.finsetSum_apply,
    TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply] at h
  exact Fintype.linearIndependent_iff.mp hi _ h i

end BCHM.Bounded.Invariant
end

/-! # A finite projection controls geometric nilpotence -/
@[expose] public noncomputable section
open scoped Classical TensorProduct nonZeroDivisors
universe u
namespace BCHM.Bounded.Invariant
variable {F E Ω : Type u} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]

private lemma rational_tensor (F Ω : Type u) [Field F] [Field Ω] [Algebra F Ω]
    (ι : Type) : IsDomain (FractionRing (MvPolynomial ι F) ⊗[F] Ω) := by
  let P := MvPolynomial ι F
  let D := FractionRing P
  let S := P ⊗[F] Ω
  have : IsDomain S := by
    let e := ((Algebra.TensorProduct.comm F P Ω).toRingEquiv).trans
      (MvPolynomial.scalarRTensorAlgEquiv (R := F) (N := Ω) (σ := ι)).toRingEquiv
    exact e.injective.isDomain _
  let e := (Algebra.TensorProduct.cancelBaseChange F P P D Ω).symm.trans
    (Algebra.TensorProduct.comm P D S)
  have : Nontrivial (D ⊗[F] Ω) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain F D Ω
      (algebraMap F D).injective (algebraMap F Ω).injective
  have : Nontrivial (S ⊗[P] D) := e.injective.nontrivial
  let M := Algebra.algebraMapSubmonoid S P⁰
  have hm : M ≤ nonZeroDivisors S := by
    intro a ha
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    have h := IsLocalization.map_units (S ⊗[P] D) (⟨0,ha⟩ : M)
    change IsUnit (algebraMap S (S ⊗[P] D) 0) at h
    rw [map_zero] at h
    exact (not_isUnit_zero (M₀ := S ⊗[P] D)) h
  have : IsDomain (S ⊗[P] D) := IsLocalization.isDomain_of_le_nonZeroDivisors (S ⊗[P] D) hm
  exact e.injective.isDomain _

private lemma nilpotent_extend {L R E : Type u} [Field L] [CommRing R] [IsDomain R]
    [Field E] [Algebra L E] [Algebra L R] [Module.Finite L E]
    {D : ℕ} (hd : Module.finrank L E ≤ D)
    (x : R ⊗[L] E) (hx : IsNilpotent x) : x^D = 0 := by
  exact nilpotent_rank (R := R) (B := R ⊗[L] E)
    (by rw [Module.finrank_baseChange];exact hd) x hx
lemma nilpotent_of_projection {ι : Type} {v : ι → E} (hi : AlgebraicIndependent F v)
    [Module.Finite (IntermediateField.adjoin F (Set.range v)) E] {D : ℕ}
    (hd : Module.finrank (IntermediateField.adjoin F (Set.range v)) E ≤ D)
    (x : E ⊗[F] Ω) (hx : IsNilpotent x) : x^D = 0 := by
  let L := IntermediateField.adjoin F (Set.range v)
  have : IsDomain (L ⊗[F] Ω) := by
    have := rational_tensor F Ω ι
    exact (Algebra.TensorProduct.congr hi.aevalEquivField.symm
      (AlgEquiv.refl : Ω ≃ₐ[F] Ω)).injective.isDomain _
  let e := (Algebra.TensorProduct.cancelBaseChange F L L E Ω).symm.trans
    (Algebra.TensorProduct.comm L E (L ⊗[F] Ω))
  apply e.injective
  rw [map_pow,map_zero]
  exact nilpotent_extend (R := L ⊗[F] Ω) hd (e x) (hx.map e)

end BCHM.Bounded.Invariant
end

/-! # Recognizing the parameter field from composition

Let α,β be the two projections into the function field E of a
correspondence, with β the structure map. The composition of two generic
members is taken over the middle field. A relation between Q-th powers can
be tested in this composition without nilpotents, by taking Q-th roots of
its scalar coefficients. Thus all normalized coordinates are in the
equalizer of the projections.
-/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Invariant
variable {F E Ω : Type u} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
  {p e Q : ℕ}
local notation "β" => algebraMap F E

def Composes (α : F →+* E) (jΩ : E →+* Ω) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x c : ι → F) (z : F),
    (∑ i, c i • α (x i)) = α z →
    IsNilpotent ((∑ i, α (x i) ⊗ₜ[F] jΩ (β (c i))) - α z ⊗ₜ[F] (1:Ω))

def Augments (α : F →+* E) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x c : ι → F) (z : F),
    (∑ i, c i • α (x i)) = α z → ∑ i, c i * x i = z

def Normalized (α : F →+* E) (Q : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x c : ι → F) (z : F),
    LinearIndependent F (fun i => α (x i)^Q) →
    (∑ i, c i • α (x i)^Q) = α z^Q → ∀ i, α (c i) = β (c i)

theorem normalized [IsAlgClosed Ω] [CharP F p] (hp : p.Prime)
    (α : F →+* E) (jΩ : E →+* Ω) (hjΩ : ∀ z, jΩ (α z) = algebraMap F Ω z)
    (h : Composes α jΩ)
    (hQ : ∀ y : E ⊗[F] Ω, IsNilpotent y → y^(p^e) = 0) :
    Normalized α (p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  have : CharP (E ⊗[F] Ω) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F (E ⊗[F] Ω)) p hp.ne_zero
  intro ι _ x c z hi hrel i
  let q := p^e
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (jΩ (β (c i))) (pow_pos hp.pos e)
  let t : E ⊗[F] Ω := (∑ i, α (x i) ⊗ₜ[F] w i) - α z ⊗ₜ[F] (1:Ω)
  have ht : t^q = (∑ i, α ((x i)^q) ⊗ₜ[F] jΩ (β (c i))) - α (z^q) ⊗ₜ[F] (1:Ω) := by
    simp only [t,q,sub_pow_char_pow,sum_pow_char_pow,Algebra.TensorProduct.tmul_pow,hw,
      one_pow,map_pow]
  have hnil : IsNilpotent (t^q) := by
    rw [ht]
    exact h (fun i => x i^q) c (z^q) (by simpa only [map_pow] using hrel)
  obtain ⟨n,hn⟩ := hnil
  have ht' : t^q = 0 := hQ t ⟨q*n,by rwa [pow_mul]⟩
  rw [ht,sub_eq_zero] at ht'
  simp only [map_pow] at ht'
  have h' : ∑ j, (α (x j)^q) ⊗ₜ[F] jΩ (α (c j)) = (α z^q) ⊗ₜ[F] (1:Ω) := by
    rw [← hrel,TensorProduct.sum_tmul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hjΩ,TensorProduct.smul_tmul,Algebra.smul_def,mul_one]
  have he : ∑ j, (α (x j)^q) ⊗ₜ[F] (jΩ (α (c j)) - jΩ (β (c j))) = 0 := by
    simp only [TensorProduct.tmul_sub,Finset.sum_sub_distrib,h',ht',sub_self]
  exact jΩ.injective (sub_eq_zero.mp (tensor_independent hi he i))

theorem vanish_sum [CharP F p] (hp : p.Prime) (α : F →+* E)
    (h : Normalized α (p^e)) (ha : Augments α)
    {B : Type u} [CommRing B] [CharP B p] (u v : F →+* B)
    (hm : ∀ f, α f = β f → u f = v f)
    {ι : Type} [Fintype ι] (x c : ι → F) (he : ∑ i, c i • α (x i) = 0) :
    (∑ i, u (c i) * v (x i))^(p^e) = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have : CharP E p := CharP.of_ringHom_of_ne_zero (algebraMap F E) p hp.ne_zero
  let q := p^e
  let w := fun i => α (x i)^q
  obtain ⟨κ,a,hin,hsp,hi⟩ := exists_linearIndependent' F w
  letI := Fintype.ofInjective a hin
  have hex (i) : w i ∈ Submodule.span F (Set.range (w ∘ a)) := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose d hd using fun i => (Submodule.mem_span_range_iff_exists_fun F).mp (hex i)
  have hd' (i j) : α (d i j) = β (d i j) := h (x ∘ a) (d i) (x i) hi (hd i) j
  have hd'' (i) : ∑ j, d i j * (x (a j))^q = x i ^ q := by
    apply ha _ _ _
    simpa only [map_pow,w,Function.comp_apply] using hd i
  have hw : ∑ i, (c i)^q • w i = 0 := by
    have he' := congrArg (· ^ (p^e)) he
    simpa only [sum_pow_char_pow,Algebra.smul_def,mul_pow,map_pow,
      zero_pow (pow_pos hp.pos e).ne',w,q] using he'
  have hzero (j) : ∑ i, c i ^ q * d i j = 0 := by
    apply Fintype.linearIndependent_iff.mp hi (fun j => ∑ i, c i ^ q * d i j) _ j
    simp_rw [Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,hd]
    exact hw
  have hv (i) : v (x i)^q = ∑ j, u (d i j) * v (x (a j))^q := by
    rw [← map_pow,← hd'',map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_pow,hm _ (hd' i j)]
  rw [sum_pow_char_pow]
  simp only [mul_pow]
  change ∑ i, u (c i)^q * v (x i)^q = _
  rw [show ∑ i, u (c i)^q * v (x i)^q = ∑ i, ∑ j,
      u (c i)^q * (u (d i j) * v (x (a j))^q) from
    Finset.sum_congr rfl fun i _ => by rw [hv i,Finset.mul_sum]]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp_rw [← mul_assoc,← Finset.sum_mul,← map_pow,← map_mul,← map_sum,hzero,map_zero,zero_mul]

end BCHM.Bounded.Invariant
end

/-! # Finite generation and relative algebraic closure of the parameter field -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
universe u
namespace BCHM.Bounded.Invariant
open Separation
variable {k F E : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]

theorem parameter_fg [Algebra.EssFiniteType k F] (K : IntermediateField k F) : K.FG := by
  let T := F ⊗[k] F
  have : IsNoetherianRing T := Algebra.EssFiniteType.isNoetherianRing F _
  let S := delta (ident k F) '' (K : Set F)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := T) S).mp
    (Ideal.span S).fg_of_isNoetherianRing
  choose a ha ha' using fun z : s => hs z.property
  let U := Finset.univ.image a
  let L := IntermediateField.adjoin k (U : Set F)
  refine ⟨U,le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha z
  let R := F ⊗[L] F
  let l := algebraMap F R
  let r := (Algebra.TensorProduct.includeRight : F →ₐ[L] R).toRingHom
  have lr (y : F) (hy : y ∈ L) : l y = r y :=
    Algebra.TensorProduct.tmul_one_eq_one_tmul (A := F) (B := F) (⟨y,hy⟩ : L)
  obtain ⟨f,hf⟩ := GraphChange.tensor_hom k l r (fun c => lr _ (L.algebraMap_mem c))
  have hJ : Ideal.span S ≤ RingHom.ker f := by
    rw [show Ideal.span S = Ideal.span (s : Set T) from he]
    refine Ideal.span_le.mpr ?_
    intro z hz
    let i : s := ⟨z,hz⟩
    rw [← show delta (ident k F) (a i) = z from ha' i]
    change f ((1 : F) ⊗ₜ[k] (a i) - (a i) ⊗ₜ[k] (1 : F)) = 0
    rw [map_sub,hf,hf,map_one,map_one,one_mul,mul_one,
      lr _ (IntermediateField.subset_adjoin k (U : Set F)
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),sub_self]
  intro x hx
  apply Separation.equalizer L x
  have hh := RingHom.mem_ker.mp (hJ (Ideal.subset_span (Set.mem_image_of_mem _ hx)))
  change f ((1 : F) ⊗ₜ[k] x - x ⊗ₜ[k] (1 : F)) = 0 at hh
  rw [map_sub,hf,hf,map_one,map_one,one_mul,mul_one,sub_eq_zero] at hh
  exact hh.symm

open Polynomial
local notation "β" => algebraMap F E

theorem parameter_closed (K : IntermediateField k F) (α : F →+* E)
    (he : ∀ u, u ∈ K ↔ α u = β u) (h : Augments α)
    (x : F) (hx : IsAlgebraic K x) : x ∈ K := by
  obtain ⟨p,hp,hx⟩ := hx
  let g := p.map (algebraMap K F)
  have hg : g ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K F).injective).mpr hp
  obtain ⟨q,hq,hq'⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg x
  have hz : g.eval x = 0 := by
    rw [← eval₂_eq_eval_map]
    exact hx
  have her : g.eval₂ β (α x) = 0 := by
    have hc : (β).comp (algebraMap K F) = α.comp (algebraMap K F) := by
      ext a
      exact ((he _).mp a.property).symm
    have hh : g.map β = g.map α := by
      unfold g
      rw [Polynomial.map_map,Polynomial.map_map,hc]
    rw [eval₂_eq_eval_map,hh,← eval₂_eq_eval_map,eval₂_at_apply,hz,map_zero]
  rw [hq,eval₂_mul,eval₂_pow,eval₂_sub,eval₂_X,eval₂_C] at her
  apply (he x).mpr
  by_contra hn
  have hv := (mul_eq_zero.mp her).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hn))
  have hq0 : q.eval x = 0 := by
    rw [eval₂_eq_sum,Polynomial.sum,← Finset.sum_attach] at hv
    have hh := h (fun i : q.support => x ^ i.val) (fun i => q.coeff i.val) 0 (by
      simpa only [Algebra.smul_def,map_pow,map_zero,Finset.univ_eq_attach] using! hv)
    rw [eval_eq_sum,Polynomial.sum,← Finset.sum_attach]
    exact hh
  exact hq' ((Polynomial.dvd_iff_isRoot).mpr hq0)

end BCHM.Bounded.Invariant
end

/-! # Composition of generic fibres

The high system vanishes on the composable pair of low components. The
primary ideal at the component passes that assertion to its reduced
support. Denominators away from the component become non-zero-divisors,
since restriction to the diagonal evaluates them at the original generic
point.
-/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open IsLocalRing
universe u
namespace BCHM.Bounded.Invariant
open GraphChange Separation
variable {k F A E Ω R : Type u} [Field k] [Field F] [Field E] [Field Ω] [CommRing A] [CommRing R]
    [Algebra k F] [Algebra F E] [Algebra F Ω] [Algebra F A]
local notation "β" => algebraMap F E
local notation "T" => F ⊗[k] F

def VanishesComposed (a : F →+* A) (jΩ : E →+* Ω) (z : T) : Prop :=
  ∀ f : T →+* (A ⊗[F] Ω), (∀ c x, f (c ⊗ₜ[k] x) = a x ⊗ₜ[F] jΩ (β c)) → f z = 0

set_option maxHeartbeats 600000 in
theorem compose_of_primary [IsNoetherianRing A] [IsDomain A] [IsLocalRing R]
    (α : F →+* E) (jΩ : E →+* Ω) (hjΩ : ∀ c, jΩ (α c) = algebraMap F Ω c)
    (a : F →+* A) (ha : ∀ c, a (algebraMap k F c) = algebraMap F A (algebraMap k F c))
    (hc : ∀ c, α (algebraMap k F c) = β (algebraMap k F c))
    (ε : A →ₐ[F] F) (hε : ∀ x, ε (a x) = x) (j : A →ₐ[F] E) (hj : ∀ x, j (a x) = α x)
    (t : T →+* R) (hi : Function.Injective t)
    (hf : ∀ r, ∃ z s, IsUnit (t s) ∧ r * t s = t z)
    (v : T →+* E) (hv : ∀ c x, v (c ⊗ₜ[k] x) = β c * α x)
    (ht : ∀ z, v z = 0 ↔ t z ∈ maximalIdeal R)
    (Z : Set T) (n : ℕ) (hm : maximalIdeal R ^ n ≤ Ideal.span (t '' Z))
    (hZ : ∀ z ∈ Z, VanishesComposed a jΩ z) :
    Composes α jΩ := by
  let B := A ⊗[F] Ω
  let u := (Algebra.TensorProduct.includeRight : Ω →ₐ[F] B).toRingHom
  let l := algebraMap A B
  obtain ⟨ρ,hρ⟩ := tensor_hom F ((algebraMap F Ω).comp ε.toRingHom) (RingHom.id Ω) (by
    intro c
    change algebraMap F Ω (ε (algebraMap F A c)) = algebraMap F Ω c
    rw [ε.commutes,Algebra.algebraMap_self_apply])
  obtain ⟨f,hf'⟩ := tensor_hom k (u.comp (jΩ.comp β)) (l.comp a) (by
    intro c
    change u (jΩ (β (algebraMap k F c))) = l (a (algebraMap k F c))
    rw [ha,← hc,hjΩ]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := A) (B := Ω) _).symm)
  have hfp (c x) : f (c ⊗ₜ[k] x) = a x ⊗ₜ[F] jΩ (β c) := by
    rw [hf']
    change ((1:A) ⊗ₜ[F] jΩ (β c)) * (a x ⊗ₜ[F] (1:Ω)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
  have hs (z) : ρ (f z) = jΩ (v z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul c x =>
      rw [hfp,hρ,hv,map_mul]
      change algebraMap F Ω (ε (a x)) * jΩ (β c) = _
      rw [hε,hjΩ,mul_comm]
  have hreg (s) (hu : IsUnit (t s)) : ∀ x, f s * x = 0 → x = 0 := by
    refine augmentation_regular ε ρ hρ (f s) ?_
    rw [hs]
    exact (map_ne_zero_iff _ jΩ.injective).mpr fun h => (notMem_maximalIdeal.mpr hu) ((ht s).mp h)
  intro ι _ x c z he
  let y := (∑ i, c i ⊗ₜ[k] x i) - (1:F) ⊗ₜ[k] z
  have hy : t y ∈ maximalIdeal R := by
    apply (ht y).mp
    unfold y
    rw [map_sub,map_sum,hv,map_one,one_mul,sub_eq_zero,← he]
    exact Finset.sum_congr rfl fun i _ => by rw [hv,Algebra.smul_def]
  have hh := local_primary t hi hf Z n hm f (fun z hz => hZ z hz f hfp) hreg y hy
  let e := Algebra.TensorProduct.map j (AlgHom.id F Ω)
  have h' := hh.map e
  simpa only [y,map_sub,map_sum,hfp,e,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,hj,
    map_one] using h'

theorem tensor_vanish {p e : ℕ} [CharP F p] (hp : p.Prime) (α : F →+* E)
    (h : Normalized α (p^e)) (ha : Augments α)
    {B : Type u} [CommRing B] [CharP B p] (u w : F →+* B)
    (hm : ∀ f, α f = β f → u f = w f)
    (g : T →+* B) (hg : ∀ c x, g (c ⊗ₜ[k] x) = u c * w x)
    (v : T →+* E) (hv : ∀ c x, v (c ⊗ₜ[k] x) = β c * α x)
    (z : T) (hz : v z = 0) : g z ^ (p^e) = 0 := by
  obtain ⟨n,c,x,rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  simp only [map_sum,hg] at *
  apply vanish_sum hp α h ha u w hm x c
  simpa only [map_sum,hv,Algebra.smul_def] using hz

end BCHM.Bounded.Invariant
end

/-! # Taylor vanishing on a composed fibre

Transfer vanishing at the generic point of the component to vanishing at
the diagonal with the field of coefficients extended. A basis splits the
result into ordinary jets at the diagonal.
-/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open IsLocalRing
universe u
namespace BCHM.Bounded.Invariant
open GraphChange Separation
variable {k F A E Ω R : Type u} [Field k] [Field F] [Field E] [Field Ω] [CommRing A] [CommRing R]
    [Algebra k F] [Algebra F E] [Algebra F Ω] [Algebra F A]
local notation "β" => algebraMap F E
local notation "T" => F ⊗[k] F

lemma transfer_order {U V W : Type u} [CommRing U] [CommRing V] [CommRing W] [IsLocalRing V]
    (t : U →+* V) (hi : Function.Injective t)
    (hf : ∀ r, ∃ z s, IsUnit (t s) ∧ r * t s = t z)
    (g : U →+* W) (I : Ideal W)
    (hg : ∀ s, ∃ w, w - g s ∈ I ∧ (IsUnit (t s) → IsUnit w) ∧ (t s ∈ maximalIdeal V → w = 0))
    (z : U) (n : ℕ) (hz : t z ∈ maximalIdeal V^n) : g z ∈ I^n := by
  let P := (maximalIdeal V).comap t
  letI : Algebra U V := t.toAlgebra
  have : IsLocalization.AtPrime V P := by
    refine (isLocalization_iff P.primeCompl V).mpr
      ⟨fun s => notMem_maximalIdeal.mp s.property,fun r => ?_,fun {x y} h => ⟨1,by rw [hi h]⟩⟩
    obtain ⟨z,s,hs,hr⟩ := hf r
    exact ⟨⟨z,⟨s,notMem_maximalIdeal.mpr hs⟩⟩,hr⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P V,← Ideal.map_pow] at hz
  obtain ⟨s,hs,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl V
    (P^n) z).mp hz
  have hP : P.map g ≤ I := by
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro x hx
    obtain ⟨w,hw,_,hw'⟩ := hg x
    rw [hw' hx,zero_sub,Ideal.neg_mem_iff] at hw
    exact hw
  have h : g s * g z ∈ I^n := by
    rw [← map_mul]
    apply Ideal.pow_right_mono hP n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem g he
  obtain ⟨w,hw,hw',_⟩ := hg s
  obtain ⟨a,ha⟩ := (hw' (notMem_maximalIdeal.mp hs)).exists_left_inv
  have hh (m : ℕ) (hm : m ≤ n) : g z ∈ I^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h' := Ideal.mul_mem_mul hw (ih (by omega))
      rw [← pow_succ',sub_mul] at h'
      have h'' := Ideal.mul_mem_left _ a ((I^(m+1)).add_mem h' (Ideal.pow_le_pow_right hm h))
      rwa [sub_add_cancel,← mul_assoc,ha,one_mul] at h''
  exact hh n le_rfl

set_option maxHeartbeats 1000000 in
theorem compose_transfer [IsLocalRing R]
    (α : F →+* E) (jΩ : E →+* Ω) (hjΩ : ∀ c, jΩ (α c) = algebraMap F Ω c)
    (hc : ∀ c, α (algebraMap k F c) = β (algebraMap k F c))
    (t : T →+* R) (hi : Function.Injective t)
    (hf : ∀ r, ∃ z s, IsUnit (t s) ∧ r * t s = t z)
    (v : T →+* E) (hv : ∀ c x, v (c ⊗ₜ[k] x) = β c * α x)
    (ht : ∀ z, v z = 0 ↔ t z ∈ maximalIdeal R)
    (q : T →ₐ[F] A) (hq : ∀ z, v z = 0 → q z = 0)
    (W : Set F) (n : ℕ)
    (hW : ∀ z ∈ sp k F W, z ∈ ker (ident k F)^n → v z = 0)
    {ι : Type u} (S : Finset ι) (c b : ι → F) (hb : ∀ i ∈ S, b i ∈ W)
    (hz : t (∑ i ∈ S, c i ⊗ₜ[k] b i) ∈ maximalIdeal R ^ n) :
    VanishesComposed (q.toRingHom.comp (right k F)) jΩ (∑ i ∈ S, c i ⊗ₜ[k] b i) := by
  let U := T ⊗[F] Ω
  let l := algebraMap T U
  let d := (Algebra.TensorProduct.includeRight : Ω →ₐ[F] U).toRingHom
  let I := ker (ident k F)
  let J := I.map l
  obtain ⟨g,hg⟩ := tensor_hom k (d.comp (jΩ.comp β)) (l.comp (right k F)) (by
    intro c
    change d (jΩ (β (algebraMap k F c))) = l (right k F (algebraMap k F c))
    rw [← hc,hjΩ,show right k F (algebraMap k F c) = left k F (algebraMap k F c) from
      (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := F) (B := F) c).symm]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := T) (B := Ω) _).symm)
  have hg' (c x) : g (c ⊗ₜ[k] x) = right k F x ⊗ₜ[F] jΩ (β c) := by
    rw [hg]
    change ((1:T) ⊗ₜ[F] jΩ (β c)) * (right k F x ⊗ₜ[F] (1:Ω)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one]
  have he (s : T) : g s - d (jΩ (v s)) ∈ J := by
    induction s using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
      exact J.add_mem hx hy
    | tmul c x =>
      rw [hg,hv,map_mul,map_mul,hjΩ]
      change d (jΩ (β c)) * l (right k F x) - d (jΩ (β c)) * d (algebraMap F Ω x) ∈ J
      rw [← mul_sub,show d (algebraMap F Ω x) = l (left k F x) from
        (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := T) (B := Ω) x).symm,← map_sub]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem l (delta_mem (ident k F) x))
  let z := ∑ i ∈ S, c i ⊗ₜ[k] b i
  have hz' : g z ∈ (I^n).map l := by
    rw [Ideal.map_pow]
    refine transfer_order t hi hf g J (fun s => ⟨d (jΩ (v s)),?_,?_,?_⟩) z n hz
    · simpa only [neg_sub] using J.neg_mem (he s)
    · exact fun hu => ((isUnit_iff_ne_zero.mpr (fun h => (notMem_maximalIdeal.mpr hu)
        ((ht s).mp h))).map jΩ).map d
    · intro hm
      rw [(ht s).mpr hm,map_zero,map_zero]
  let B := Module.Free.chooseBasis F Ω
  let f := TensorProduct.equivFinsuppOfBasisRight (M := T) B
  have hq' (j) : q (f (g z) j) = 0 := by
    refine hq _ (hW _ ?_ ((coordinates _ B _).mp hz' j))
    simp only [f,z,map_sum,Finsupp.coe_finsetSum,Finset.sum_apply,hg',
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (sp_right (hb i hi))
  let π := Algebra.TensorProduct.map q (AlgHom.id F Ω)
  have hzero : π (g z) = 0 := by
    rw [← f.symm_apply_apply (g z),TensorProduct.equivFinsuppOfBasisRight_symm_apply,Finsupp.sum,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.TensorProduct.map_tmul,hq',TensorProduct.zero_tmul]
  intro f' hf'
  have heq : f' z = π (g z) := by
    simp only [z,map_sum,hf',hg',π,Algebra.TensorProduct.map_tmul,AlgHom.id_apply]
    rfl
  exact heq.trans hzero

end BCHM.Bounded.Invariant
end

/-! # Descent of a relation on a jet component -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open IsLocalRing
universe u
namespace BCHM.Bounded.Invariant
open GraphChange Separation
variable {k F E Ω R : Type u} [Field k] [Field F] [Field E] [Field Ω] [CommRing R]
    [Algebra k F] [Algebra F E] [Algebra F Ω] [IsLocalRing R]
local notation "β" => algebraMap F E
local notation "T" => F ⊗[k] F

set_option maxHeartbeats 1000000 in
theorem generic_composes [Algebra.EssFiniteType k F]
    (α : F →+* E) (jΩ : E →+* Ω) (hjΩ : ∀ c, jΩ (α c) = algebraMap F Ω c)
    (hc : ∀ c, α (algebraMap k F c) = β (algebraMap k F c))
    (t : T →+* R) (hi : Function.Injective t)
    (hf : ∀ r, ∃ z s, IsUnit (t s) ∧ r * t s = t z)
    (v : T →+* E) (hv : ∀ c x, v (c ⊗ₜ[k] x) = β c * α x)
    (ht : ∀ z, v z = 0 ↔ t z ∈ maximalIdeal R)
    (hx : ∀ z, v z = 0 → val (ident k F) z = 0)
    (W : Set F) (n : ℕ)
    (hW : ∀ z ∈ sp k F W, z ∈ ker (ident k F)^n → v z = 0)
    (Z : Set T) (m : ℕ) (hm : maximalIdeal R ^ m ≤ Ideal.span (t '' Z))
    (hZ : ∀ z ∈ Z, ∃ (S : Finset F) (b : F → F), (∀ c ∈ S, b c ∈ W) ∧
       z = ∑ c ∈ S, c ⊗ₜ[k] b c ∧ t z ∈ maximalIdeal R ^ n) :
    Composes α jΩ ∧ Augments α := by
  let I := RingHom.ker v
  let A := T ⧸ I
  have : I.IsPrime := RingHom.ker_isPrime _
  have : IsNoetherianRing T := Algebra.EssFiniteType.isNoetherianRing F _
  let q : T →ₐ[F] A := Ideal.Quotient.mkₐ F I
  have hq : ∀ z, v z = 0 → q z = 0 := fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  let a := q.toRingHom.comp (right k F)
  let u : T →ₐ[F] F := {toRingHom := val (ident k F), commutes' := val_left _}
  let w : T →ₐ[F] E :=
    { toRingHom := v
      commutes' := by
        intro x
        change v (x ⊗ₜ[k] (1:F)) = β x
        rw [hv,map_one,mul_one] }
  let ε := Ideal.Quotient.liftₐ I u (fun z hz => hx z hz)
  let j := Ideal.Quotient.liftₐ I w (fun _ h => h)
  constructor
  · apply compose_of_primary α jΩ hjΩ a _ hc ε _ j _ t hi hf v hv ht Z m hm
    · rintro _ hz
      obtain ⟨S,b,hb,rfl,hn⟩ := hZ _ hz
      exact compose_transfer α jΩ hjΩ hc t hi hf v hv ht q hq W n hW S id b hb hn
    · intro c
      change q (right k F (algebraMap k F c)) = _
      rw [← q.commutes]
      exact congrArg q (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := F) (B := F) c).symm
    · exact val_right (ident k F)
    · intro x
      change v ((1:F) ⊗ₜ[k] x) = α x
      rw [hv,map_one,one_mul]
  · intro ι _ x c z he
    let y := (∑ i, c i ⊗ₜ[k] x i) - (1:F) ⊗ₜ[k] z
    have hy : v y = 0 := by
      unfold y
      rw [map_sub,map_sum,hv,map_one,one_mul,sub_eq_zero,← he]
      exact Finset.sum_congr rfl fun i _ => by rw [hv,Algebra.smul_def]
    have h := hx y hy
    unfold y at h
    rw [map_sub,map_sum,sub_eq_zero] at h
    change ∑ i, c i * x i = 1 * z at h
    rwa [one_mul] at h

end BCHM.Bounded.Invariant
end

/-! # Generic jets as tensor relations -/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u
namespace BCHM.Bounded.Invariant
open GraphChange GrowthBound Separation Hasse
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K : Divisor X}
  {p d r B j : ℕ} {C : Diagonal K r} {y : C.Y.S} {τ : X.F →+* C.Y.F}
attribute [local instance] Variety.scalars
local notation "T" => X.F ⊗[k] X.F

section
variable (P : Above C y τ)
local instance : Algebra k (C.Y.S.presheaf.stalk y) := Hasse.scalars C y
local instance : Algebra X.F (C.Y.S.presheaf.stalk y) := stalkScalar C.Y y
local instance : Algebra X.F (C.Y.S.residueField y) := residueScalar C.Y y
local notation "R" => C.Y.S.presheaf.stalk y
local notation "E" => C.Y.S.residueField y
local notation "ι" => algebraMap R C.Y.S.functionField

def projection : X.F →+* E := (C.Y.S.residue y).hom.comp P.A.α.toRingHom
def restriction : T →+* E := (C.Y.S.residue y).hom.comp P.A.t

lemma beta (a : X.F) : P.A.β a = algebraMap X.F R a := by
  apply FaithfulSMul.algebraMap_injective _ C.Y.S.functionField
  rw [P.right]
  exact ((stalkInclusion C.Y y).commutes a).symm

lemma ground (c : k) : projection P (algebraMap k X.F c) =
    algebraMap X.F E (algebraMap k X.F c) := by
  change C.Y.S.residue y (P.A.α _) = C.Y.S.residue y (algebraMap X.F R _)
  rw [← beta,P.A.α.commutes,P.A.β.commutes]

lemma res_pure (c x : X.F) :
    restriction P (c ⊗ₜ[k] x) = algebraMap X.F E c * projection P x := by
  unfold restriction
  rw [RingHom.comp_apply,P.A.pure,map_mul,beta]
  rfl

lemma zero_iff (z : T) : restriction P z = 0 ↔ P.A.t z ∈ maximalIdeal R :=
  IsLocalRing.residue_eq_zero_iff _

lemma section_pure (c x : X.F) :
    ((ι).comp P.A.t) (c ⊗ₜ[k] x) = algebraMap X.F C.Y.F c * τ x := by
  rw [RingHom.comp_apply,P.A.pure,map_mul,P.right,P.left]

lemma global_section (hτ : MapsField C τ) {m : ℕ} {z : T}
    (hz : z ∈ sp k X.F (complete (-K) (m*r))) :
    ι (P.A.t z) ∈ complete C.L m := by
  have h : ι (P.A.t z) ∈ pulled C τ (m*r) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,hx,rfl⟩ := hz
      change ((ι).comp P.A.t) ((1:X.F) ⊗ₜ[k] x) ∈ _
      rw [section_pure,map_one,one_mul]
      exact pulled_mem C τ hx
    | zero => simp
    | add a b _ _ ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [Algebra.smul_def,map_mul,map_mul]
      have h' : ι (P.A.t (algebraMap X.F T c)) = algebraMap X.F C.Y.F c := by
        change ((ι).comp P.A.t) (c ⊗ₜ[k] (1:X.F)) = _
        rw [section_pure,map_one,mul_one]
      rw [h',← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha
  rw [← nsmul_complete]
  apply Session1.section_span_mem C.normal
  apply Submodule.span_mono _ h
  rintro _ ⟨b,hb,rfl⟩
  change τ b ∈ complete (m • C.L) 1
  rw [nsmul_complete]
  exact pull_section C τ hτ hb

lemma point_comparison (Q : Above C C.x τ) (hy : C.x ∈ closure ({y} : Set C.Y.S))
    (z : T) : ι (P.A.t z) =
      algebraMap (C.Y.S.presheaf.stalk C.x) C.Y.S.functionField (Q.A.t z) ∧
      (restriction P z = 0 → Q.A.t z ∈ maximalIdeal _) := by
  let h := specializes_iff_mem_closure.mpr hy
  have he : ((ι).comp P.A.t) z =
      ((algebraMap (C.Y.S.presheaf.stalk C.x) C.Y.S.functionField).comp Q.A.t) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [section_pure,section_pure]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
  refine ⟨he,fun hz => ?_⟩
  by_contra hn
  have hx : C.Y.S.presheaf.stalkSpecializes h (Q.A.t z) = P.A.t z := by
    apply FaithfulSMul.algebraMap_injective _ C.Y.S.functionField
    rw [RingHom.comp_apply,RingHom.comp_apply] at he
    rw [he]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (C.Y.S.presheaf.stalkSpecializes_comp (genericPoint_specializes y) h)) _
  exact (notMem_maximalIdeal.mpr ((notMem_maximalIdeal.mp hn).map
      (C.Y.S.presheaf.stalkSpecializes h).hom)) (hx.symm ▸ (zero_iff P z).mp hz)

lemma diagonal_kernel [CharP k p] (hp : p.Prime) (hd : topologicalKrullDim X.S = d)
    (Q : Above C C.x τ) (hτ : MapsField C τ) (z : T) :
    Q.A.t z ∈ maximalIdeal _ ↔ val (ident k X.F) z = 0 := by
  let Rx := C.Y.S.presheaf.stalk C.x
  letI := stalkScalar C.Y C.x
  let u := algebraMap Rx C.Y.S.functionField
  obtain ⟨_,α,ρ,_,hα,h₁,h₂,_⟩ := Moving.parameters hp hd C
  have he : CommRingCat.ofHom (u.comp α) = CommRingCat.ofHom τ := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [← fields C C.x α hα]
    exact hτ
  have ha (x) : Q.A.α x = α x := by
    apply FaithfulSMul.algebraMap_injective _ C.Y.S.functionField
    rw [Q.left]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x).symm
  have hr : RingHom.ker ρ = maximalIdeal Rx := eq_maximalIdeal
    (RingHom.ker_isMaximal_of_surjective ρ (fun y => ⟨α y,h₁ y⟩))
  have h (z : T) : ρ (Q.A.t z) = val (ident k X.F) z := by
    induction z using TensorProduct.inductionOn with
    | tmul c x => rw [Q.A.pure,map_mul,ha,beta,h₁,h₂]; rfl
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  rw [← hr,RingHom.mem_ker,h]

set_option maxHeartbeats 800000 in
lemma vanish_low [CharP k p] (hp : p.Prime) (hd : topologicalKrullDim X.S = d)
    (Q : Above C C.x τ) (hτ : MapsField C τ)
    (hy : componentAt (stableBase C.L C.x B) C.x y)
    (m : ℕ) (hm : 0 < m) (hc : Cartier (m • C.L))
    (z : T) (hz : z ∈ sp k X.F (complete (-K) (m*r)))
    (hz' : z ∈ ker (ident k X.F) ^ (m*B)) : restriction P z = 0 := by
  let s := ι (P.A.t z)
  have hs : s ∈ jets C.L C.x B m := by
    refine ⟨global_section P hτ hz,?_⟩
    obtain ⟨U,hU,h₀,h'⟩ := genericFrame C C.x Q.generic m
    refine ⟨1,⟨h₀,U,hU,h'⟩,Q.A.t z,?_,by rw [one_mul]; exact (point_comparison P Q hy.1 z).1.symm⟩
    have h : (ker (ident k X.F)).map Q.A.t ≤ maximalIdeal _ :=
      Ideal.map_le_iff_le_comap.mpr fun x hx => (diagonal_kernel hp hd Q hτ x).mpr hx
    apply Ideal.pow_right_mono h (m*B)
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hz'
  by_contra hn
  exact hy.2.1 (subset_closure (Set.mem_singleton y)) m hm hc s hs
    (P.generates (notMem_maximalIdeal.mp (mt (zero_iff P z).mpr hn)) rfl m)

set_option maxHeartbeats 1000000 in
theorem component_composes [CharP k p] (hp : p.Prime)
    (hd : topologicalKrullDim X.S = d) (Q : Above C C.x τ) (hτ : MapsField C τ)
    (hy : componentAt (stableBase C.L C.x B) C.x y)
    (hy' : componentAt (stableBase C.L C.x j) C.x y)
    (ho : ∀ m : ℕ, 0 < m → Cartier (m • C.L) →
      ∀ s ∈ jets C.L C.x j m, s ≠ 0 → Vanishes C.L m s y (m*B))
    {Ω : Type u} [Field Ω] [Algebra X.F Ω] (jΩ : E →+* Ω)
    (hjΩ : ∀ c, jΩ (projection P c) = algebraMap X.F Ω c) :
    Composes (projection P) jΩ ∧ Augments (projection P) := by
  obtain ⟨n,hn,hc,_⟩ := C.pull
  obtain ⟨m,hm,hstab⟩ := stable C.L C.x j hn hc
  obtain ⟨hc,hstable⟩ := hstab m hm (dvd_refl m)
  rw [hstable] at hy'
  let V := jets C.L C.x j m
  let W := complete (-K) (m*r)
  let Z : Set T := {z | ∃ (S : Finset X.F) (b : X.F → X.F), (∀ c ∈ S, b c ∈ W) ∧
    z = ∑ c ∈ S, c ⊗ₜ[k] b c ∧ P.A.t z ∈ maximalIdeal R ^ (m*B)}
  have hg := genericFrame C y P.generic m
  obtain ⟨l,hl⟩ := Loss.primary C.normal hg V (fun _ h => h.1) hy'
  have hl' : maximalIdeal R ^ l ≤ Ideal.span (P.A.t '' Z) := by
    refine hl.trans (Ideal.span_le.mpr ?_)
    rintro z ⟨s,hs,he⟩
    rw [one_mul] at he
    have hin : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
    by_cases h₀ : s = 0
    · have h' : z = 0 := hin (by rw [map_zero,he,h₀])
      rw [h']
      exact Ideal.zero_mem _
    obtain ⟨S,b,hb,hs'⟩ := full_sections C τ hτ ((ι).comp P.A.t) (section_pure P)
      (hin.comp P.A.injective) m s hs.1 h₀
    let w := ∑ c ∈ S, c ⊗ₜ[k] b c
    have hw : P.A.t w = z := by
      apply hin
      change ((ι).comp P.A.t) w = _
      rw [he,hs']
      unfold w
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => section_pure _ _ _
    refine Ideal.subset_span (show z ∈ P.A.t '' Z from ⟨w,?_,hw⟩)
    refine ⟨S,b,hb,rfl,?_⟩
    rw [hw]
    exact Loss.vanishing C.normal hg (ho m hm hc s hs h₀) z (by rw [he,one_mul])
  have : Algebra.EssFiniteType k X.F :=
    IntermediateField.fg_top_iff.mp (finiteRationalGenerators X)
  exact generic_composes (projection P) jΩ hjΩ (ground P) P.A.t P.A.injective P.A.frac
    (restriction P) (res_pure P) (zero_iff P)
    (fun z hz => (diagonal_kernel hp hd Q hτ z).mp ((point_comparison P Q hy.1 z).2 hz))
    W (m*B) (vanish_low P hp hd Q hτ hy m hm hc) Z l hl' (fun z hz => hz)

end
end BCHM.Bounded.Invariant
end

/-! # Bounding the degree of a transcendence basis of ratios

Independent elements over the projection field can be cleared
simultaneously in one degree. Multiplying them by monomials in the
projection variables gives a lower bound on the restricted Hilbert
function.
-/
@[expose] public noncomputable section
open scoped Classical
open Module
universe u
namespace BCHM.Bounded.Invariant
open GrowthBound
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {f n : ℕ}

structure Series (F E : Type u) [Field F] [Field E] [Algebra F E] where
  V : ℕ → Submodule F E
  one : 1 ∈ V 0
  mul : ∀ i j, ∀ x ∈ V i, ∀ y ∈ V j, x*y ∈ V (i+j)
  mono : Monotone V
  top : IntermediateField.adjoin F (V 1 : Set E) = ⊤

namespace Series
variable (S : Series F E)

lemma rational (x : E) : ∃ a ∈ Algebra.adjoin F (S.V 1 : Set E),
    ∃ b ∈ Algebra.adjoin F (S.V 1 : Set E), x = a/b :=
  IntermediateField.mem_adjoin_iff_div.mp (by rw [S.top]; trivial)

lemma basis (hd : Algebra.trdeg F E = f) :
    ∃ v : Fin f → E, (∀ i, v i ∈ S.V 1) ∧ AlgebraicIndependent F v := by
  have : Algebra.IsAlgebraic (Algebra.adjoin F (S.V 1 : Set E)) E := by
    constructor
    intro x
    obtain ⟨a,ha,b,hb,rfl⟩ := S.rational x
    exact fractionAlgebraic _ _ _ ha hb
  obtain ⟨U,hU,hu⟩ := exists_isTranscendenceBasis_subset (R := F) (S.V 1 : Set E)
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hu.cardinalMk_eq_trdeg.trans hd)
  exact ⟨_,fun i => hU (e.symm i).property,hu.1.comp e.symm e.symm.injective⟩

lemma spans {x : E} (hx : x ∈ Algebra.adjoin F (S.V 1 : Set E)) : ∃ n, x ∈ S.V n := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,hx⟩
  | algebraMap c =>
    refine ⟨0,?_⟩
    simpa [Algebra.smul_def] using (S.V 0).smul_mem c S.one
  | add x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨i+j,Submodule.add_mem _ (S.mono (by omega : i ≤ i+j) hi)
      (S.mono (by omega : j ≤ i+j) hj)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨i+j,S.mul _ _ _ hi _ hj⟩

lemma denominator (x : E) : ∃ n, ∃ c ∈ S.V n, c ≠ 0 ∧ c*x ∈ S.V n := by
  by_cases h : x = 0
  · exact ⟨0,1,S.one,one_ne_zero,by simp [h]⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := S.rational x
  have h' : b ≠ 0 := by rintro rfl; simp at h
  obtain ⟨i,hi⟩ := S.spans ha
  obtain ⟨j,hj⟩ := S.spans hb
  exact ⟨i+j,b,S.mono (by omega : j ≤ i+j) hj,h',by
    rw [mul_div_cancel₀ _ h']
    exact S.mono (by omega : i ≤ i+j) hi⟩

lemma common (U : Finset E) :
    ∃ n, ∃ c ∈ S.V n, c ≠ 0 ∧ ∀ x ∈ U, c*x ∈ S.V n := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,1,S.one,one_ne_zero,by simp⟩
  | @insert x U _ ih =>
    obtain ⟨i,c,hc,hc',hu⟩ := ih
    obtain ⟨j,b,hb,hb',hx⟩ := S.denominator x
    refine ⟨i+j,c*b,S.mul _ _ _ hc _ hb,mul_ne_zero hc' hb',?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · rw [mul_assoc]; exact S.mul _ _ _ hc _ hx
    rw [mul_right_comm]
    exact S.mul _ _ _ (hu y hy) _ hb

lemma power (x : E) (hx : x ∈ S.V 1) (n : ℕ) : x^n ∈ S.V n := by
  induction n with
  | zero => rw [pow_zero]; exact S.one
  | succ n ih => rw [pow_succ]; exact S.mul _ _ _ ih _ hx

lemma word_mem (v : Fin f → E) (hv : ∀ i, v i ∈ S.V 1) (m : ℕ)
    (a : Sym (Fin (f+1)) m) : words v m a ∈ S.V m := by
  have h (U : Finset (Fin f)) :
      (∏ i ∈ U, v i ^ count m a i.succ) ∈ S.V (∑ i ∈ U, count m a i.succ) := by
    induction U using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact S.one
    | @insert i U hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact S.mul _ _ _ (S.power _ (hv i) _) _ ih
  apply S.mono _ (h Finset.univ)
  have h' := sum_count a
  rw [Fin.sum_univ_succ] at h'
  omega

lemma words_independent {v : Fin f → E} (hi : AlgebraicIndependent F v) (m : ℕ) :
    LinearIndependent F (words v m) := by
  let e := fun a : Sym (Fin (f+1)) m =>
    Finsupp.equivFunOnFinite.symm (fun i : Fin f => count m a i.succ)
  have he : Function.Injective e := by
    intro a b h
    have h' : ∀ i : Fin f, count m a i.succ = count m b i.succ := by
      simpa [e,funext_iff] using congrArg Finsupp.equivFunOnFinite h
    have h₀ : count m a 0 = count m b 0 := by
      have ha := sum_count a
      have hb := sum_count b
      rw [Fin.sum_univ_succ] at ha hb
      simp_rw [h'] at ha
      omega
    exact Subtype.ext (Multiset.ext.mpr (Fin.cases h₀ h'))
  let B := MvPolynomial.basisMonomials (Fin f) F
  have h' := (B.linearIndependent.comp e he).map' (MvPolynomial.aeval (R := F) v).toLinearMap
    (LinearMap.ker_eq_bot.mpr hi)
  convert h' using 1
  funext a
  change _ = MvPolynomial.aeval v (MvPolynomial.monomial (e a) (1:F))
  rw [MvPolynomial.aeval_monomial,map_one,one_mul,Finsupp.prod_fintype (e a) _
    (fun _ => pow_zero _)]
  simp [e,words]

lemma independent_products {v : Fin f → E} (hi : AlgebraicIndependent F v)
    (u : Fin n → E) (hu : LinearIndependent (IntermediateField.adjoin F (Set.range v)) u)
    (c : E) (hc : c ≠ 0) (m : ℕ) : LinearIndependent F
       (fun z : Fin n × Sym (Fin (f+1)) m => words v m z.2 * (c * u z.1)) := by
  let L := IntermediateField.adjoin F (Set.range v)
  let A := Sym (Fin (f+1)) m
  have hw (a : A) : words v m a ∈ L :=
    prod_mem fun i _ => pow_mem (IntermediateField.subset_adjoin F _ (Set.mem_range_self i)) _
  apply Fintype.linearIndependent_iff.mpr
  intro r hr z
  let b (i : Fin n) : L := ∑ a : A, r (i,a) • (⟨words v m a,hw a⟩ : L)
  have hb : ∑ i, b i • u i = 0 := by
    apply (mul_eq_zero.mp (show c * (∑ i, b i • u i) = 0 from ?_)).resolve_left hc
    rw [Fintype.sum_prod_type] at hr
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hr
    unfold b
    rw [Finset.sum_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_assoc,mul_smul_comm]
    congr 1
    change c * (words v m a * u i) = _
    ring
  have h := Fintype.linearIndependent_iff.mp hu b hb z.1
  have h' := congrArg L.val h
  apply Fintype.linearIndependent_iff.mp (words_independent hi m) (fun a => r (z.1,a)) _ z.2
  simpa only [b,map_sum,map_smul,map_zero] using! h'

lemma growth_lower {v : Fin f → E} (hv : ∀ i, v i ∈ S.V 1)
    (hi : AlgebraicIndependent F v)
    (u : Fin n → E) (hu : LinearIndependent (IntermediateField.adjoin F (Set.range v)) u) :
    ∃ N, ∀ m l : ℕ, m + N ≤ l → Module.Finite F (S.V l) →
        n * Fintype.card (Sym (Fin (f+1)) m) ≤ finrank F (S.V l) := by
  obtain ⟨N,c,_,hc,hw⟩ := S.common (Finset.univ.image u)
  refine ⟨N,fun m l h hfin => ?_⟩
  have h' := independent_products hi u hu c hc m
  have hh : Submodule.span F (Set.range fun z : Fin n × Sym (Fin (f+1)) m =>
      words v m z.2 * (c * u z.1)) ≤ S.V l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact S.mono h (S.mul _ _ _ (S.word_mem v hv m _) _
      (hw _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)))
  simpa only [finrank_span_eq_card h',Fintype.card_prod,Fintype.card_fin] using
    Submodule.finrank_mono hh

end Series
end BCHM.Bounded.Invariant
end

/-! # Generic nilpotence from restricted section growth -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Filter Module
universe u
namespace BCHM.Bounded.Invariant
open GraphChange GrowthBound Separation Hasse
variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  {f h D : ℕ} {w : ℝ} {A : ℕ → ℕ}

lemma projection_degree (S : Series F E) (hd : Algebra.trdeg F E = f)
    (hh : 0 < h) (hg : Growth A f ((h:ℝ)^f * w))
    (hb : ∀ m, Module.Finite F (S.V (m*h)) ∧ finrank F (S.V (m*h)) ≤ A m)
    (hD : 2^f * w ≤ D) :
    ∃ v : Fin f → E, AlgebraicIndependent F v ∧
      Module.Finite (IntermediateField.adjoin F (Set.range v)) E ∧
      finrank (IntermediateField.adjoin F (Set.range v)) E ≤ D := by
  obtain ⟨v,hv,hi⟩ := S.basis hd
  let L := IntermediateField.adjoin F (Set.range v)
  have h : Module.rank L E < ((D+1:ℕ) : Cardinal) := by
    by_contra! hn
    obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_rank hn
    obtain ⟨N,hN⟩ := S.growth_lower hv hi u hu
    have hl : ((D:ℝ)+1)*h^f ≤ (2:ℝ)^f*((h:ℝ)^f*w) := by
      have hg' := Loss.growth_scale hg 2 (by decide)
      rw [Nat.cast_ofNat] at hg'
      apply ge_of_tendsto (show Tendsto _ atTop _ from hg')
      filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N] with m hm hm'
      have h' := hN (m*h) (m*2*h) (by
        have := hm'.trans (Nat.le_mul_of_pos_right m hh)
        rw [mul_right_comm,mul_two]
        omega) (hb _).1
      have h'' : ((D:ℝ)+1) * Fintype.card (Sym (Fin (f+1)) (m*h)) ≤ A (m*2) := by
        exact_mod_cast h'.trans (hb _).2
      rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow,mul_comm (h:ℝ),← Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (size f (m*h)) (by positivity : 0 ≤ (D:ℝ)+1)).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h'' (by positivity))
    have h' : ((D:ℝ)+1) ≤ 2^f*w := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (h:ℝ)^f)
      rwa [mul_right_comm,mul_assoc]
    linarith
  have := Module.finite_of_rank_lt_nat h
  exact ⟨v,hi,this,Nat.lt_succ_iff.mp (by rw [← finrank_eq_rank] at h; exact_mod_cast h)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K : Divisor X}
  {r : ℕ} {C : Diagonal K r} {y : C.Y.S} {τ : X.F →+* C.Y.F}
attribute [local instance] Variety.scalars
local instance : Algebra k (C.Y.S.presheaf.stalk y) := Hasse.scalars C y
local instance : Algebra X.F (C.Y.S.presheaf.stalk y) := stalkScalar C.Y y
local instance : Algebra X.F (C.Y.S.residueField y) := residueScalar C.Y y
local notation "R" => C.Y.S.presheaf.stalk y
local notation "κ" => C.Y.S.residueField y
local notation "ι" => algebraMap R C.Y.S.functionField
variable (P : Above C y τ) {a : X.F}

lemma projection_top (hr : FirstDegree K r) (ha : a ≠ 0) :
    IntermediateField.adjoin X.F (Submodule.span X.F
      (projection P '' scaled (-K) r a 1) : Set κ) = ⊤ := by
  let L := IntermediateField.adjoin X.F (Submodule.span X.F
    (projection P '' scaled (-K) r a 1) : Set κ)
  have h (x : X.F) : projection P x ∈ L := by
    have hx : x ∈ IntermediateField.adjoin k (scaled (-K) r a 1) := by
      rw [ratios_scaled hr.1.2 ha]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Submodule.subset_span ⟨x,hx,rfl⟩)
    | algebraMap c => rw [ground]; exact L.algebraMap_mem _
    | inv x _ hx => rw [map_inv₀]; exact L.inv_mem hx
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact L.mul_mem hx hy
  have hh (z) : restriction P z ∈ L := by
    induction z using TensorProduct.inductionOn with
    | tmul c x => rw [res_pure]; exact L.mul_mem (L.algebraMap_mem _) (h x)
    | add x y hx hy => rw [map_add]; exact L.add_mem hx hy
  refine top_unique fun x _ => ?_
  obtain ⟨u,rfl⟩ := C.Y.S.residue_surjective y x
  obtain ⟨z,s,hs,hu⟩ := P.A.frac u
  have he : C.Y.S.residue y u = restriction P z / restriction P s := by
    apply (eq_div_iff ((hs.map (C.Y.S.residue y).hom).ne_zero)).mpr
    exact (map_mul (C.Y.S.residue y).hom _ _).symm.trans (congrArg _ hu)
  rw [he]
  exact L.div_mem (hh _) (hh _)

def systemSeries (hr : FirstDegree K r) (ha : a ∈ complete (-K) r) (ha' : a ≠ 0) :
    Series X.F κ where
  V m := Submodule.span X.F (projection P '' scaled (-K) r a m)
  one := Submodule.subset_span ⟨1,one_scaled ha 0,map_one _⟩
  mono := by
    intro i j hij
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
    exact Submodule.span_mono (Set.image_mono (fun x hx =>
      by simpa using scaled_mul hx (one_scaled ha n)))
  mul := by
    intro i j x hx y hy
    open scoped Pointwise in
      have h : Submodule.span X.F (projection P '' scaled (-K) r a i) *
          Submodule.span X.F (projection P '' scaled (-K) r a j) ≤
          Submodule.span X.F (projection P '' scaled (-K) r a (i+j)) := by
        rw [Submodule.span_mul_span]
        apply Submodule.span_mono
        rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
        exact ⟨u*v,scaled_mul hu hv,map_mul _ _ _⟩
    exact h (Submodule.mul_mem_mul hx hy)
  top := projection_top P hr ha'

lemma finite_restrictions (m : ℕ) (t : C.Y.F)
    (hf : Module.Finite X.F (Submodule.span X.F (complete C.L m))) :
    Module.Finite X.F (Submodule.span X.F (restrictions C.L m y t)) := by
  let i := stalkInclusion C.Y y
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective _ C.Y.S.functionField
  obtain ⟨g,hg⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let V := Submodule.span X.F (complete C.L m)
  let f := (stalkResidue C.Y y).toLinearMap.comp (g.comp (LinearMap.mulRight X.F t))
  have hle : Submodule.span X.F (restrictions C.L m y t) ≤ V.map f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,z,hz,rfl⟩
    refine ⟨s,Submodule.subset_span hs,?_⟩
    change C.Y.S.residue y (g (s*t)) = _
    rw [← hz]
    exact congrArg _ (DFunLike.congr_fun hg z)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)

lemma compare_rank (hτ : MapsField C τ) (hr : FirstDegree K r) (ha : a ∈ complete (-K) r)
    (ha' : a ≠ 0) (m : ℕ) {t : C.Y.F} (ht : LocalEquation (m • C.L) y t)
    (hf : Module.Finite X.F (Submodule.span X.F (complete C.L m))) :
    let V := (systemSeries P hr ha ha').V m
    Module.Finite X.F V ∧ finrank X.F V ≤ finrank X.F (Submodule.span X.F (restrictions C.L m y t)) := by
  obtain ⟨u,hu,hu'⟩ := Session1.ratio_unit C.normal ht (genericFrame C y P.generic m)
  rw [div_one] at hu'
  let b := u * P.A.α (a^m)
  let c := C.Y.S.residue y b
  have hc : c ≠ 0 := (hu.mul ((isUnit_iff_ne_zero.mpr
    (pow_ne_zero _ ha')).map P.A.α) |>.map (C.Y.S.residue y).hom).ne_zero
  let e := GrowthBound.shift X.F c hc
  let V := (systemSeries P hr ha ha').V m
  let W := Submodule.span X.F (restrictions C.L m y t)
  have h : V.map e.toLinearMap ≤ W := by
    change (Submodule.span _ _).map _ ≤ _
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨τ (x*a^m),pull_section C τ hτ hx,b * P.A.α x,?_,?_⟩
    · unfold b
      rw [map_mul,map_mul,hu',P.left,P.left,map_mul]; ring
    change C.Y.S.residue y (b * _) = c * projection P x
    rw [map_mul]
    rfl
  have := finite_restrictions (y := y) m t hf
  let f := (e.toLinearMap.comp V.subtype).codRestrict W
    (fun x => h ⟨_,x.property,rfl⟩)
  have hin : Function.Injective f := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  exact ⟨Module.Finite.of_injective f hin,LinearMap.finrank_le_finrank_of_injective hin⟩

include P in
lemma projected_rank (hτ : MapsField C τ) (hr : FirstDegree K r) (ha : a ∈ complete (-K) r)
    (ha' : a ≠ 0) (hd : topologicalKrullDim (closure ({y} : Set C.Y.S)) = f)
    (hp : Stacks.HProjective.IsHProjective X.toSpec) (hA : AbsoluteAmple C.L)
    (hw : DegreeAt C.L y f w) (hD : 2^f * w ≤ D) :
    ∃ v : Fin f → κ, AlgebraicIndependent X.F v ∧
      Module.Finite (IntermediateField.adjoin X.F (Set.range v)) κ ∧
      finrank (IntermediateField.adjoin X.F (Set.range v)) κ ≤ D := by
  have := C.Y.locallyFiniteType
  rw [topologicalKrullDim_closure_singleton_eq_trdeg X.F C.Y.S C.Y.toSpec y] at hd
  obtain ⟨l,t,hl,_,ht,hg⟩ := hw
  have hp' := Moving.projective C hp
  obtain ⟨_,_,_,he⟩ := Loss.embedding_of_ample C.normal hp' hA
  refine projection_degree (systemSeries P hr ha ha')
    (Cardinal.toENat_eq_natCast.mp (WithBot.coe_injective hd)) hl hg ?_ hD
  intro m
  have ht' := Loss.power_equation (Loss.from_eqn ht) m
  rw [← mul_smul] at ht'
  apply compare_rank P hτ hr ha ha' _ ht'
  rw [← nsmul_complete]
  exact finite_all C.normal hp' he _

end BCHM.Bounded.Invariant
end

/-! # Bounding the multiplicity of the geometric generic fibre

Once Frobenius kills the maximal ideal, it gives an embedding of the
residue field into the local ring. Monomials of exponent less than its
degree in the two systems of field coordinates span over this field.
-/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open IsLocalRing Module
universe u
namespace BCHM.Bounded.Invariant
variable {F k R : Type u} [Field F] [Field k] [Algebra k F] [CommRing R] [IsLocalRing R]
    {p d e : ℕ}

set_option maxHeartbeats 800000 in
lemma length_of_tensor [CharP R p] (hp : p.Prime)
    (x : Fin d → F) (hx : BB.PowerCoordinates x (p^e))
    (a b : F →+* R)
    (t : F ⊗[k] F →+* R) (ht : ∀ u v, t (u ⊗ₜ[k] v) = b u * a v)
    (hf : ∀ r, ∃ z s, IsUnit (t s) ∧ r * t s = t z)
    (h : ∀ z ∈ maximalIdeal R, z^(p^e) = 0) :
    Module.length R R ≤ ((p^e)^d * (p^e)^d : ℕ) := by
  letI : Fact p.Prime := ⟨hp⟩
  let Q := p^e
  let K := R ⧸ maximalIdeal R
  letI : Field K := Ideal.Quotient.field _
  let q := Ideal.Quotient.mk (maximalIdeal R)
  let i : K →+* R := Ideal.Quotient.lift (maximalIdeal R) (iterateFrobenius R p e) h
  letI : Algebra K R := i.toAlgebra
  let J := Fin d → Fin Q
  let w (u : J) := ∏ j, x j ^ (u j).val
  let v (u : J × J) := b (w u.1) * a (w u.2)
  let V := Submodule.span K (Set.range v)
  have hpow (z : R) {y : R} (hy : y ∈ V) : z^Q * y ∈ V := by
    have h' := V.smul_mem (q z) hy
    rw [Algebra.smul_def] at h'
    exact h'
  have hg (z) : t z ∈ V := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact V.add_mem hx hy
    | tmul c y =>
      obtain ⟨u,hu⟩ := hx c
      obtain ⟨r,hr⟩ := hx y
      rw [ht,hu,hr,map_sum,map_sum,Finset.sum_mul]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_mul,map_mul,map_pow,map_pow,mul_mul_mul_comm,← mul_pow]
      exact hpow _ (Submodule.subset_span ⟨(l,j),rfl⟩)
  have hV : V = ⊤ := by
    refine top_unique fun r _ => ?_
    obtain ⟨z,s,hs,hr⟩ := hf r
    obtain ⟨u,hu⟩ := hs.exists_left_inv
    have h' := hpow u (hg (z*s^(Q-1)))
    rw [map_mul,map_pow,← hr,mul_assoc,← pow_succ',Nat.sub_add_cancel (pow_pos hp.pos _),
      mul_left_comm,← mul_pow,hu,one_pow,mul_one] at h'
    exact h'
  have hf : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range v)
  have : Module.Finite K R := by
    rw [hV] at hf
    exact Module.Finite.of_surjective (Submodule.subtype ⊤) (fun x => ⟨⟨x,trivial⟩,rfl⟩)
  have hlen := Submodule.length_le_length_restrictScalars K (⊤ : Submodule R R)
  rw [Module.length_top,Submodule.restrictScalars_top,Module.length_top,Module.length_eq_finrank K R] at hlen
  have hcard := finrank_range_le_card (R := K) v
  change finrank K V ≤ _ at hcard
  rw [hV,finrank_top] at hcard
  exact hlen.trans (by exact_mod_cast (show finrank K R ≤ Q^d*Q^d from
    by simpa [J,Fintype.card_fun] using hcard))

variable {E A : Type u} [Field E] [Algebra F E] [CommRing A] [IsLocalRing A]

lemma tensor_stalk_length [CharP F p] (hp : p.Prime)
    (x : Fin d → F) (hx : BB.PowerCoordinates x (p^e))
    (α : F →+* E) (hn : Normalized α (p^e)) (ha : Augments α)
    (v : F ⊗[k] F →+* E) (hv : ∀ c x, v (c ⊗ₜ[k] x) = algebraMap F E c * α x)
    (a b : F →+* A)
    (t : F ⊗[k] F →+* A) (ht : ∀ u v, t (u ⊗ₜ[k] v) = b u * a v)
    (hf : ∀ r, ∃ z s, IsUnit (t s) ∧ r * t s = t z)
    (hker : ∀ z, v z = 0 ↔ t z ∈ maximalIdeal A)
    (g : A →+* R) (hg : Function.Surjective g) (hl : ∀ c, α c = algebraMap F E c → g (b c) = g (a c)) :
    Module.length R R ≤ ((p^e)^d * (p^e)^d : ℕ) := by
  have : CharP R p := CharP.of_ringHom_of_ne_zero (g.comp a) p hp.ne_zero
  refine length_of_tensor hp x hx (g.comp a) (g.comp b) (g.comp t)
    (fun u v => by rw [RingHom.comp_apply,ht,map_mul]; rfl) ?_ ?_
  · intro r
    obtain ⟨z,rfl⟩ := hg r
    obtain ⟨u,s,hs,hz⟩ := hf z
    exact ⟨u,s,hs.map g,(map_mul g _ _).symm.trans (congrArg _ hz)⟩
  intro r hr
  obtain ⟨z,rfl⟩ := hg r
  obtain ⟨u,s,hs,hz⟩ := hf z
  have hu : v u = 0 := (hker _).mpr (by
    rw [← hz]
    exact Ideal.mul_mem_right _ _ (mem_nonunits_iff.mpr
      fun h => mem_nonunits_iff.mp hr (h.map g)))
  apply ((hs.map g).pow (p^e)).mul_right_cancel
  rw [zero_mul,← mul_pow,← map_mul,hz]
  exact tensor_vanish hp α hn ha (g.comp b) (g.comp a) hl (g.comp t)
    (fun c x => by rw [RingHom.comp_apply,ht,map_mul]; rfl) v hv u hu

end BCHM.Bounded.Invariant
end

/-! # The reduced parameter graph, and the possibly nonreduced fibre -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
  Stacks.HProjective
universe u
namespace BCHM.Bounded.Invariant
open GraphChange GrowthBound
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {r : ℕ}
attribute [local instance] Variety.scalars
variable {L : IntermediateField k X.F}

structure Graph (C : Diagonal K r) (L : IntermediateField k X.F) where
  S : Variety L
  π : S.S ⟶ X.S
  e : X.F ≃+* S.F
  T : Scheme.{u}
  a : T ⟶ S.S
  i : T ⟶ C.Y.S
  projective : IsHProjective S.toSpec
  overK : π ≫ X.toSpec = S.toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))
  generic : S.S.fromSpecStalk (genericPoint S.S) ≫ π =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)
  scalar : ∀ x : L, e x.val = algebraMap L S.F x
  pull : IsPullback a (i ≫ C.Y.toSpec) S.toSpec (Spec.map (CommRingCat.ofHom L.subtype))
  comp : i ≫ C.π = a ≫ π
  closed : IsClosedImmersion i

open Scheme.IdealSheafData in
lemma model (L : Type u) [Field L] {F : Type u} [Field F] {U : Scheme.{u}}
    (v : U ⟶ Spec (.of L)) (hv : IsHProjective v) (g : Spec (.of F) ⟶ U) :
    ∃ (S : Variety L) (j : S.S ⟶ U) (b : Spec (.of F) ⟶ S.S),
      IsClosedImmersion j ∧ IsHProjective S.toSpec ∧ j ≫ v = S.toSpec ∧ b ≫ j = g ∧
      b (closedPoint F) = genericPoint S.S := by
  let p := g (closedPoint F)
  let I := vanishingIdeal (Closeds.closure ({p} : Set U))
  let j := I.subschemeι
  have hj : Set.range j = closure ({p} : Set U) := range_subschemeι_vanishingIdeal _
  have : IrreducibleSpace I.subscheme := irreducibleSpace_subscheme _ _
    (hj.symm ▸ isIrreducible_singleton.closure)
  have : AlgebraicGeometry.IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have hp : IsProjectiveMorphism (j ≫ v) := IsHProjective.comp_isClosedImmersion j hv
  have : IsProper (j ≫ v) := isProper_of_isProjectiveMorphism _ hp
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (j ≫ v)
  let S : Variety L := ⟨I.subscheme,j ≫ v,IsHProjective.isHQuasiProjective hp⟩
  have hk : j.ker ≤ g.ker := by
    rw [← map_bot g,← Scheme.nilradical_eq_bot,← vanishingIdeal_top,map_vanishingIdeal,
      ← le_support_iff_le_vanishingIdeal,Closeds.closure_le,Closeds.coe_top,Set.image_univ]
    apply Set.Subset.trans _ j.range_subset_ker_support
    rw [hj]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum F) x (closedPoint F)]
    exact subset_closure rfl
  let b := IsClosedImmersion.lift j g hk
  have hb : b ≫ j = g := IsClosedImmersion.lift_fac j g hk
  refine ⟨S,j,b,inferInstance,hp,rfl,hb,?_⟩
  apply j.isClosedEmbedding.injective
  have he : j (b (closedPoint F)) = p := by
    exact congrArg (fun g : Spec (.of F) ⟶ U => g (closedPoint F)) hb
  have hgen := (genericPoint_specializes (b (closedPoint F))).map j.continuous
  rw [he] at hgen ⊢
  exact ((specializes_iff_mem_closure.mpr (hj ▸ Set.mem_range_self (genericPoint S.S))).antisymm hgen).eq

lemma generic_equiv (S : Variety L) (π : S.S ⟶ X.S) (b : Spec (.of X.F) ⟶ S.S)
    (hb : b (closedPoint X.F) = genericPoint S.S)
    (hπ : b ≫ π = X.S.fromSpecStalk (genericPoint X.S))
    (hL : b ≫ S.toSpec = Spec.map (CommRingCat.ofHom L.subtype)) :
    ∃ e : X.F ≃+* S.F, (S.S.fromSpecStalk (genericPoint S.S) ≫ π =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S)) ∧
      ∀ x : L, e x.val = algebraMap L S.F x := by
  obtain ⟨ρ,hρ⟩ := from_generic b hb
  have hπ' : π (genericPoint S.S) = genericPoint X.S := by
    rw [← hb]
    change (b ≫ π) (closedPoint X.F) = _
    rw [hπ]
    exact Scheme.fromSpecStalk_closedPoint
  obtain ⟨δ,hδ⟩ := from_generic (S.S.fromSpecStalk (genericPoint S.S) ≫ π)
    (by erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint,hπ'])
  have he : CommRingCat.ofHom δ ≫ CommRingCat.ofHom ρ = 𝟙 _ := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [Spec.map_comp,Category.assoc,hδ,← Category.assoc,hρ,hπ,Spec.map_id]
    exact (Category.id_comp _).symm
  have h : CommRingCat.ofHom (algebraMap L S.F) ≫ CommRingCat.ofHom ρ =
      CommRingCat.ofHom L.subtype := by
    apply Spec.map_injective
    rw [Spec.map_comp,← generic_map S,← Category.assoc,hρ,hL]
  have h' : ∀ x, ρ (δ x) = x := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he)
  let e := RingEquiv.ofBijective δ ⟨δ.injective,fun x => ⟨ρ x,ρ.injective (h' _)⟩⟩
  refine ⟨e,hδ.symm,fun x => ρ.injective ?_⟩
  change ρ (δ x.val) = _
  rw [h']
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x).symm

set_option maxHeartbeats 800000 in
lemma graph (C : Diagonal K r) (L : IntermediateField k X.F)
    (hp : IsHProjective X.toSpec) : Nonempty (Graph C L) := by
  let e : Spec (.of X.F) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom L.subtype)
  let v := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let U := pullback X.toSpec v
  let u := pullback.fst X.toSpec v
  let w := pullback.snd X.toSpec v
  have hw : IsHProjective w := IsProjectiveMorphism.baseChange hp _
  let b := X.S.fromSpecStalk (genericPoint X.S)
  have hb : b ≫ X.toSpec = e ≫ v := by
    unfold b e v
    rw [generic_map,← Spec.map_comp]
    rfl
  let g : Spec (.of X.F) ⟶ U := pullback.lift b e hb
  obtain ⟨S,j,b',hj,hs,hv,hg,hb'⟩ := model L w hw g
  let π := j ≫ u
  have hπ : b' ≫ π = b := by rw [← Category.assoc,hg]; exact pullback.lift_fst _ _ _
  have hL : b' ≫ S.toSpec = e := by rw [← hv,← Category.assoc,hg]; exact pullback.lift_snd _ _ _
  obtain ⟨f,hf,hf'⟩ := generic_equiv S π b' hb' hπ hL
  have hC : IsPullback C.π C.Y.toSpec X.toSpec (e ≫ v) := by
    unfold e v
    rw [← Spec.map_comp]
    exact C.base
  let d : C.Y.S ⟶ U := pullback.lift C.π (C.Y.toSpec ≫ e) (by rw [Category.assoc,hC.w])
  have hd : IsPullback d C.Y.toSpec w e := by
    apply IsPullback.of_right _ (show d ≫ w = _ from pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
    rw [show d ≫ u = _ from pullback.lift_fst _ _ _]
    exact hC
  let T := pullback j d
  let a := pullback.fst j d
  let i := pullback.snd j d
  have h : IsPullback a i j d := IsPullback.of_hasPullback _ _
  refine ⟨⟨S,π,f,T,a,i,hs,?_,hf,hf',?_,?_,inferInstance⟩⟩
  · rw [← hv,Category.assoc,Category.assoc]
    exact congrArg (j ≫ ·) pullback.condition
  · rw [← hv]; exact h.paste_vert hd
  · unfold π
    rw [← Category.assoc,h.w,Category.assoc]
    exact congrArg (i ≫ ·) (pullback.lift_fst _ _ _).symm

lemma Graph.dimension {C : Diagonal K r} (G : Graph C L)
    {y : C.Y.S} (him : Set.range G.i = closure ({y} : Set C.Y.S)) :
    topologicalKrullDim G.S.S = topologicalKrullDim (closure ({y} : Set C.Y.S)) := by
  have := G.S.locallyFiniteType
  have := G.closed
  rw [← topologicalKrullDim_baseChange L X.F G.a (G.i ≫ C.Y.toSpec) G.S.toSpec G.pull]
  exact (G.i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr him)).isHomeomorph.topologicalKrullDim_eq

end BCHM.Bounded.Invariant
end

/-! # The image of the descended fibre

Over the generic point the tensor relations determine a unique reduced
support. Going down for a flat morphism then gives the support everywhere.
-/
@[expose] public noncomputable section
open scoped Classical TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
universe u
namespace BCHM.Bounded.Invariant
open GraphChange GrowthBound Separation Hasse
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {K : Divisor X} {r p e : ℕ}
  {C : Diagonal K r} {L : IntermediateField k X.F}
local notation "T" => X.F ⊗[k] X.F

lemma tensor_map (C : Diagonal K r) :
    ∃ g : Spec (.of T) ⟶ C.Y.S,
      ∀ {A : Type u} [CommRing A] (m : Spec (.of A) ⟶ C.Y.S)
        (a b : X.F →+* A) (t : T →+* A), (∀ c x, t (c ⊗ₜ[k] x) = b c * a x) →
        m ≫ C.π = Spec.map (CommRingCat.ofHom a) ≫ X.S.fromSpecStalk (genericPoint X.S) →
        m ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom b) →
        Spec.map (CommRingCat.ofHom t) ≫ g = m := by
  let u := Spec.map (CommRingCat.ofHom (right k X.F (F := X.F)))
  let v := Spec.map (CommRingCat.ofHom (left k X.F (E := X.F)))
  let j := X.S.fromSpecStalk (genericPoint X.S)
  have h : (u ≫ j) ≫ X.toSpec = v ≫ Spec.map (CommRingCat.ofHom (algebraMap k X.F)) := by
    unfold u j v
    rw [Category.assoc,generic_map,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := X.F) (B := X.F) c).symm
  refine ⟨C.base.lift (u ≫ j) v h,?_⟩
  intro A _ m a b t ht ha hb
  apply C.base.hom_ext
  · rw [Category.assoc,C.base.lift_fst,ha]
    unfold u
    rw [← Spec.map_comp_assoc]
    refine congrArg (fun f => Spec.map f ≫ j) ?_
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change t ((1:X.F) ⊗ₜ[k] x) = a x
    rw [ht,map_one,one_mul]
  · rw [Category.assoc,C.base.lift_snd,hb]
    unfold v
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change t (x ⊗ₜ[k] (1:X.F)) = b x
    rw [ht,map_one,mul_one]

lemma Graph.over_generic (G : Graph C L) (z : G.T) (hz : G.a z = genericPoint G.S.S) :
    let R := G.T.presheaf.stalk z
    let m := G.T.fromSpecStalk z ≫ G.i
    ∃ (a b : X.F →+* R) (t : T →+* R),
      (∀ c x, t (c ⊗ₜ[k] x) = b c * a x) ∧
      m ≫ C.π = Spec.map (CommRingCat.ofHom a) ≫ X.S.fromSpecStalk (genericPoint X.S) ∧
      m ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom b) ∧ ∀ x : L, b x.val = a x.val := by
  let R := G.T.presheaf.stalk z
  let m := G.T.fromSpecStalk z ≫ G.i
  obtain ⟨γ,hγ⟩ := from_generic (G.T.fromSpecStalk z ≫ G.a)
    (by erw [Scheme.Hom.comp_apply,Scheme.fromSpecStalk_closedPoint,hz])
  let a := γ.comp G.e.toRingHom
  letI := stalkScalar C.Y (G.i z)
  let b := (G.i.stalkMap z).hom.comp (algebraMap X.F (C.Y.S.presheaf.stalk (G.i z)))
  have hb : m ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom b) := by
    unfold m
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk,Category.assoc,scalar_map,← Spec.map_comp]
    rfl
  have ha : m ≫ C.π = Spec.map (CommRingCat.ofHom a) ≫ X.S.fromSpecStalk (genericPoint X.S) := by
    unfold m
    rw [Category.assoc,G.comp,← Category.assoc,← hγ,Category.assoc,G.generic,← Spec.map_comp_assoc]
    rfl
  have he : CommRingCat.ofHom L.subtype ≫ CommRingCat.ofHom b =
      CommRingCat.ofHom (algebraMap L G.S.F) ≫ CommRingCat.ofHom γ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,← generic_map G.S,← Category.assoc,hγ,← hb,
      Category.assoc,Category.assoc,Category.assoc,G.pull.w,Category.assoc]
  have h (x : L) : b x.val = a x.val := by
    change b x.val = γ (G.e x.val)
    rw [G.scalar]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x
  obtain ⟨t,ht⟩ := tensor_hom k b a (fun c => h (algebraMap k L c))
  exact ⟨a,b,t,ht,ha,hb,h⟩

variable [IsAlgClosed k] {y : C.Y.S} {τ : X.F →+* C.Y.F} (P : Above C y τ)
local instance : Algebra k (C.Y.S.presheaf.stalk y) := Hasse.scalars C y
local instance : Algebra X.F (C.Y.S.presheaf.stalk y) := stalkScalar C.Y y
local instance : Algebra X.F (C.Y.S.residueField y) := residueScalar C.Y y
local notation "κ" => C.Y.S.residueField y
local notation "β" => algebraMap X.F κ
local notation "m" => Spec.map (C.Y.S.residue y) ≫ C.Y.S.fromSpecStalk y

def parameters : IntermediateField k X.F :=
  letI : Algebra k κ := ((β).comp (algebraMap k X.F)).toAlgebra
  let a : X.F →ₐ[k] κ := { toRingHom := projection P, commutes' := ground P }
  let b : X.F →ₐ[k] κ := { toRingHom := β, commutes' := fun _ => rfl }
  a.fieldEqualizer b

set_option maxHeartbeats 1000000 in
lemma image [CharP X.F p] (hp : p.Prime) (G : Graph C (parameters P))
    (hα : C.Y.S.fromSpecStalk y ≫ C.π = Spec.map (CommRingCat.ofHom P.A.α.toRingHom) ≫
       X.S.fromSpecStalk (genericPoint X.S))
    (hn : Normalized (projection P) (p^e)) (ha : Augments (projection P)) :
    Set.range G.i = closure ({y} : Set C.Y.S) := by
  have hg : m ≫ C.π = Spec.map (CommRingCat.ofHom (projection P)) ≫
      X.S.fromSpecStalk (genericPoint X.S) := by
    rw [Category.assoc,hα,← Spec.map_comp_assoc]
    rfl
  have hb : m ≫ C.Y.toSpec = Spec.map (CommRingCat.ofHom β) := by
    rw [Category.assoc,scalar_map,← Spec.map_comp]
    rfl
  have hy : m (closedPoint κ) = y := by
    erw [Scheme.Hom.comp_apply,Scheme.SpecMap_residue_apply,Scheme.fromSpecStalk_closedPoint]
  have := G.closed
  refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.mpr ?_)
    G.i.isClosedEmbedding.isClosedMap.isClosed_range)
  · obtain ⟨g,hg'⟩ := tensor_map C
    have hs := hg' m (projection P) β (restriction P) (res_pure P) hg hb
    have : Flat G.a := by
      apply MorphismProperty.of_isPullback G.pull.flip
      infer_instance
    rintro _ ⟨w,rfl⟩
    obtain ⟨z,hz,hze⟩ := Flat.generalizingMap G.a (genericPoint_specializes (G.a w))
    refine specializes_iff_mem_closure.mp (Specializes.trans ?_ (hz.map G.i.continuous))
    obtain ⟨a,b,t,ht,h₁,h₂,hl⟩ := G.over_generic z hze
    let R := G.T.presheaf.stalk z
    let u := Spec.map (CommRingCat.ofHom (restriction P)) (closedPoint κ)
    let v := Spec.map (CommRingCat.ofHom t) (closedPoint R)
    have : CharP R p := CharP.of_ringHom_of_ne_zero a p hp.ne_zero
    have huv : u ⤳ v := by
      apply (PrimeSpectrum.le_iff_specializes _ _).mp
      intro x hx
      have h : restriction P x = 0 := by
        by_contra h
        exact notMem_maximalIdeal.mpr (isUnit_iff_ne_zero.mpr h) hx
      have h' := tensor_vanish hp (projection P) hn ha b a
        (fun c hc => hl ⟨c,hc⟩) t ht (restriction P) (res_pure P) x h
      change t x ∈ maximalIdeal R
      exact (inferInstance : (maximalIdeal R).IsPrime).mem_of_pow_mem (p^e)
        (by rw [h']; exact Ideal.zero_mem _)
    have hy' : g u = y := by
      unfold u
      erw [← Scheme.Hom.comp_apply,hs,hy]
    have hz' : g v = G.i z := by
      unfold v
      erw [← Scheme.Hom.comp_apply,hg' _ a b t ht h₁ h₂,Scheme.Hom.comp_apply,
        Scheme.fromSpecStalk_closedPoint]
    simpa only [hy',hz'] using huv.map g.continuous
  · obtain ⟨f,hf⟩ := through C G.S G.π G.e G.T G.a G.i G.generic G.scalar G.pull
      G.comp m (projection P) β hg hb (fun x => x.property)
    exact ⟨f (closedPoint κ),by erw [← Scheme.Hom.comp_apply,hf,hy]⟩

lemma multiplicity [CharP X.F p] (hp : p.Prime) {d : ℕ} (x : Fin d → X.F)
    (hx : BB.PowerCoordinates x (p^e)) (G : Graph C L)
    (hL : ∀ c, projection P c = β c → c ∈ L)
    (hα : C.Y.S.fromSpecStalk y ≫ C.π = Spec.map (CommRingCat.ofHom P.A.α.toRingHom) ≫
       X.S.fromSpecStalk (genericPoint X.S))
    (hn : Normalized (projection P) (p^e)) (ha : Augments (projection P))
    (z : G.T) (hz : G.i z = y) (hi : Set.range G.i = closure ({y} : Set C.Y.S)) :
    Module.length (G.T.presheaf.stalk z) (G.T.presheaf.stalk z) ≤ ((p^e)^d * (p^e)^d : ℕ) := by
  subst y
  have := G.closed
  obtain ⟨α,δ,h,_,h₁,h₂⟩ := maps C G.S G.π G.e G.T G.a G.i z G.generic G.scalar
    G.pull G.comp G.closed hi
  have h' : CommRingCat.ofHom α = CommRingCat.ofHom P.A.α.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono (X.S.fromSpecStalk (genericPoint X.S))).mp
    rw [← h,hα]
  refine tensor_stalk_length hp x hx (projection P) hn ha (restriction P) (res_pure P)
    P.A.α.toRingHom P.A.β.toRingHom P.A.t P.A.pure P.A.frac (zero_iff P)
    (G.i.stalkMap z).hom (G.i.stalkMap_surjective z) ?_
  intro c hc
  have he : α c = P.A.α c := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') c
  change G.i.stalkMap z (P.A.β c) = G.i.stalkMap z (P.A.α c)
  rw [beta,← he,h₁]
  exact h₂ ⟨c,hL c hc⟩

end BCHM.Bounded.Invariant
end

/-! # Effective descent of a component on the plateau -/
@[expose] public noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing Stacks.HProjective Module
universe u
namespace BCHM.Bounded.Invariant
open GraphChange GrowthBound Hasse
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {K : Divisor X}
  {p d r B t f : ℕ} {C : Diagonal K r} {ε : ℝ}
attribute [local instance] Variety.scalars

theorem exponent (hp : p.Prime) (hB : 2*d+1 < B) (f : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ w : ℝ,
      w * (jetSlope d B (2*B))^(d-f) ≤ (2*(B:ℝ))^d + 1 →
      2^f * w ≤ ((p^e:ℕ):ℝ) := by
  let H := ((2*(B:ℝ))^d + 1) / (jetSlope d B (2*B))^(d-f)
  obtain ⟨N,hN⟩ := exists_nat_gt (2^f * H)
  refine ⟨N+1,Nat.succ_pos _,fun w hw => ?_⟩
  have hb : 0 < jetSlope d B (2*B) := by
    have : 0 < B := by omega
    unfold jetSlope
    rw [Nat.cast_mul,Nat.cast_ofNat,two_mul,add_sub_cancel_left]
    positivity
  have hw' : w ≤ H := (le_div_iff₀ (by positivity)).mpr hw
  have h : N ≤ p^(N+1) := (Nat.le_succ _).trans ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left hp.two_le _))
  exact (mul_le_mul_of_nonneg_left hw' (by positivity)).trans (hN.le.trans (Nat.cast_le.mpr h))

theorem order_of_slope (hb : (B:ℝ) < jetSlope d B t)
    {y : C.Y.S} {m : ℕ} {s : C.Y.F}
    (h : Vanishes C.L m s y (⌊(m:ℝ)*jetSlope d B t⌋₊+1)) : Vanishes C.L m s y (m*B) := by
  obtain ⟨u,hu,z,hz,he⟩ := h
  refine ⟨u,hu,z,Ideal.pow_le_pow_right (Nat.le_succ_of_le ?_) hz,he⟩
  exact Nat.le_floor (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hb.le (by positivity))

def bound (p d e : ℕ) := (p^e)^d * (p^e)^d * p^e

set_option maxHeartbeats 1600000 in
theorem descent [CharP k p] (hp : p.Prime) (hd : 0 < d)
    (h : Fano K d ε) (hr : FirstDegree K r) (y : C.Y.S)
    (hy : maximalThrough (stableBase C.L C.x B) C.x y f)
    (hy' : maximalThrough (stableBase C.L C.x t) C.x y f)
    (ho : ∀ m : ℕ, 0 < m → Cartier (m • C.L) →
      ∀ s ∈ jets C.L C.x t m, s ≠ 0 → Vanishes C.L m s y (m*B))
    {e : ℕ} (he : 0 < e) {w : ℝ} (hw : DegreeAt C.L y f w)
    (hD : 2^f * w ≤ ((p^e:ℕ):ℝ)) :
    ∃ (L : IntermediateField k X.F) (S : Variety L) (π : S.S ⟶ X.S)
      (e' : X.F ≃+* S.F) (T : Scheme.{u}) (a : T ⟶ S.S) (i : T ⟶ C.Y.S)
      (z : T) (n : ℕ) (v : ℝ),
      (L.FG ∧ ∀ z, IsAlgebraic L z → z ∈ L) ∧
      topologicalKrullDim S.S = f ∧ IsHProjective S.toSpec ∧
      π ≫ X.toSpec = S.toSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) ∧
      S.S.fromSpecStalk (genericPoint S.S) ≫ π =
        Spec.map (CommRingCat.ofHom e'.toRingHom) ≫ X.S.fromSpecStalk (genericPoint X.S) ∧
      (∀ x : L, e' x.val = algebraMap L S.F x) ∧
      IsPullback a (i ≫ C.Y.toSpec) S.toSpec (Spec.map (CommRingCat.ofHom L.subtype)) ∧
      i ≫ C.π = a ≫ π ∧ IsClosedImmersion i ∧
      Set.range i = closure ({y} : Set C.Y.S) ∧ i z = y ∧
      Module.length (T.presheaf.stalk z) (T.presheaf.stalk z) = n ∧
      n ≤ bound p d e ∧ DegreeAt C.L y f v ∧ (n : ℝ)*v ≤ bound p d e := by
  have hd' := h.2.2.1
  have hx := Moving.generic_x C
  have hgen : C.π y = genericPoint X.S :=
    ((specializes_iff_mem_closure.mpr hy.1.1).map C.π.continuous |>.antisymm
      (by rw [hx]; exact genericPoint_specializes _)).eq.trans hx
  letI := Hasse.scalars C C.x
  letI := Hasse.scalars C y
  letI := residueScalar C.Y y
  have : CharP X.F p := charP_of_injective_algebraMap (algebraMap k X.F).injective _
  obtain ⟨A,hα,hβ⟩ := ambientAt C y hgen
  let τ := (algebraMap (C.Y.S.presheaf.stalk y) C.Y.S.functionField).comp A.α.toRingHom
  let P : Above C y τ := ⟨A,fun _ => rfl,hβ,hgen⟩
  have hτ : MapsField C τ := fields C y A.α.toRingHom hα
  obtain ⟨Q⟩ := above C C.x hx hτ
  obtain ⟨_,a,_,_,_,ha,ha',_⟩ := system h.2.2.2.1 hd' hd hr
  have hA := Moving.diagonal_ample C hr.1.1 h.2.1 h.2.2.2.2.2.1
  obtain ⟨v,hi,hfin,hbound⟩ := projected_rank P hτ hr ha ha' hy.2.1 h.2.1 hA hw hD
  let E := C.Y.S.residueField y
  let Ω := AlgebraicClosure E
  let jΩ := algebraMap E Ω
  letI : Algebra X.F Ω := (jΩ.comp (projection P)).toAlgebra
  obtain ⟨hc,ha⟩ := component_composes P hp hd' Q hτ hy.1 hy'.1 ho jΩ (fun _ => rfl)
  have hn : Normalized (projection P) (p^e) := normalized hp (projection P) jΩ
    (fun _ => rfl) hc (nilpotent_of_projection hi hbound)
  have : Algebra.EssFiniteType k X.F :=
    IntermediateField.fg_top_iff.mp (finiteRationalGenerators X)
  have hL := parameter_closed (parameters P) (projection P) (fun _ => Iff.rfl) ha
  obtain ⟨G⟩ := graph C (parameters P) h.2.1
  have him := image P hp G hα hn ha
  obtain ⟨z,hz⟩ := (show y ∈ Set.range G.i by rw [him]; exact subset_closure rfl)
  have := X.locallyFiniteType
  obtain ⟨x,_,hreg,hclosed⟩ := Operator.closed_regular (X := X) (genericPoint X.S)
    (inferInstanceAs (IsRegularLocalRing X.F))
  obtain ⟨t,ht⟩ := BB.coordinatesAtClosed hp hd' x hreg hclosed e he
  have hlen := multiplicity P hp _ (BB.genericCoordinates (X := X) (pow_pos hp.pos e) ht)
    G (fun _ h => h) hα hn ha z hz him
  let N := (p^e)^d * (p^e)^d
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp
    (lt_top_iff_ne_top.mp (hlen.trans_lt (WithTop.coe_lt_top N)))
  have hn' : n ≤ N := by rw [← hn] at hlen; exact_mod_cast hlen
  refine ⟨parameters P,G.S,G.π,G.e,G.T,G.a,G.i,z,n,w,⟨parameter_fg _,hL⟩,(G.dimension him).trans hy.2.1,
    G.projective,G.overK,G.generic,G.scalar,G.pull,G.comp,G.closed,him,hz,hn.symm,
    hn'.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos e)),hw,?_⟩
  have hw' : w ≤ ((p^e:ℕ):ℝ) := by
    by_cases h : w ≤ 0
    · exact h.trans (Nat.cast_nonneg _)
    exact le_trans (le_mul_of_one_le_left (le_of_not_ge h) (one_le_pow₀ (by norm_num))) hD
  change _ ≤ ((N*p^e:ℕ):ℝ)
  rw [Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr hn') hw' (by
    obtain ⟨m,_,hm,_,_,h⟩ := hw
    exact nonneg_of_mul_nonneg_right (Loss.growth_nonneg h) (by positivity))
    (by positivity)

end BCHM.Bounded.Invariant
end
