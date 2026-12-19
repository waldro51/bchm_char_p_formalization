module

public import BCHM.Session3.GMainCartier
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # Transport of the top Frobenius coefficient

One calculation with two bases treats both separable extensions and
adjoining a single p-th root. The permutation is the identity for the
former and interchanges two exponents for the latter. -/
@[expose] public noncomputable section
open scoped Classical
open KaehlerDifferential
universe u
namespace BCHM.Graphs.Canonical
open Comparison.Frobenius
variable {k F E : Type u} [Field k] [Field F] [Field E] {p n : ℕ}

section Coordinates
variable [Algebra k F] [PerfectField k] [CharP k p] [CharP F p] [Fact p.Prime]

/-- Bijectivity of the expansion in p-powers gives a p-basis. -/
lemma basis_of_coordinates (k : Type u) [Field k] [PerfectField k] [Algebra k F]
    [CharP k p] {x : Fin n → F} (h : Function.Bijective (BCHM.Comparison.Frobenius.evaluate x p)) :
    PBasis k x p := by
  let L := compositumFrobenius k F p
  let e := boundedExpEquivPi (I := Fin n) p
  let m (i : Fin n → Fin p) := ∏ r, x r ^ (i r).val
  have hm (a : BoundedExp (Fin n) p) : monomialFamily x p a = m (e a) := by
    rw [monomialFamily_apply,monomialPow,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  constructor
  · have hli : LinearIndependent L m := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      have hl (i : Fin n → Fin p) : ∃ z : F, z^p = (c i).val := by
        have hi : (c i).val ∈ compositumFrobenius k F p := (c i).property
        rw [compositumFrobenius_eq_fieldRange_frobenius k F p] at hi
        exact RingHom.mem_fieldRange.mp hi
      choose b hb using hl
      have he : BCHM.Comparison.Frobenius.evaluate x p b = BCHM.Comparison.Frobenius.evaluate x p 0 := by
        have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
        simp only [BCHM.Comparison.Frobenius.evaluate,Pi.zero_apply,zero_pow hp,zero_mul,Finset.sum_const_zero,hb]
        exact hc
      intro i
      apply Subtype.ext
      rw [← hb,h.1 he,Pi.zero_apply,zero_pow (Fact.out : p.Prime).ne_zero]
      rfl
    unfold PIndependent
    rw [show monomialFamily x p = m ∘ e from funext hm]
    exact hli.comp _ e.injective
  · intro t _
    obtain ⟨c,rfl⟩ := h.2 t
    apply Submodule.sum_mem
    intro i _
    have hm' : m i ∈ Submodule.span L (Set.range (monomialFamily x p)) :=
      Submodule.subset_span ⟨e.symm i,by rw [hm,e.apply_symm_apply]⟩
    let a : L := ⟨(c i)^p,Subfield.subset_closure (.inr ⟨c i,rfl⟩)⟩
    exact Submodule.smul_mem _ a hm'

end Coordinates

section Switch
variable [Algebra F E] [CharP E p] [Fact p.Prime]
  {ι : Type*} [Fintype ι] {x : Fin n → F} {y : Fin n → E}

lemma switch_sum (b b' : Module.Basis ι F E)
    (π : (ι × (Fin n → Fin p)) ≃ (ι × (Fin n → Fin p)))
    (h : ∀ a (i : Fin n → Fin p), b a ^ p * (∏ r, y r ^ (i r).val) =
      b' (π (a,i)).1 * algebraMap F E (∏ r, x r ^ ((π (a,i)).2 r).val))
    (c : (Fin n → Fin p) → E) :
    BCHM.Comparison.Frobenius.evaluate y p c = b'.equivFun.symm (fun a =>
      BCHM.Comparison.Frobenius.evaluate x p (fun i => b.equivFun (c (π.symm (a,i)).2) (π.symm (a,i)).1)) := by
  let d (a : ι) (i : Fin n → Fin p) := b.equivFun (c i) a
  have hsum (i : Fin n → Fin p) : c i = ∑ a, algebraMap F E (d a i) * b a := by
    simpa only [Module.Basis.equivFun_symm_apply,Algebra.smul_def] using
      (b.equivFun.symm_apply_apply (c i)).symm
  let f (t : ι × (Fin n → Fin p)) :=
    algebraMap F E (d t.1 t.2) ^ p * (b t.1 ^ p * ∏ r, y r ^ (t.2 r).val)
  let g (t : ι × (Fin n → Fin p)) :=
    algebraMap F E (d (π.symm t).1 (π.symm t).2 ^ p * ∏ r, x r ^ (t.2 r).val) * b' t.1
  have he (t : ι × (Fin n → Fin p)) : f t = g (π t) := by
    rcases t with ⟨a,i⟩
    simp only [f,g,π.symm_apply_apply,h,map_mul,map_pow]
    ring
  calc
    _ = ∑ t, f t := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsum i,sum_pow_char,Finset.sum_mul]
      simp only [f,mul_pow,mul_assoc]
    _ = ∑ t, g t := Fintype.sum_equiv π f g he
    _ = _ := by
      rw [Fintype.sum_prod_type,Module.Basis.equivFun_symm_apply]
      simp only [Algebra.smul_def,BCHM.Comparison.Frobenius.evaluate,map_sum,Finset.sum_mul,g,d]

lemma switch_coordinates (b b' : Module.Basis ι F E)
    (π : (ι × (Fin n → Fin p)) ≃ (ι × (Fin n → Fin p)))
    (h : ∀ a (i : Fin n → Fin p), b a ^ p * (∏ r, y r ^ (i r).val) =
      b' (π (a,i)).1 * algebraMap F E (∏ r, x r ^ ((π (a,i)).2 r).val))
    (hx : Function.Bijective (BCHM.Comparison.Frobenius.evaluate x p)) :
    Function.Bijective (BCHM.Comparison.Frobenius.evaluate y p) := by
  let e := Equiv.ofBijective _ hx
  constructor
  · intro c d he
    rw [switch_sum b b' π h,switch_sum b b' π h d] at he
    have he' := b'.equivFun.symm.injective he
    funext i
    apply b.equivFun.injective
    funext a
    have hf := congrFun (hx.1 (congrFun he' (π (a,i)).1)) (π (a,i)).2
    simpa only [Prod.mk.eta,π.symm_apply_apply] using hf
  · intro z
    let d := fun a => e.symm (b'.equivFun z a)
    let c := fun i => b.equivFun.symm (fun a => d (π (a,i)).1 (π (a,i)).2)
    refine ⟨c,?_⟩
    rw [switch_sum b b' π h]
    apply b'.equivFun.injective
    funext a
    simp only [c,LinearEquiv.apply_symm_apply,Prod.mk.eta,π.apply_symm_apply]
    exact e.apply_symm_apply _

end Switch

section Adapt
variable [Algebra k F] [PerfectField k] [CharP k p] [CharP F p] [Fact p.Prime]

lemma adapted_basis {x : Fin n → F} (hx : PBasis k x p) (a : F)
    (ha : ∀ t : F, t^p ≠ a) :
    ∃ (u : Fin n → F) (r : Fin n), PBasis k u p ∧ u r = a := by
  let L := compositumFrobenius k F p
  have hn : a ∉ L := by
    unfold L
    rw [compositumFrobenius_eq_fieldRange_frobenius k F p]
    intro hm
    obtain ⟨t,ht⟩ := RingHom.mem_fieldRange.mp hm
    exact ha t ht
  have hp : a^p ∈ L := Subfield.subset_closure (.inr ⟨a,rfl⟩)
  let v := fun _ : Unit => a
  have hi : PIndependent k v p := by
    let f : BoundedExp Unit p → Fin p := fun b => boundedExpEquivPi p b ()
    have hf : Function.Injective f := by
      intro b c h
      apply (boundedExpEquivPi p).injective
      funext t
      cases t
      exact h
    have he : monomialFamily v p = (fun i : Fin p => a ^ i.val) ∘ f := by
      funext i
      simp only [monomialFamily_apply,monomialPow,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fintype.prod_unique]
      rfl
    rw [PIndependent,he]
    exact (linearIndependent_pow_of_pow_mem_of_notMem p L hp hn).comp f hf
  obtain ⟨S,hm,hb⟩ := exists_pBasis_extending (k := k) v p hi
  have hS : a ∈ S := hm ⟨(),rfl⟩
  obtain ⟨h₁,h₂⟩ := (pBasis_iff_basis_differentials x p).mp hx
  obtain ⟨h₃,h₄⟩ := (pBasis_iff_basis_differentials (Subtype.val : S → F) p).mp hb
  let b := Module.Basis.mk h₁ h₂
  let c := Module.Basis.mk h₃ h₄
  have : Module.Finite F Ω[F⁄k] := Module.Finite.of_basis b
  have : Fintype S := FiniteDimensional.fintypeBasisIndex c
  let e : Fin n ≃ S := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis b).symm.trans (Module.finrank_eq_card_basis c))
  refine ⟨Subtype.val ∘ e,e.symm ⟨a,hS⟩,?_,by simp⟩
  apply (pBasis_iff_basis_differentials _ p).mpr
  refine ⟨h₃.comp e e.injective,?_⟩
  have he : Set.range (fun i => D k F ((Subtype.val ∘ e) i)) =
      Set.range (fun i : S => D k F i.val) := by
    exact e.surjective.range_comp (fun i : S => D k F i.val)
  rwa [he]

end Adapt

/-- A surjective field-linear map intertwining two additive operators. -/
def PairMap [Algebra F E] (A : F →+ F) (B : E →+ E) : Prop :=
  ∃ ψ : E →ₗ[F] F, Function.Surjective ψ ∧ ∀ z, ψ (B z) = A (ψ z)

lemma PairMap.trans {L : Type u} [Field L] [Algebra F L] [Algebra L E] [Algebra F E]
    [IsScalarTower F L E] {A : F →+ F} {B : L →+ L} {C : E →+ E}
    (h : PairMap A B) (h' : PairMap B C) : PairMap A C := by
  obtain ⟨φ,hφ,hφ'⟩ := h
  obtain ⟨ψ,hψ,hψ'⟩ := h'
  refine ⟨φ.comp (ψ.restrictScalars F),hφ.comp hψ,fun z => ?_⟩
  change φ (ψ (C z)) = A (φ (ψ z))
  rw [hψ',hφ']

lemma PairMap.scalar {A B : F →+ F} (h : ∃ t : F, t ≠ 0 ∧ ∀ z, t * B z = A (t * z)) :
    PairMap A B := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨LinearMap.mul F F t,fun z => ⟨t⁻¹ * z,?_⟩,he⟩
  exact mul_inv_cancel_left₀ ht z

section Separable
variable [Algebra k F] [Algebra k E] [Algebra F E] [PerfectField k]
  [CharP k p] [CharP F p] [CharP E p] [Fact p.Prime]
  [Module.Finite F E] [Algebra.IsSeparable F E]

private lemma trace_pow (p : ℕ) [CharP F p] [Fact p.Prime] (z : E) :
    Algebra.trace F E (z^p) = (Algebra.trace F E z)^p := by
  apply (algebraMap F (AlgebraicClosure F)).injective
  rw [map_pow (algebraMap F (AlgebraicClosure F)),trace_eq_sum_embeddings,
    trace_eq_sum_embeddings,sum_pow_char]
  exact Finset.sum_congr rfl fun σ _ => map_pow σ z p

lemma separable_extension {x : Fin n → F} (hx : PBasis k x p) (j : Fin p)
    (A : F →+ F) (ha : ∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j)) :
    ∃ (y : Fin n → E) (_ : PBasis k y p) (B : E →+ E),
      (∀ c, B (BCHM.Comparison.Frobenius.evaluate y p c) = c (fun _ => j)) ∧ PairMap A B := by
  let y := algebraMap F E ∘ x
  have hspan := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1
    (Module.finBasis F E).span_eq
  have hli := (Module.finBasis F E).linearIndependent.map_pow_expChar_pow_of_isSeparable p 1
  simp only [pow_one] at hspan hli
  let b := Module.finBasis F E
  let b' := Module.Basis.mk hli hspan.ge
  have hy : PBasis k y p := by
    apply basis_of_coordinates
    refine switch_coordinates b b' (Equiv.refl _) ?_ (coordinatesOfBasis x hx)
    intro a i
    simp only [b',Module.Basis.mk_apply,Equiv.refl_apply,map_prod,map_pow,y,Function.comp_apply]
    rfl
  obtain ⟨B,hb,_⟩ := operator hy j
  refine ⟨y,hy,B,hb,Algebra.trace F E,Algebra.trace_surjective F E,fun z => ?_⟩
  obtain ⟨c,rfl⟩ := (show Function.Bijective (BCHM.Comparison.Frobenius.evaluate y p) from coordinatesOfBasis y hy).2 z
  have he : Algebra.trace F E (BCHM.Comparison.Frobenius.evaluate y p c) =
      BCHM.Comparison.Frobenius.evaluate x p (fun i => Algebra.trace F E (c i)) := by
    rw [BCHM.Comparison.Frobenius.evaluate,map_sum,BCHM.Comparison.Frobenius.evaluate]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (∏ r, y r ^ (i r).val) = algebraMap F E (∏ r, x r ^ (i r).val) := by
      simp [y]
    rw [hi,mul_comm,← Algebra.smul_def,map_smul,Algebra.smul_def,trace_pow,mul_comm]
    simp
  rw [he,hb,ha]

end Separable

section Root
variable [Algebra k F] [Algebra k E] [Algebra F E] [PerfectField k]
  [CharP k p] [CharP F p] [CharP E p] [Fact p.Prime]

private def exchange (r : Fin n) (p : ℕ) :
    (Fin p × (Fin n → Fin p)) ≃ (Fin p × (Fin n → Fin p)) where
  toFun t := (t.2 r,Function.update t.2 r t.1)
  invFun t := (t.2 r,Function.update t.2 r t.1)
  left_inv := by rintro ⟨a,i⟩;simp
  right_inv := by rintro ⟨a,i⟩;simp

lemma root_extension {x : Fin n → F} (hx : PBasis k x p) (j : Fin p)
    (A : F →+ F) (ha : ∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j))
    (r : Fin n) (z : E) (hz : z^p = algebraMap F E (x r))
    (b : Module.Basis (Fin p) F E) (hb : ∀ i, b i = z ^ i.val) :
    ∃ (y : Fin n → E) (_ : PBasis k y p) (B : E →+ E),
      (∀ c, B (BCHM.Comparison.Frobenius.evaluate y p c) = c (fun _ => j)) ∧ PairMap A B := by
  let y := Function.update (algebraMap F E ∘ x) r z
  let π := exchange r p
  have he (a : Fin p) (i : Fin n → Fin p) :
      b a ^ p * (∏ t, y t ^ (i t).val) =
      b (π (a,i)).1 * algebraMap F E (∏ t, x t ^ ((π (a,i)).2 t).val) := by
    have hprod :
        (∏ t ∈ Finset.univ.erase r, y t ^ (i t).val) =
        ∏ t ∈ Finset.univ.erase r, algebraMap F E (x t ^ ((π (a,i)).2 t).val) := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have ht' := (Finset.mem_erase.mp ht).1
      simp [π,exchange,y,ht']
    rw [hb,hb,← pow_mul,mul_comm a.val,pow_mul,hz,map_prod,
      ← Finset.mul_prod_erase _ (fun t => y t ^ (i t).val) (Finset.mem_univ r),
      ← Finset.mul_prod_erase _ (fun t => algebraMap F E (x t ^ ((π (a,i)).2 t).val))
        (Finset.mem_univ r),← hprod]
    simp only [π,exchange,Equiv.coe_fn_mk,y,Function.update_self,map_pow]
    ring
  have hy := basis_of_coordinates k (switch_coordinates b b π he (coordinatesOfBasis x hx))
  obtain ⟨B,hB,_⟩ := operator hy j
  let ψ := (LinearMap.proj j).comp b.equivFun.toLinearMap
  refine ⟨y,hy,B,hB,ψ,fun t => ⟨b.equivFun.symm (fun _ => t),?_⟩,fun t => ?_⟩
  · change b.equivFun (b.equivFun.symm _) j = t
    rw [LinearEquiv.apply_symm_apply]
  obtain ⟨c,rfl⟩ := (show Function.Bijective (BCHM.Comparison.Frobenius.evaluate y p) from coordinatesOfBasis y hy).2 t
  change b.equivFun (B _) j = A (b.equivFun _ j)
  rw [hB,switch_sum b b π he,LinearEquiv.apply_symm_apply,ha]
  simp [π,exchange]

private lemma one_root (p : ℕ) [CharP F p] [CharP E p] [Fact p.Prime]
    [IsPurelyInseparable F E] (hs : ¬ Algebra.IsSeparable F E) :
    ∃ (z : E) (a : F), z ^ p = algebraMap F E a ∧ ∀ t : F, t ^ p ≠ a := by
  obtain ⟨x,hx⟩ : ∃ x : E, x ∉ (algebraMap F E).range := by
    by_contra! h
    apply hs
    refine ⟨fun x => ?_⟩
    obtain ⟨a,rfl⟩ := h x
    exact isSeparable_algebraMap a
  obtain ⟨m,hm⟩ := IsPurelyInseparable.pow_mem F p x
  induction m with
  | zero => exact (hx (by simpa using hm)).elim
  | succ m ih =>
    by_cases h : x ^ p ^ m ∈ (algebraMap F E).range
    · exact ih h
    rw [pow_succ,pow_mul] at hm
    obtain ⟨a,ha⟩ := hm
    refine ⟨_,a,ha.symm,fun t ht => h ⟨t,?_⟩⟩
    apply frobenius_inj E p
    change (algebraMap F E t)^p = _
    rwa [← map_pow,ht]

open IntermediateField Polynomial in
omit [CharP F p] [CharP E p] in
private lemma power_basis [Module.Finite F E] (z : E) (a : F)
    (hz : z ^ p = algebraMap F E a) (ha : ∀ t : F, t ^ p ≠ a) :
    Module.finrank F F⟮z⟯ = p ∧
      ∃ b : Module.Basis (Fin p) F F⟮z⟯, ∀ i, b i = (AdjoinSimple.gen F z) ^ i.val := by
  have hirr : Irreducible ((X : F[X]) ^ p - C a) :=
    irreducible_X_pow_sub_C_of_prime (Fact.out : p.Prime) ha
  have hmonic := monic_X_pow_sub_C a (Fact.out : p.Prime).ne_zero
  have he : aeval z ((X : F[X]) ^ p - C a) = 0 := by simp [hz]
  have hd : (minpoly F z).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic hirr he hmonic,natDegree_X_pow_sub_C]
  let pb := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite F z)
  have hdim : pb.dim = p := hd
  refine ⟨(IntermediateField.adjoin.finrank (IsIntegral.of_finite F z)).trans hd,
    pb.basis.reindex (finCongr hdim),fun i => ?_⟩
  rw [Module.Basis.reindex_apply,pb.basis_eq_pow]
  rfl

end Root

section Tower

open IntermediateField
variable [Algebra k E] [PerfectField k] [CharP k p] [CharP E p] [Fact p.Prime]

private lemma pure_pairing {y : Fin n → E} (hy : PBasis k y p) (j : Fin p)
    (B : E →+ E) (hb : ∀ c, B (BCHM.Comparison.Frobenius.evaluate y p c) = c (fun _ => j))
    (hj : j.val + 1 = p) (m : ℕ) :
    ∀ {F : Type u} [Field F] [Algebra k F] [CharP F p] [Algebra F E]
      [Module.Finite F E] [IsPurelyInseparable F E],
      Module.finrank F E ≤ m → ∀ {x : Fin n → F}, PBasis k x p →
      ∀ A : F →+ F, (∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j)) → PairMap A B := by
  induction m with
  | zero =>
    intro F _ _ _ _ _ _ hd
    exact ((Module.finrank_pos (R := F) (M := E)).not_ge hd).elim
  | succ m ih =>
    intro F _ _ _ _ _ _ hd x hx A ha
    by_cases hs : Algebra.IsSeparable F E
    · obtain ⟨u,hu,C,hc,hAC⟩ := separable_extension (E := E) hx j A ha
      exact hAC.trans (PairMap.scalar (change_pairing hu hy j hj C B hc hb))
    obtain ⟨z,a,hz,hpow⟩ := one_root p hs
    obtain ⟨u,r,hu,hur⟩ := adapted_basis hx a hpow
    obtain ⟨A',ha',_⟩ := operator hu j
    obtain ⟨hr,b,hb'⟩ := power_basis z a hz hpow
    let L := F⟮z⟯
    let : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
    have he : (AdjoinSimple.gen F z)^p = algebraMap F L (u r) := by
      apply Subtype.ext
      rw [hur]
      exact hz
    obtain ⟨v,hv,C,hc,hAC⟩ := root_extension hu j A' ha' r (AdjoinSimple.gen F z) he b hb'
    have hlt : Module.finrank L E ≤ m := by
      have ht := Module.finrank_mul_finrank F L E
      have hpos := Module.finrank_pos (R := L) (M := E)
      have hp : 1 < Module.finrank F L := hr.symm ▸ (Fact.out : p.Prime).one_lt
      exact Nat.le_of_lt_succ ((lt_of_lt_of_eq
        (lt_mul_of_one_lt_left hpos hp) ht).trans_le hd)
    exact ((PairMap.scalar (change_pairing hx hu j hj A A' ha ha')).trans hAC).trans (ih hlt hv C hc)

/-- There is a nonzero linear functional intertwining the two top
Frobenius coefficient maps, including in the inseparable case. -/
theorem finite_pairing [Algebra k F] [Algebra F E] [IsScalarTower k F E]
    [Module.Finite F E] [CharP F p] {x : Fin n → F} {y : Fin n → E}
    (hx : PBasis k x p) (hy : PBasis k y p) (j : Fin p) (hj : j.val + 1 = p)
    (A : F →+ F) (B : E →+ E)
    (ha : ∀ c, A (BCHM.Comparison.Frobenius.evaluate x p c) = c (fun _ => j))
    (hb : ∀ c, B (BCHM.Comparison.Frobenius.evaluate y p c) = c (fun _ => j)) :
    ∃ ψ : E →ₗ[F] F, ψ ≠ 0 ∧ ∀ z, ψ (B z) = A (ψ z) := by
  let L := separableClosure F E
  let : Algebra k L := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  obtain ⟨u,hu,C,hc,hAC⟩ := separable_extension (E := L) hx j A ha
  have hCB := pure_pairing hy j B hb hj (Module.finrank L E) le_rfl hu C hc
  obtain ⟨ψ,hψ,he⟩ := hAC.trans hCB
  refine ⟨ψ,fun h => ?_,he⟩
  obtain ⟨z,hz⟩ := hψ 1
  simp [h] at hz

end Tower
end BCHM.Graphs.Canonical
end
