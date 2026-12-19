module

public import BCHM.Session1.BBSections
public import BCHM.Session1.BBValuation
public import BCHM.Session1.ChartClearing
public import BCHM.Session1.Restriction
public import BCHM.Session2.FoundationsAmbient
public import BCHM.Session2.FoundationsAtlas
public import BCHM.Session2.FoundationsFormula
public import BCHM.Session2.FoundationsProjection
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

universe u

/-!
# Čech cocycles with indeterminate coefficients

A cochain with polynomial coefficients is a finite family of cochains over
the ground field. We use this observation to descend the nonvanishing of an
explicit class without any hypothesis on the cardinality of the field.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open scoped Classical

namespace BCHM.Foundations.Projection
variable {k : Type u} [Field k] {X : Variety k} {ξ : Type} {U : X.S.Opens}
  {D E : Divisor X} {n r : ℕ}
attribute [local instance] Variety.scalars

def values (hx : IsNormal X.S) (D : Divisor X) (U : X.S.Opens) :
    AddSubgroup X.F where
  carrier := {x | IsSection D U 1 x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx' hy
    rcases isEmpty_or_nonempty U with h|h
    · exact Or.inr fun P hp => (h.false ⟨P.val,hp⟩).elim
    have h₁ : (fun _ => x) ∈ Rational.space hx D U := fun _ => hx'
    have h₂ : (fun _ => y) ∈ Rational.space hx D U := fun _ => hy
    exact (Rational.space hx D U).add_mem h₁ h₂ ⟨h⟩
  neg_mem' := by
    intro x hx'
    rcases isEmpty_or_nonempty U with h|h
    · exact Or.inr fun P hp => (h.false ⟨P.val,hp⟩).elim
    have h₁ : (fun _ => x) ∈ Rational.space hx D U := fun _ => hx'
    exact (Rational.space hx D U).neg_mem h₁ ⟨h⟩

def Good (D : Divisor X) (U : X.S.Opens) (f : MvPolynomial ξ X.F) : Prop :=
  ∀ m, IsSection D U 1 (f.coeff m)

theorem Good.restrict {V : X.S.Opens} {f : MvPolynomial ξ X.F}
    (h : Good D U f) (hv : V ≤ U) : Good D V f := by
  intro m
  rcases h m with h|h
  · exact Or.inl h
  exact Or.inr fun P hp => h P (hv hp)

theorem Good.mul (hx : IsNormal X.S) {f g : MvPolynomial ξ X.F}
    (a : Good D U f) (b : Good E U g) : Good (D+E) U (f*g) := by
  intro m
  rw [coeff_mul]
  exact (values hx (D+E) U).sum_mem fun x _ => Rational.section_mul D E (a x.1) (b x.2)

theorem Good.prod (hx : IsNormal X.S) {ι : Type*} (f : ι → MvPolynomial ξ X.F)
    (h : ∀ i, Good D U (f i)) (s : Finset ι) : Good (s.card • D) U (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,zero_smul,Finset.prod_empty]
    intro m
    rw [coeff_one]
    split
    · exact Or.inr fun P _ => by simp [ord]
    exact Or.inl rfl
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,add_smul,one_smul,add_comm,Finset.prod_insert hi]
    exact Good.mul hx (h i) ih

theorem Good.det (hx : IsNormal X.S)
    (f : Matrix (Fin n) (Fin n) (MvPolynomial ξ X.F))
    (h : ∀ i j, Good D U (f i j)) : Good (n • D) U f.det := by
  intro m
  rw [Matrix.det_apply,coeff_sum]
  refine (values hx (n • D) U).sum_mem fun σ _ => ?_
  rw [Units.smul_def,AddMonoidAlgebra.coeff_smul_apply]
  apply AddSubgroup.zsmul_mem
  have hh := Good.prod hx _ (fun i => h (σ i) i) Finset.univ m
  simpa only [Finset.card_univ,Fintype.card_fin] using! hh

theorem fill (hx : IsNormal X.S) (V : Rational.Atlas X r) (D : Divisor X)
    (hp : Stacks.HProjective.IsHProjective X.toSpec) (hc : Cartier D)
    (hv : Rational.dimension hx D (n+1) = 0)
    (f : (Fin (n+2) → Fin r) → MvPolynomial ξ X.F)
    (hf : ∀ i, Good D (⨅ j, V.U (i j)) (f i))
    (hz : ∀ i : Fin (n+3) → Fin r,
      ∑ j : Fin (n+3), (-1 : MvPolynomial ξ X.F)^j.val * f (i ∘ j.succAbove) = 0) :
    ∃ b : (Fin (n+1) → Fin r) → MvPolynomial ξ X.F,
      (∀ i, Good D (⨅ j, V.U (i j)) (b i)) ∧
      ∀ i, f i = ∑ j : Fin (n+2), (-1 : MvPolynomial ξ X.F)^j.val * b (i ∘ j.succAbove) := by
  have lift (d : ξ →₀ ℕ) :
      ∃ b : (Fin (n+1) → Fin r) → X.F, (∀ i, IsSection D (⨅ j, V.U (i j)) 1 (b i)) ∧
        ∀ i, (f i).coeff d = ∑ j : Fin (n+2), (-1 : X.F)^j.val * b (i ∘ j.succAbove) := by
    have hh := Rational.finite hx D V hp hc n
    dsimp only at hh
    rw [hv] at hh
    obtain ⟨w,_,hs,_⟩ := hh
    obtain ⟨c,he⟩ := hs (fun i => (f i).coeff d) ⟨fun i => hf i d, funext fun i => by
      have h := congrArg (fun p : MvPolynomial ξ X.F => p.coeff d) (hz i)
      simpa only [coeff_sum,show (-1 : MvPolynomial ξ X.F) = C (-1) by simp,← map_pow,
        coeff_C_mul,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Pi.zero_apply] using h⟩
    rw [show (∑ i : Fin 0, c i • w i) = 0 from Finset.sum_of_isEmpty _,sub_zero] at he
    obtain ⟨b,hb,he⟩ := he
    exact ⟨b,hb,fun i => (congrFun he i).symm⟩
  choose b hb he using lift
  let s := Finset.univ.biUnion fun i => (f i).support
  let B (i : Fin (n+1) → Fin r) := ∑ d ∈ s, monomial d (b d i)
  have hB (i d) : (B i).coeff d = if d ∈ s then b d i else 0 := by
    simp [B,coeff_monomial]
  refine ⟨B,fun i d => ?_,fun i => ?_⟩
  · rw [hB]
    split
    · exact hb _ _
    exact Or.inl rfl
  ext d
  simp only [coeff_sum,show (-1 : MvPolynomial ξ X.F) = C (-1) by simp,← map_pow,
    coeff_C_mul,hB]
  by_cases hd : d ∈ s
  · simp [hd,he]
  have h : d ∉ (f i).support := fun h' => hd (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h'⟩)
  simp [hd,notMem_support_iff.mp h]

private theorem coeff_regular (hx : IsNormal X.S) (V : Rational.Atlas X r)
    {M : Divisor X} {a : Fin r → X.F} (h : ∀ i, BB.Chart M (a i) (V.U i))
    (j : Fin r) (f : coefficients k a j) :
    IsSection (0 : Divisor X) (V.U j) 1 f.val := by
  have hf := f.property
  change f.val ∈ Algebra.adjoin k (Set.range fun l => a l / a j) at hf
  generalize f.val = t at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem x hx' =>
    obtain ⟨l,rfl⟩ := hx'
    refine Or.inr (fun P hp => ?_)
    obtain ⟨_,_,hy,he⟩ := ((h j).2.2.2 P.val).mp hp
    simpa using BB.ratioOrder (h j).1 (h l).1 (h l).2.1 P (he _ hy)
  | algebraMap c =>
    have h1 : (1:X.F) ∈ BB.sectionSpace hx 0 := Or.inr fun P _ => by simp [ord]
    have hh := (BB.sectionSpace hx 0).smul_mem c h1
    rw [Algebra.smul_def,mul_one] at hh
    rcases (show IsSection 0 ⊤ 1 (algebraMap k X.F c) from hh) with h'|h'
    · exact Or.inl h'
    exact Or.inr fun P _ => h' P trivial
  | add x y _ _ hx' hy =>
    exact (values hx 0 (V.U j)).add_mem hx' hy
  | mul x y _ _ hx' hy =>
    simpa using Rational.section_mul 0 0 hx' hy

theorem cofactors (hx : IsNormal X.S) (V : Rational.Atlas X r)
    {M : Divisor X} {a : Fin r → X.F} (h : ∀ i, BB.Chart M (a i) (V.U i))
    (hd : Algebra.trdeg k X.F < (n : Cardinal.{u})) :
    ∃ p : MvPolynomial (Fin n × Fin r) k, p ≠ 0 ∧
      ∃ A : Fin r → Fin n → MvPolynomial (Fin n × Fin r) X.F,
        (∀ j i, Good (-M) (V.U j) (A j i)) ∧
        ∀ j, A j ⬝ᵥ row a = MvPolynomial.map (algebraMap k X.F) p := by
  obtain ⟨p,hp,hp'⟩ := uniform_elimination a (fun j => (h j).1) hd
  choose c hc using hp'
  let φ (j : Fin r) := (coefficients k a j).val.toRingHom
  let A := fun j i => C ((a j)⁻¹) * MvPolynomial.map (φ j) (c j i)
  refine ⟨p,hp,A,fun j i m => ?_,fun j => ?_⟩
  · have hs : IsSection (-M) (V.U j) 1 (a j)⁻¹ := by
      apply (unroundedSectionTest _ _ _ _ (inv_ne_zero (h j).1)).mpr
      intro P hp
      obtain ⟨_,_,hy,he⟩ := ((h j).2.2.2 P.val).mp hp
      have e := he P hy
      unfold ord at e ⊢
      rw [Scheme.ord_inv,Finsupp.neg_apply,Int.cast_neg]
      linarith
    unfold A
    rw [coeff_C_mul,coeff_map]
    simpa only [add_zero] using! Rational.section_mul (-M) 0 hs
      (coeff_regular hx V h j ((c j i).coeff m))
  have eq (i : Fin n) : MvPolynomial.map (φ j) (row (ratio k a j) i) =
      C ((a j)⁻¹) * row a i := by
    simp only [row,map_sum,map_mul,map_X,map_C,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change MvPolynomial.X (i,l) * C (a l / a j) = _
    rw [div_eq_mul_inv,map_mul]
    ring
  have hh := congrArg (MvPolynomial.map (φ j)) (hc j)
  simp only [map_sum,map_mul,eq,MvPolynomial.map_map] at hh
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro i _
  unfold A
  ring

theorem determinant_boundary (hx : IsNormal X.S) (V : Rational.Atlas X r)
    {M : Divisor X} {a : Fin r → X.F} (h : ∀ i, BB.Chart M (a i) (V.U i))
    (hp : Stacks.HProjective.IsHProjective X.toSpec)
    (hc : Cartier (-((n+2) • M)))
    (hd : Algebra.trdeg k X.F < ((n+2 : ℕ) : Cardinal.{u}))
    (hv : Rational.dimension hx (-((n+2) • M)) (n+1) = 0) :
    ∃ p : MvPolynomial (Fin (n+2) × Fin r) k, p ≠ 0 ∧
      ∃ A : Fin r → Fin (n+2) → MvPolynomial (Fin (n+2) × Fin r) X.F,
        (∀ j i, Good (-M) (V.U j) (A j i)) ∧
        (∀ j, A j ⬝ᵥ row a = MvPolynomial.map (algebraMap k X.F) p) ∧
        ∃ b : (Fin (n+1) → Fin r) → MvPolynomial (Fin (n+2) × Fin r) X.F,
          (∀ i, Good (-((n+2) • M)) (⨅ j, V.U (i j)) (b i)) ∧
          ∀ i, (Matrix.of (A ∘ i)).det = ∑ j : Fin (n+2), (-1)^j.val * b (i ∘ j.succAbove) := by
  obtain ⟨p,hp',A,hA,he⟩ := cofactors hx V h hd
  refine ⟨p,hp',A,hA,he,fill hx V _ hp hc hv _ (fun i => ?_) ?_⟩
  · rw [← smul_neg]
    refine Good.det hx _ (fun j l => ?_)
    exact (hA (i j) l).restrict (iInf_le _ j)
  exact cocycle A (row a) _ ((map_ne_zero_iff _
    (MvPolynomial.map_injective (algebraMap k X.F) (algebraMap k X.F).injective)).mpr hp') he

end BCHM.Foundations.Projection
end

/-!
# Integrality for the generic projection

We use properness, as in the valuative calculation for the projective
section ring in Session 3. The eliminants allow arbitrary fields here.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.HProjective
open scoped Classical

namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {X : Variety k} {ξ : Type}
    {n d r : ℕ} {M : Divisor X} {a : Fin r → X.F}

section
variable (H : Ambient k X.F ξ d) (S : Subring H.L)

theorem Ambient.polynomial (p : MvPolynomial ξ k) (hs : ∀ c, algebraMap H.K H.L c ∈ S) :
    H.v (MvPolynomial.map (algebraMap k X.F) p) ∈ S := by
  obtain ⟨c,hc⟩ := H.ground p
  rw [← hc]
  exact hs _

theorem Ambient.variable (i : ξ) (hs : ∀ c, algebraMap H.K H.L c ∈ S) :
    H.v (MvPolynomial.X i) ∈ S := by
  simpa only [map_X] using H.polynomial S (MvPolynomial.X i) hs

theorem Ambient.weight (p : MvPolynomial ξ X.F) (y : H.L)
    (hs : ∀ c, algebraMap H.K H.L c ∈ S)
    (hp : ∀ m ∈ p.support, y * H.j (p.coeff m) ∈ S) : y * H.v p ∈ S := by
  rw [p.as_sum,map_sum,Finset.mul_sum]
  apply S.sum_mem
  intro m hm
  rw [monomial_eq,map_mul,H.constants,← mul_assoc,Finsupp.prod,map_prod]
  exact S.mul_mem (hp _ hm)
    (S.prod_mem fun i _ => by rw [map_pow]; exact S.pow_mem (H.variable S i hs) _)
end

abbrev Forms (n r : ℕ) := Fin n × Fin r

variable (H : Ambient k X.F (Forms n r) d)
    (V : Rational.Atlas X r) (h : ∀ i, BB.Chart M (a i) (V.U i))
    (p : MvPolynomial (Forms n r) k)
    (A : Fin r → Fin n → MvPolynomial (Forms n r) X.F)

def Ambient.q (a : Fin r → X.F) (i : Fin n) : H.L := H.z * H.v (row a i)

abbrev Ambient.ring (a : Fin r → X.F) : Subalgebra H.K H.L :=
  Algebra.adjoin H.K (Set.range (H.q a))

abbrev Ambient.hull (a : Fin r → X.F) : Subring H.L :=
  (integralClosure (H.ring a) H.L).toSubring

include h in
theorem integral_section (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hp' : p ≠ 0)
    (hA : ∀ j i, Good (-M) (V.U j) (A j i))
    (he : ∀ j, A j ⬝ᵥ row a = MvPolynomial.map (algebraMap k X.F) p)
    {f : X.F} {e : ℕ} (hf : IsSection (e • M) ⊤ 1 f) :
    H.j f * H.z^e ∈ H.hull a := by
  let B := H.ring a
  have hr := iInf_valuationSubring_superset (s := (B.toSubring : Set H.L))
  rw [Subring.closure_eq] at hr
  change H.j f * H.z^e ∈ (integralClosure B.toSubring H.L).toSubring
  rw [← hr,Subring.mem_iInf]
  rintro ⟨W,hW⟩
  change _ ∈ W
  let S := W.toSubring
  have hbase (c : H.K) : algebraMap H.K H.L c ∈ S := hW (B.algebraMap_mem c)
  let U := W.comap H.j.toRingHom
  have hk (c : k) : algebraMap k X.F c ∈ U := by
    change H.j (algebraMap k X.F c) ∈ S
    simpa only [H.constants,map_C] using H.polynomial S (C c) hbase
  obtain ⟨x,hx'⟩ := BB.valuationCenter hp U hk
  obtain ⟨i,hi⟩ := V.cover x
  obtain ⟨hn,D,hxD,hD⟩ := ((h i).2.2.2 x).mp hi
  have hreg {t : X.F} (ht : IsSection 0 (V.U i) 1 t) : H.j t ∈ S := by
    obtain ⟨v,hv⟩ := Session1.germ_of_order_nonneg hx hi t fun P hP => by
      rcases ht with h0|ht
      · simp [h0,ord]
      simpa using ht P hP
    rw [← hv]
    exact hx' v
  have hpow : H.j (a i) * H.z ∈ S := by
    have hmem : ∑ j, H.j (a i) * H.v (A i j) * H.q a j ∈ S := by
      refine S.sum_mem fun j _ => S.mul_mem (H.weight S (A i j) _ hbase ?_)
        (hW (Algebra.subset_adjoin (Set.mem_range_self j)))
      intro m _
      rw [← map_mul]
      apply hreg
      have hsec : IsSection M (V.U i) 1 (a i) := by
        rcases (h i).2.1 with h0|hsec
        · exact Or.inl h0
        exact Or.inr fun P _ => hsec P trivial
      simpa using Rational.section_mul M (-M) hsec (hA i j m)
    have hh : H.j (a i) * H.z * H.v (MvPolynomial.map (algebraMap k X.F) p) ∈ S := by
      rw [← he,dotProduct,map_sum,Finset.mul_sum]
      convert hmem using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,Ambient.q]
      ring
    obtain ⟨c,hc⟩ := H.ground p
    have hne : H.v (MvPolynomial.map (algebraMap k X.F) p) ≠ 0 :=
      (map_ne_zero_iff _ H.v_inj).mpr
        ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k X.F).injective)).mpr hp')
    have hm := S.mul_mem hh (hbase c⁻¹)
    rwa [map_inv₀,hc,mul_assoc,mul_inv_cancel₀ hne,mul_one] at hm
  by_cases h0 : f = 0
  · simp [h0]
  obtain ⟨v,hv⟩ := Session1.germ_of_order_nonneg hx hxD (f / a i^e) (by
    intro P hP
    have h₁ : (ord P (a i) : ℝ) = - M P := by
      simpa using eq_neg_of_add_eq_zero_left (hD P hP)
    have h₂ := (unroundedSectionTest _ _ _ _ h0).mp hf P trivial
    rw [ord,Scheme.ord_div _ h0 (pow_ne_zero _ hn),Scheme.ord_pow]
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    unfold ord at h₁ h₂
    rw [h₁]
    simpa [Finsupp.smul_apply,nsmul_eq_mul] using h₂)
  have hs : H.j (f / a i^e) ∈ S := by rw [← hv]; exact hx' v
  have ht := S.mul_mem hs (S.pow_mem hpow e)
  rwa [map_div₀,map_pow,mul_pow,← mul_assoc,div_mul_cancel₀ _
    (pow_ne_zero _ ((map_ne_zero_iff H.j H.j.injective).mpr hn))] at ht

include h in
theorem independent (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hp' : p ≠ 0) (hd : n = d+1)
    (hA : ∀ j i, Good (-M) (V.U j) (A j i))
    (he : ∀ j, A j ⬝ᵥ row a = MvPolynomial.map (algebraMap k X.F) p) :
    AlgebraicIndependent H.K (H.q a) := by
  let B := H.ring a
  obtain ⟨i,_⟩ := V.cover (genericPoint X.S)
  obtain ⟨ha0,hs,ha,he'⟩ := h i
  have hi {f : X.F} {e : ℕ} (hf : IsSection (e • M) ⊤ 1 f) :
      _root_.IsIntegral B (H.j f * H.z^e) :=
    integral_section H V h p A hx hp hp' hA he hf
  have ht : IsAlgebraic B (H.j (a i) * H.z) := by
    have h1 := hi (e := 1) (f := a i) (by simpa using hs)
    rw [pow_one] at h1
    exact h1.isAlgebraic
  have hf : Nonempty (V.U i) := V.live i
  have := functionField_isFractionRing_of_isAffineOpen X.S (V.U i) ha
  let u := algebraMap Γ(X.S,V.U i) X.S.functionField
  have hc (x : Γ(X.S,V.U i)) : IsAlgebraic B (H.j (u x)) := by
    by_cases h0 : u x = 0
    · rw [h0,map_zero]
      exact isAlgebraic_zero
    have hx' : x ≠ 0 := fun h => h0 (by rw [h,map_zero])
    obtain ⟨m,hm⟩ := Session1.clear_poles (V := V.U i) (W := ⊤) 0 M (u x) (a i) h0 ha0
      (fun P hP => by
        rw [Finsupp.zero_apply,add_zero]
        exact_mod_cast Scheme.ord_algebraMap_section_nonneg (U := V.U i) ⟨P.val,hP⟩ hx')
      (fun P hP => by
        obtain ⟨_,_,hy,hh⟩ := (he' _).mp hP
        simpa using hh P hy)
      (fun P hP hP' => by
        simpa using Session1.generator_boundary ha0 hs P hP (mt (he' _).mpr hP'))
    have hi' := hi (e := m) (f := u x * a i ^ m) (by
      apply (unroundedSectionTest _ _ _ _ (mul_ne_zero h0 (pow_ne_zero _ ha0))).mpr
      exact fun P hP => by simpa using hm P hP)
    rw [map_mul,map_pow,mul_assoc,← mul_pow] at hi'
    have h0' := mul_ne_zero ((map_ne_zero_iff H.j H.j.injective).mpr ha0) H.nz
    simpa only [mul_assoc,mul_inv_cancel₀ (pow_ne_zero m h0'),mul_one] using
      hi'.isAlgebraic.mul (ht.pow m).inv
  have all (t : X.F) : IsAlgebraic B (H.j t) := by
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective Γ(X.S,V.U i) t
    rw [map_div₀,div_eq_mul_inv]
    exact (hc x).mul (hc y).inv
  have hz : IsAlgebraic B H.z := by
    have ha' := (map_ne_zero_iff H.j H.j.injective).mpr ha0
    simpa only [← mul_assoc,inv_mul_cancel₀ ha',one_mul] using (all (a i)).inv.mul ht
  have : Algebra.IsAlgebraic (Algebra.adjoin H.K (Set.range (H.q a))) H.L :=
    H.generated B all hz
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite H.K (H.q a) ?_).1
  rw [Cardinal.mk_fintype,Fintype.card_fin,Cardinal.lift_natCast,Cardinal.lift_id'.{0,u}]
  simpa only [← hd] using H.rank

end BCHM.Foundations.Projection
end

/-!
# Clearing the poles in an integral Čech computation

A cochain on a face is a finite polynomial whose coefficients are sections
on an intersection. Taking high enough powers of the chosen generators
clears every pole, including when an index repeats in the intersection.
-/
@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace MvPolynomial Filter Stacks.HProjective
open scoped Classical

namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars

variable {k : Type u} [Field k] {X : Variety k} {M : Divisor X} {n r d t : ℕ}
  {a : Fin r → X.F} (H : Ambient k X.F (Forms n r) d)
  (V : Rational.Atlas X r) (h : ∀ i, BB.Chart M (a i) (V.U i))

private theorem product_order {ι : Type} (b : ι → X.F) (hb : ∀ i, b i ≠ 0)
    (S : Finset ι) (P : Prime X) (D : Divisor X) :
    (ord P (∏ j ∈ S, b j) : ℝ) + S.card * D P =
      ∑ j ∈ S, ((ord P (b j) : ℝ) + D P) := by
  induction S using Finset.induction_on with
  | empty => simp [ord]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← ih]
    unfold ord
    rw [Scheme.ord_mul (hb i) (Finset.prod_ne_zero_iff.mpr (fun j _ => hb j))]
    push_cast
    ring

include h in
private theorem clear (ht : 0 < t) (e : ℕ) (i : Fin t → Fin r)
    {f : X.F} (hf : IsSection (-(e • M)) (⨅ j, V.U (i j)) 1 f) :
    ∀ᶠ m : ℕ in atTop, IsSection ((m*t-e) • M) ⊤ 1
      (f * (∏ j, a (i j)) ^ m) := by
  by_cases hf' : f = 0
  · exact Eventually.of_forall fun _ => Or.inl (by simp [hf'])
  let U := ⨅ j, V.U (i j)
  let b := ∏ j, a (i j)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (h _).1
  have he (P : Prime X) : (ord P b : ℝ) + (t • M) P =
      ∑ j, ((ord P (a (i j)) : ℝ) + M P) := by
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    simpa only [Finset.card_univ,Fintype.card_fin,b,Function.comp_apply] using
      product_order (a ∘ i) (fun j => (h _).1) Finset.univ P M
  have hnn (P : Prime X) (j : Fin t) (_ : j ∈ Finset.univ) :
      0 ≤ (ord P (a (i j)) : ℝ) + M P := by
    simpa using (unroundedSectionTest _ _ _ _ (h (i j)).1).mp (h (i j)).2.1 P trivial
  have hz (P : Prime X) (hP : P.val ∈ U) : (ord P b:ℝ) + (t • M) P = 0 := by
    rw [he]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨_,_,hy,hy'⟩ := ((h (i j)).2.2.2 _).mp ((iInf_le (fun j => V.U (i j)) j) hP)
    simpa using hy' P hy
  have hpos (P : Prime X) (_ : P.val ∈ (⊤ : X.S.Opens)) (hP : P.val ∉ U) :
      0 < (ord P b:ℝ) + (t • M) P := by
    rw [he]
    obtain ⟨j,hj⟩ : ∃ j, P.val ∉ V.U (i j) := by
      by_contra! hall
      exact hP (by change P.val ∈ (U : Set X.S); simp [U,Opens.coe_iInf,hall])
    refine Finset.sum_pos' (hnn P) ⟨j,Finset.mem_univ _,?_⟩
    simpa using Session1.generator_boundary (h (i j)).1 (h (i j)).2.1 P trivial
      (mt ((h (i j)).2.2.2 _).mpr hj)
  obtain ⟨m₀,hm₀⟩ := Session1.clear_poles (-(e • M)) (t • M) f b hf' hb
    (fun P hp => by simpa using (unroundedSectionTest _ _ _ _ hf').mp hf P hp) hz hpos
  filter_upwards [eventually_ge_atTop e,eventually_ge_atTop m₀] with m hm hm'
  apply (unroundedSectionTest _ _ _ _ (mul_ne_zero hf' (pow_ne_zero m hb))).mpr
  intro P _
  have hle : e ≤ m*t := hm.trans (Nat.le_mul_of_pos_right _ ht)
  have hb' : 0 ≤ (ord P b : ℝ) + (t • M) P := (he P).symm ▸ Finset.sum_nonneg (hnn P)
  have ha := hm₀ P trivial
  change 0 ≤ (ord P (f * b ^ m) : ℝ) + _
  unfold ord at ha hb' ⊢
  rw [Scheme.ord_mul hf' (pow_ne_zero _ hb),Scheme.ord_pow] at ha ⊢
  simp only [Finsupp.add_apply,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul] at ha hb' ⊢
  rw [Nat.cast_sub hle]
  push_cast at ha ⊢
  have hmp : 0 ≤ (m : ℝ) - m₀ := sub_nonneg.mpr (by exact_mod_cast hm')
  linarith only [ha,mul_nonneg hmp hb']

variable (p : MvPolynomial (Forms n r) k)
    (A : Fin r → Fin n → MvPolynomial (Forms n r) X.F)

def Ambient.tau (p : MvPolynomial (Forms n r) k) :=
  H.v (MvPolynomial.map (algebraMap k X.F) p) * H.z

theorem Ambient.tau_ne_zero (hp : p ≠ 0) : H.tau p ≠ 0 :=
  mul_ne_zero ((map_ne_zero_iff _ H.v_inj).mpr
    ((map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k X.F).injective)).mpr hp)) H.nz

def Ambient.w (a : Fin r → X.F) (m : ℕ) (i : Fin n) (j : Fin r) : H.L :=
  (H.v (MvPolynomial.X (i,j)) * (H.j (a j) * H.z))^m

theorem Ambient.w_sum (a : Fin r → X.F) (p e : ℕ) [Fact p.Prime] [CharP H.L p]
    (i : Fin n) : (∑ j, H.w a (p^e) i j) = H.q a i ^ (p^e) := by
  have heq : H.q a i =
      ∑ j, (H.v (MvPolynomial.X (i,j)) * (H.j (a j) * H.z)) := by
    rw [Ambient.q,row,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul,H.constants]
    ring
  have h' := congrArg (iterateFrobenius H.L p e) heq
  rw [map_sum] at h'
  exact h'.symm

theorem Ambient.hull_ground (a : Fin r → X.F) (c : H.K) :
    algebraMap H.K H.L c ∈ H.hull a :=
  isIntegral_algebraMap (x := (⟨_, (H.ring a).algebraMap_mem c⟩ : H.ring a))

include h in
theorem clear_weights (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hp' : p ≠ 0) (hA : ∀ j i, Good (-M) (V.U j) (A j i))
    (he : ∀ j, A j ⬝ᵥ row a = MvPolynomial.map (algebraMap k X.F) p)
    (ht : 0 < t) (e : ℕ) (i : Fin t → Fin r)
    (f : MvPolynomial (Forms n r) X.F)
    (hf : Good (-(e • M)) (⨅ j, V.U (i j)) f) :
    ∀ᶠ m : ℕ in atTop, ∀ g : Fin t → Fin n,
      (∏ j, H.w a m (g j) (i j)) * (H.v f / H.tau p ^ e) ∈ H.hull a := by
  have hf' : ∀ᶠ m : ℕ in atTop, ∀ l ∈ f.support, IsSection ((m*t-e) • M) ⊤ 1
      (f.coeff l * (∏ j, a (i j)) ^ m) :=
    f.support.finite_toSet.eventually_all.mpr fun l _ => clear V h ht e i (hf l)
  filter_upwards [hf',eventually_ge_atTop e] with m hm hme g
  let S := H.hull a
  let b := ∏ j, a (i j)
  let T := H.v (MvPolynomial.map (algebraMap k X.F) p)
  have hdiv : (T^e)⁻¹ ∈ S := by
    obtain ⟨c,hc⟩ := H.ground p
    unfold T
    rw [← hc,← map_pow,← map_inv₀]
    exact H.hull_ground _ _
  have hy : (H.j (b^m) * H.z^(m*t-e)) * H.v f ∈ S := by
    apply H.weight _ _ _ (H.hull_ground _)
    intro l hl
    have hi := integral_section H V h p A hx hp hp' hA he (hm l hl)
    rw [map_mul] at hi
    change H.j (f.coeff l) * H.j (b^m) * H.z^(m*t-e) ∈ S at hi
    rwa [mul_comm _ (H.j (f.coeff l)),← mul_assoc]
  let Xg := ∏ j, H.v (MvPolynomial.X (g j,i j)) ^ m
  have hX : Xg ∈ S := S.prod_mem fun j _ =>
    S.pow_mem (H.variable S _ (H.hull_ground _)) _
  have hw : (∏ j, H.w a m (g j) (i j)) = Xg * (H.j (b^m) * H.z^(m*t)) := by
    simp only [Ambient.w,mul_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,← Finset.prod_pow,← pow_mul,Xg,b]
    simp [map_prod,Finset.prod_pow,pow_mul]
  have hle : e ≤ m*t := hme.trans (Nat.le_mul_of_pos_right _ ht)
  rw [hw,show H.tau p = T * H.z from rfl,mul_pow,div_eq_mul_inv,mul_inv_rev,
    show H.z ^ (m*t) = H.z^(m*t-e)*H.z^e by rw [← pow_add,Nat.sub_add_cancel hle]]
  convert S.mul_mem hX (S.mul_mem hy hdiv) using 1
  have hz := pow_ne_zero e H.nz
  field_simp
end BCHM.Foundations.Projection
end

/-!
# Nonvanishing by projection over the generic coefficient field

The determinant cocycle can be lifted coefficient by coefficient if top
cohomology vanishes. Contracting a lift with high Frobenius powers contradicts
monomial nonmembership after integral extension.
-/
@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace MvPolynomial Filter Stacks.HProjective
open scoped Classical

namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars

variable {k : Type u} [Field k] {X : Variety k} {M : Divisor X} {s r : ℕ}
  {a : Fin r → X.F}

private theorem contradiction {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hproj : IsHProjective X.toSpec)
    (V : Rational.Atlas X r) (h : ∀ i, BB.Chart M (a i) (V.U i))
    (H : Ambient k X.F (Forms (s+2) r) (s+1))
    (P : MvPolynomial (Forms (s+2) r) k) (hP : P ≠ 0)
    (A : Fin r → Fin (s+2) → MvPolynomial (Forms (s+2) r) X.F)
    (hA : ∀ j i, Good (-M) (V.U j) (A j i))
    (he : ∀ j, A j ⬝ᵥ row a = MvPolynomial.map (algebraMap k X.F) P)
    (b : (Fin (s+1) → Fin r) → MvPolynomial (Forms (s+2) r) X.F)
    (hb : ∀ i, Good (-((s+2) • M)) (⨅ j, V.U (i j)) (b i))
    (hdet : ∀ i, (Matrix.of (A ∘ i)).det =
      ∑ j : Fin (s+2), (-1)^j.val * b (i ∘ j.succAbove)) : False := by
  let Q := H.q a
  let S := H.hull a
  let B := fun j i => H.v (A j i) / H.tau P
  let c := fun i => H.v (b i) / H.tau P ^ (s+2)
  have hQ (i) : Q i ∈ S :=
    isIntegral_algebraMap (x := (⟨_,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : H.ring a))
  have hB (j) : B j ⬝ᵥ Q = 1 := by
    refine Eq.trans (b := (H.v (A j ⬝ᵥ row a) * H.z) / H.tau P) ?_
      (by rw [he]; exact div_self (H.tau_ne_zero P hP))
    rw [dotProduct,dotProduct,map_sum,Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold B Q Ambient.q
    rw [map_mul]
    ring
  have hc (i : Fin (s+2) → Fin r) :
      (Matrix.of (B ∘ i)).det = ∑ j : Fin (s+2), (-1:H.L)^j.val * c (i ∘ j.succAbove) := by
    have hm : Matrix.of (B ∘ i) =
        (H.tau P)⁻¹ • H.v.mapMatrix (Matrix.of (A ∘ i)) := by
      ext l m
      change H.v (A (i l) m) / _ = (H.tau P)⁻¹ * H.v (A (i l) m)
      rw [div_eq_mul_inv,mul_comm]
    rw [hm,Matrix.det_smul,Fintype.card_fin,← H.v.map_det,hdet,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold c
    rw [map_mul,map_pow,map_neg,map_one,div_eq_mul_inv,inv_pow]
    ring
  have h₁ : ∀ᶠ m : ℕ in atTop, ∀ i j l, H.w a m i j * B j l ∈ S := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_
    have ha : Good (-((1:ℕ) • M)) (⨅ _ : Fin 1, V.U j) (A j l) := by simpa using hA j l
    exact (clear_weights H V h P A hx hproj hP hA he one_pos 1 (fun _ => j) (A j l) ha).mono
      fun _ hm => by simpa only [Fin.prod_univ_one,pow_one] using hm (fun _ => i)
  have h₂ : ∀ᶠ m : ℕ in atTop, ∀ i : Fin (s+2), ∀ g : Fin (s+1) → Fin r,
      (∏ j, H.w a m (i.succAbove j) (g j)) * c g ∈ S := by
    exact eventually_all.mpr fun i => eventually_all.mpr fun g =>
      (clear_weights H V h P A hx hproj hP hA he (Nat.succ_pos _) _ g (b g) (hb g)).mono
        fun _ hm => hm i.succAbove
  have ht : Tendsto (fun e : ℕ => p^e) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
  obtain ⟨e,hw,hv⟩ := (ht.eventually (h₁.and h₂)).exists
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero e hp.ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP H.L p := charP_of_injective_ringHom (algebraMap k H.L).injective p
  obtain ⟨g,hg,hg'⟩ := membership_of_boundary S B Q hQ hB c hc m (H.w a (p^e))
    (fun i => (H.w_sum a p e i).trans (congrArg (Q i ^ ·) hm)) hw hv
  exact monomial_nonmembership p Q (independent H V h P A hx hproj hP rfl hA he) g hg (m+1) hg'

theorem positive {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : IsNormal X.S) (hproj : IsHProjective X.toSpec)
    (hd : topologicalKrullDim X.S = (s+1 : ℕ)) (M : Divisor X)
    (hc : Cartier M) (ha : AbsAmple M)
    (hf : ∀ x : X.S, ∃ f, IsSection M ⊤ 1 f ∧ GeneratesAt M 1 f x)
    (hc' : Cartier (-((s+2) • M))) :
    0 < Rational.dimension hx (-((s+2) • M)) (s+1) := by
  apply Nat.pos_of_ne_zero
  intro hv
  obtain ⟨r,V,a,h⟩ := atlas hx hproj hc ha hf
  have hr : Algebra.trdeg k X.F = ((s+1 : ℕ) : Cardinal.{u}) := by
    obtain ⟨hft,h⟩ := X.genericDimension
    have he : Cardinal.toNat (Algebra.trdeg k X.F) = s+1 := by exact_mod_cast h.symm.trans hd
    rw [← he,Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k X.F)]
  have hlt : Algebra.trdeg k X.F < ((s+2 : ℕ) : Cardinal.{u}) := by
    rw [hr]
    exact_mod_cast Nat.lt_succ_self (s+1)
  obtain ⟨P,hP,A,hA,he,b,hb,hdet⟩ := determinant_boundary hx V h hproj hc' hlt hv
  exact contradiction hp hx hproj V h (ambient hr) P hP A hA he b hb hdet

end BCHM.Foundations.Projection
end
