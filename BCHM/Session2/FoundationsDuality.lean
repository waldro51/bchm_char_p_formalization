module

public import BCHM.Session1.ChartClearing
public import BCHM.Session2.FoundationsFormula
public import BCHM.Session2.FoundationsResidue
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

universe u

/-!
# The finite projection pairing

The ordered Čech quotient for D is dual to the space of functionals from
the function field to the field of coordinate ratios satisfying one lattice
condition on each chart. We first pass from Čech functionals to field maps.
-/

@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n s d : ℕ}

def weight (i : Fin n) (v : Fin n → ℤ) : balanced n :=
  ⟨v - Pi.single i (∑ j, v j),by
    change ∑ j, (v j - (Pi.single i (∑ l, v l) : Fin n → ℤ) j) = 0
    simp [Finset.sum_sub_distrib,Pi.single_apply]⟩

theorem weight_ne (i : Fin n) (v : Fin n → ℤ) {j : Fin n} (h : j ≠ i) :
    (weight i v).val j = v j := by simp [weight,h]

def twist (i : Fin n) := weight i (fun _ => 1)

theorem polynomial_le_LaurentRing {a : Fin (d+1) → F} (ha : ∀ i, a i ≠ 0)
    (i : Fin (d+1)) : polynomial k a i ≤ LaurentRing k a := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨j,rfl⟩
  change (a (i.succAbove j) / a i) ∈ LaurentRing k a
  rw [← Laurent_delta ha]
  exact Laurent_mem _ _ _

theorem polynomial_monomial {a : Fin (d+1) → F} (ha : ∀ i, a i ≠ 0)
    (i : Fin (d+1)) {e : balanced (d+1)} (h : ∀ j, j ≠ i → 0 ≤ e.val j) :
    Laurent a e ∈ polynomial k a i := by
  rw [Laurent_chart ha i]
  refine Subalgebra.prod_mem _ fun j _ => ?_
  rw [← Int.toNat_of_nonneg (h _ (i.succAbove_ne j)),zpow_natCast]
  exact pow_mem (Algebra.subset_adjoin (Set.mem_range_self j)) _

variable {X : Variety k} {D M : Divisor X} {W : Rational.Atlas X (s+2)}
  {t : Fin (s+2) → X.F} (ht : ∀ i, BB.Chart M (t i) (W.U i))
  (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)

private theorem affine_regular {U : X.S.Opens} [Nonempty U] (x : Γ(X.S,U)) :
    IsSection 0 U 1 (algebraMap Γ(X.S,U) X.S.functionField x) := by
  by_cases h : x = 0
  · exact Or.inl (by simp [h])
  exact Or.inr fun P hP => by
    simpa [ord] using Scheme.ord_algebraMap_section_nonneg (U := U) ⟨P.val,hP⟩ h

include ht hx hp in
theorem regular_multiplier (i : Fin (s+2)) (f : X.F) :
    ∃ b ∈ polynomial k t i, b ≠ 0 ∧ IsSection 0 (W.U i) 1 (b*f) := by
  have := W.live i
  have := functionField_isFractionRing_of_isAffineOpen X.S (W.U i) (W.aff i)
  let B := polynomial k t i
  let A := Γ(X.S,W.U i)
  let g := algebraMap A X.S.functionField
  obtain ⟨e,he,h⟩ := chart_finite W ht hx hp i
  let := e.toAlgebra
  have : Algebra.IsIntegral B A :=
    ⟨(RingHom.finite_iff_isIntegral_and_finiteType.mp he).1⟩
  obtain ⟨x,y,hy,hxy⟩ := IsFractionRing.div_surjective A f
  have hy' : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hn := Ideal.under_ne_bot_of_integral_mem (R := B) hy'
    (Ideal.subset_span (Set.mem_singleton y)) (Algebra.IsIntegral.isIntegral y)
  obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hb
  change e b = y * u at hu
  have hg : g y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  refine ⟨b.val,b.property,fun he => hb' (Subtype.ext he),?_⟩
  have he' : b.val * f = g (x*u) := by
    change g x/g y = f at hxy
    rw [← hxy,← h b,hu]
    change g (y*u)*(g x/g y) = _
    rw [map_mul,map_mul]
    field_simp
  rw [he']
  exact affine_regular _

include ht hx hp in
theorem section_multiplier (hc : Cartier D) (i : Fin (s+2)) (f : X.F) :
    ∃ b ∈ polynomial k t i, b ≠ 0 ∧ IsSection D (W.U i) 1 (b*f) := by
  have := W.live i
  obtain ⟨x,hx'⟩ := Classical.arbitrary (W.U i)
  obtain ⟨w,hw,hg⟩ := Session1.chart_section hx hc (W.aff i) hx'
  have hw' : IsSection D (W.U i) 1 w :=
    (unroundedSectionTest _ _ _ _ hg.1).mpr (fun P hP => by simpa using hw P hP)
  obtain ⟨b,hb,hn,hf⟩ := regular_multiplier ht hx hp i (f/w)
  refine ⟨b,hb,hn,?_⟩
  simpa only [zero_add,mul_assoc,div_mul_cancel₀ _ hg.1] using
    Rational.section_mul _ _ hf hw'

variable {l L : X.F →ₗ[k] k}
  (hL : ∀ e, L (Laurent t e) = if e = 0 then 1 else 0)

def Compatible (W : Rational.Atlas X (s+2)) (t : Fin (s+2) → X.F) (D : Divisor X)
    (ψ : X.F →ₗ[LaurentField k t] LaurentField k t) : Prop :=
  ∀ i f, IsSection D (W.U i) 1 f →
    (ψ f).val / Laurent t (twist i) ∈ polynomial k t i

include ht hL in
private theorem chart_value (hl : Rational.Ordered.Vanish D W l)
    (i : Fin (s+2)) {f z : X.F} (hf : IsSection D (W.U i) 1 f)
    (hm : Match t L l f z) :
    z / Laurent t (twist i) ∈ polynomial k t i := by
  have ha : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have hz := hm.1
  rw [LaurentRing_mem_iff ha,← Finsupp.range_linearCombination] at hz
  obtain ⟨b,rfl⟩ := hz
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_div]
  refine Subalgebra.sum_mem _ fun e he => ?_
  rw [smul_div_assoc,← Laurent_sub ha]
  refine (polynomial k t i).smul_mem (polynomial_monomial ha i (fun j hj => ?_)) _
  have hb : l (f / Laurent t e) ≠ 0 := by
    rw [← hm.2,Laurent_coefficient ha hL]
    exact Finsupp.mem_support_iff.mp he
  have hpos := coefficient_pos ht hl i hf e hb j hj
  change 0 ≤ e.val j - (twist i).val j
  rw [twist,weight_ne _ _ hj]
  omega

include ht hx hp hL in
theorem functional (hc : Cartier D) (hl : Rational.Ordered.Vanish D W l) :
    ∃ ψ : X.F →ₗ[LaurentField k t] LaurentField k t, Compatible W t D ψ ∧
      ∀ f, IsSection D (⨅ i, W.U i) 1 f → Match t L l f (ψ f).val := by
  have ha : ∀ j, t j ≠ 0 := fun j => (ht j).1
  have hr (i : Fin (s+2)) (f) (hf : IsSection D (W.U i) 1 f) :
      IsSection D (⨅ j, W.U j) 1 f := by
    rcases hf with h|h
    · exact Or.inl h
    exact Or.inr fun P hP => h P ((mem_chamber W _).mp hP i)
  have hex (f : X.F) : ∃ b ∈ LaurentRing k t, b ≠ 0 ∧
      (Function.support fun e => l (b*f / Laurent t e)).Finite := by
    obtain ⟨b,hb,hn,hf⟩ := section_multiplier ht hx hp hc 0 f
    exact ⟨b,polynomial_le_LaurentRing ha 0 hb,hn,coefficient_finite ht hl (hr 0 _ hf)⟩
  obtain ⟨ψ,hψ⟩ := extend_match ha hL hex
  have hm (f) (hf : IsSection D (⨅ j, W.U j) 1 f) : Match t L l f (ψ f).val := by
    obtain ⟨z,hz⟩ := exists_match ha hL f (coefficient_finite ht hl hf)
    rw [RationalMatch.unique ha hL (hψ f) hz.rational]
    exact hz
  exact ⟨ψ,fun i f hf => chart_value ht hL hl i hf (hm f (hr i _ hf)),hm⟩

end BCHM.Foundations.Projection
end

/-!
# The converse residue pairing

To evaluate a chart functional on a section of a face, multiply the
section by a Laurent monomial clearing all other poles. The prescribed
positive exponent in the missing coordinate survives this operation, so
the Laurent constant coefficient vanishes.
-/

@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace Stacks.HProjective
open scoped Classical

namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n s d : ℕ}

theorem Laurent_nsmul {a : Fin n → F} (ha : ∀ i, a i ≠ 0) (m : ℕ) (e : balanced n) :
    Laurent a (m • e) = Laurent a e ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul,Laurent_add ha,ih,pow_succ]

theorem Laurent_in_field (k : Type u) [Field k] [Algebra k F]
    (t : Fin n → F) (e : balanced n) : Laurent t e ∈ LaurentField k t :=
  IntermediateField.subset_adjoin _ _ (Set.mem_range_self e)

theorem Laurent_mul_linear (t : Fin n → F)
    (ψ : F →ₗ[LaurentField k t] LaurentField k t) (x : F) (e : balanced n) :
    (ψ (x * Laurent t e)).val = (ψ x).val * Laurent t e := by
  let c : LaurentField k t := ⟨_,Laurent_in_field k t e⟩
  rw [mul_comm,mul_comm (ψ x).val]
  exact congrArg Subtype.val (map_smul ψ c x)

private theorem nonconstant {t : Fin (d+1) → F} (ht : ∀ i, t i ≠ 0)
    {L : F →ₗ[k] k} (hL : ∀ e, L (Laurent t e) = if e = 0 then 1 else 0)
    (i j : Fin (d+1)) (h : i ≠ j) {q : F} (hq : q ∈ polynomial k t j)
    (e : balanced (d+1)) (he : 0 < e.val i) : L (Laurent t e * q) = 0 := by
  change q ∈ (Algebra.adjoin k (Set.range (coordinate t j))).toSubmodule at hq
  rw [Algebra.adjoin_eq_span] at hq
  have hpos (b : F) (hb : b ∈ Submonoid.closure (Set.range (coordinate t j))) :
      ∃ u : balanced (d+1), 0 ≤ u.val i ∧ Laurent t u = b := by
    induction hb using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨l,rfl⟩ := hx
      refine ⟨delta (j.succAbove l) j,?_,Laurent_delta ht _ _⟩
      simp [delta,Pi.single_apply,h]
      split <;> norm_num
    | one => exact ⟨0,le_rfl,Laurent_zero t⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨u+v,add_nonneg hu hv,Laurent_add ht _ _⟩
  induction hq using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨u,hu,rfl⟩ := hpos _ hb
    have hne : e + u ≠ 0 := by
      intro hz
      have h : e.val i + u.val i = 0 := congrArg (fun v : balanced (d+1) => v.val i) hz
      omega
    rw [← Laurent_add ht,hL,ite_eq_right hne]
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add,map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]

variable {X : Variety k} {D M : Divisor X} {W : Rational.Atlas X (s+2)}
  {t : Fin (s+2) → X.F} (ht : ∀ i, BB.Chart M (t i) (W.U i))
  {L : X.F →ₗ[k] k} (hL : ∀ e, L (Laurent t e) = if e = 0 then 1 else 0)

include ht in
theorem clear_translate {U : X.S.Opens} (j : Fin (s+2)) (v : Fin (s+2) → ℤ)
    (hv : ∀ i, 0 ≤ v i) (hU : ∀ x : X.S, x ∈ U ↔ ∀ i, 0 < v i → x ∈ W.U i)
    {f : X.F} (hf : IsSection D U 1 f) :
    ∃ e : balanced (s+2), (∀ i, i ≠ j → v i = 0 → e.val i = 0) ∧
      IsSection D (W.U j) 1 (f * Laurent t e) := by
  by_cases h0 : f = 0
  · exact ⟨0,fun _ _ _ => rfl,Or.inl (by simp [h0])⟩
  let w := weight j v
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  have hne := Laurent_ne ha w
  have hz (P : Prime X) (hP : P.val ∈ U) (hPj : P.val ∈ W.U j) :
      (ord P (Laurent t w) : ℝ) = 0 := by
    rw [Laurent_order M ha]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : i = j
    · subst i; rw [chart_order_zero ht _ _ hPj,mul_zero]
    by_cases h' : 0 < v i
    · rw [chart_order_zero ht _ _ ((hU _).mp hP i h'),mul_zero]
    rw [show w.val i = 0 from (weight_ne _ _ h).trans (by linarith [hv i]),Int.cast_zero,zero_mul]
  have hp (P : Prime X) (hP : P.val ∈ W.U j) (h' : P.val ∉ U ⊓ W.U j) :
      0 < (ord P (Laurent t w) : ℝ) + (0 : Divisor X) P := by
    have hn : ¬ ∀ i, 0 < v i → P.val ∈ W.U i := fun h => h' ⟨(hU _).mpr h,hP⟩
    push Not at hn
    obtain ⟨i,hi,hn⟩ := hn
    have hij : i ≠ j := fun h => hn (h.symm ▸ hP)
    rw [Finsupp.zero_apply,add_zero,Laurent_order M ha]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
    · by_cases he : l = j
      · subst l; rw [chart_order_zero ht _ _ hP,mul_zero]
      rw [show w.val l = v l from weight_ne _ _ he]
      exact mul_nonneg (by exact_mod_cast hv l) (chart_order ht _ _)
    · rw [show w.val i = v i from weight_ne _ _ hij]
      exact mul_pos (by exact_mod_cast hi) (chart_order_pos ht _ _ hn)
  obtain ⟨m,hm⟩ := Session1.clear_poles (V := U ⊓ W.U j) (W := W.U j)
    D 0 f (Laurent t w) h0 hne
    (fun P hP => by simpa using (unroundedSectionTest _ _ _ _ h0).mp hf P hP.1)
    (fun P hP => by simp [hz P hP.1 hP.2]) hp
  refine ⟨m • w,fun i h h' => ?_,?_⟩
  · change m • w.val i = 0
    rw [show w.val i = v i from weight_ne _ _ h,h',smul_zero]
  · rw [Laurent_nsmul ha]
    apply (unroundedSectionTest _ _ _ _ (mul_ne_zero h0 (pow_ne_zero _ hne))).mpr
    exact fun P hP => by simpa using hm P hP

def evaluate (L : X.F →ₗ[k] k) (ψ : X.F →ₗ[LaurentField k t] LaurentField k t) :
    X.F →ₗ[k] k :=
  L.comp ((LaurentField k t).val.toLinearMap.comp (ψ.restrictScalars k))

variable {ψ : X.F →ₗ[LaurentField k t] LaurentField k t}

include ht hL in
theorem compatible_vanish (hψ : Compatible W t D ψ) :
    Rational.Ordered.Vanish D W (evaluate L ψ) := by
  intro i f hf
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  obtain ⟨j,hij⟩ := exists_ne i
  let v (l : Fin (s+2)) : ℤ := if l = i then 0 else 1
  have hv (l) : 0 < v l ↔ l ≠ i := by by_cases h : l = i <;> simp [v,h]
  obtain ⟨e,he,hf⟩ := clear_translate ht j v (by intro l; unfold v; split <;> omega)
    (fun x => by simp only [mem_face,hv]) hf
  let q := (ψ (f*Laurent t e)).val / Laurent t (twist j)
  have hq : q ∈ polynomial k t j := hψ j _ hf
  have hpos : 0 < (twist j - e).val i := by
    change 0 < (twist j).val i - e.val i
    rw [twist,weight_ne _ _ hij.symm,he i hij.symm (by simp [v])]
    norm_num
  have hval : (ψ f).val = Laurent t (twist j-e) * q := by
    unfold q
    rw [Laurent_mul_linear,Laurent_sub ha]
    have h₁ := Laurent_ne ha (twist j)
    have h₂ := Laurent_ne ha e
    field_simp
  change L (ψ f).val = 0
  rw [hval]
  exact nonconstant ha hL i j hij.symm hq _ hpos

include ht in
theorem compatible_match (hψ : Compatible W t D ψ) (L : X.F →ₗ[k] k)
    {f : X.F} (hf : IsSection D (⨅ i, W.U i) 1 f) :
    Match t L (evaluate L ψ) f (ψ f).val := by
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  constructor
  · let j : Fin (s+2) := 0
    obtain ⟨e,_,he⟩ := clear_translate ht j (fun _ => 1) (fun _ => zero_le_one)
      (fun x => by simp [mem_chamber]) hf
    have h := polynomial_le_LaurentRing ha j (hψ j _ he)
    have h' := mul_mem (Laurent_mem k t (twist j - e)) h
    rw [Laurent_sub ha,Laurent_mul_linear] at h'
    convert h' using 1
    have h₁ := Laurent_ne ha (twist j)
    have h₂ := Laurent_ne ha e
    field_simp
  · intro e
    change L _ = L (ψ (f/Laurent t e)).val
    have he : (ψ (f/Laurent t e)).val = (ψ f).val / Laurent t e := by
      rw [eq_div_iff (Laurent_ne ha e),← Laurent_mul_linear,div_mul_cancel₀ _ (Laurent_ne ha e)]
    rw [he]

include ht hL in
theorem dual_test (hx : IsNormal X.S) (hp : IsHProjective X.toSpec) (hc : Cartier D) :
    ∃ w : Fin (Rational.dimension hx D (s+1)) → X.F,
      (∀ ψ : X.F →ₗ[LaurentField k t] LaurentField k t, Compatible W t D ψ →
        (∀ i, L (ψ (w i)).val = 0) → ψ = 0) ∧
      ∀ v : Fin (Rational.dimension hx D (s+1)) → k,
        ∃ ψ : X.F →ₗ[LaurentField k t] LaurentField k t, Compatible W t D ψ ∧
          ∀ i, L (ψ (w i)).val = v i := by
  obtain ⟨w,hw,hzero,hs⟩ := Rational.Ordered.dual hx D W hp hc
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  refine ⟨w,?_,fun v => ?_⟩
  · intro ψ hψ hv
    let l := evaluate L ψ
    have hzero' := hzero l (compatible_vanish ht hL hψ) hv
    have hz (x : X.F) (hx' : IsSection D (⨅ i, W.U i) 1 x) : (ψ x).val = 0 := by
      have hm := compatible_match ht hψ L hx'
      refine Match.unique ha hL hm ⟨zero_mem _,fun e => ?_⟩
      rw [zero_div,map_zero]
      symm
      apply hzero'
      by_cases h : x = 0
      · exact Or.inl (by rw [h,zero_div])
      apply (unroundedSectionTest _ _ _ _ (div_ne_zero h (Laurent_ne ha e))).mpr
      intro P hP
      have ho : (ord P (Laurent t e) : ℝ) = 0 := by
        rw [Laurent_order M ha]
        exact Finset.sum_eq_zero fun i _ => by
          rw [chart_order_zero ht _ _ ((mem_chamber W _).mp hP i),mul_zero]
      rw [ord,Scheme.ord_div _ h (Laurent_ne ha e),Int.cast_sub]
      unfold ord at ho
      rw [ho,sub_zero]
      exact (unroundedSectionTest _ _ _ _ h).mp hx' P hP
    apply LinearMap.ext
    intro f
    obtain ⟨b,hb,hn,hf⟩ := section_multiplier ht hx hp hc 0 f
    have hi : b ∈ LaurentField k t := IntermediateField.algebra_adjoin_le_adjoin _ _
      (polynomial_le_LaurentRing ha 0 hb)
    let c : LaurentField k t := ⟨b,hi⟩
    have hc' : c ≠ 0 := fun h => hn (congrArg Subtype.val h)
    have he : ψ (c • f) = 0 := by
      apply Subtype.ext
      apply hz
      rcases hf with h|h
      · exact Or.inl h
      exact Or.inr fun P hP => h P ((mem_chamber W _).mp hP 0)
    rw [map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hc'
  · obtain ⟨l,hl,he⟩ := hs v
    obtain ⟨ψ,hψ,hm⟩ := functional ht hx hp hL hc hl
    refine ⟨ψ,hψ,fun i => ?_⟩
    simpa [he] using (hm _ (hw i)).2 0

end BCHM.Foundations.Projection
end

/-!
# The lattice of a projection functional

The finite morphism supplies a polynomial ring B inside each affine
chart A. Its complementary module is bounded above and below by
nonzero fractional principal ideals. The denominator test over B gives
a criterion for membership in terms of the primes of height one of A.
-/

@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace Stacks.HProjective
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
section
variable {E F : Type u} [Field E] [Field F] [Algebra E F]

def pairing (φ : F →ₗ[E] E) := (LinearMap.mul E F).compr₂ φ

theorem pairing_bijective [Module.Finite E F] {φ : F →ₗ[E] E} (hφ : φ 1 ≠ 0) :
    Function.Bijective (pairing φ) := by
  have inj : Function.Injective (pairing φ) := by
    intro x y h
    by_contra hn
    have he : φ (x * (x-y)⁻¹) = φ (y * (x-y)⁻¹) := DFunLike.congr_fun h _
    apply hφ
    rw [← mul_inv_cancel₀ (sub_ne_zero.mpr hn),sub_mul,map_sub,he,sub_self]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := pairing φ) Subspace.dual_finrank_eq.symm).mp inj⟩

section
variable {B A : Type u} [CommRing B] [IsDomain B] [CommRing A] [IsDomain A]
  [Algebra B A] [Module.Finite B A] [Algebra A F] [IsFractionRing A F]
  [Algebra B E] [IsFractionRing B E]
  (he : ∀ b : B, algebraMap A F (algebraMap B A b) = algebraMap E F (algebraMap B E b))

include he in
theorem field_finite : Module.Finite E F := by
  let : Algebra B F := (algebraMap E F).comp (algebraMap B E) |>.toAlgebra
  have : IsScalarTower B E F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B A F := .of_algebraMap_eq fun b => (he b).symm
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors B)
  have hne (b : B) (hb : b ∈ nonZeroDivisors B) : algebraMap B A b ≠ 0 := by
    intro hz
    have h := he b
    rw [hz,map_zero,eq_comm,map_eq_zero] at h
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) h
  have hm : M ≤ nonZeroDivisors A := by
    rintro _ ⟨b,hb,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (hne b hb)
  have hd (x : A) (hx : x ∈ nonZeroDivisors A) : ∃ y ∈ M, x ∣ y := by
    have hn := Ideal.under_ne_bot_of_integral_mem (R := B)
      (mem_nonZeroDivisors_iff_ne_zero.mp hx) (Ideal.subset_span (Set.mem_singleton x))
      (Algebra.IsIntegral.isIntegral x)
    obtain ⟨b,hb,hb'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨_,⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr hb',rfl⟩,Ideal.mem_span_singleton.mp hb⟩
  have : IsLocalization M F :=
    (IsLocalization.iff_of_le_of_exists_dvd M (S := F) _ hm hd).mpr inferInstance
  exact Module.Finite.of_isLocalization B A (nonZeroDivisors B)

def lattice (B A : Type u) [CommRing B] [CommRing A] [Algebra B E] [Algebra A F]
    (φ : F →ₗ[E] E) : Submodule A F where
  carrier := {x | ∀ a : A, IsLocalization.IsInteger B (φ (x * algebraMap A F a))}
  zero_mem' := fun a => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy a
    rw [add_mul,map_add]
    exact IsLocalization.isInteger_add (hx a) (hy a)
  smul_mem' := by
    intro a x hx b
    rw [Algebra.smul_def,mul_comm (algebraMap A F a),mul_assoc,← map_mul]
    exact hx _

include he in
omit [IsDomain A] [IsFractionRing A F] in
theorem lattice_nonzero (φ : F →ₗ[E] E) : ∃ z ∈ lattice B A φ, z ≠ 0 := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := B) (M := A)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors B) (fun i => φ (algebraMap A F (g i)))
  let t := algebraMap B E s.val
  have ht : t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.property
  refine ⟨algebraMap E F t,?_,(map_ne_zero _).mpr ht⟩
  intro x
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have hx : x ∈ Submodule.span B (Set.range g) := by rw [hg];trivial
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    simpa only [Algebra.smul_def] using hs i
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    rw [map_add,map_add,mul_add]
    exact IsLocalization.isInteger_add hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def r,map_mul,he,← Algebra.smul_def (algebraMap B E r),
      map_smul,smul_eq_mul,mul_left_comm]
    exact IsLocalization.isInteger_mul (show IsLocalization.IsInteger B (algebraMap B E r)
      from ⟨r,rfl⟩) hx

include he in
omit [IsDomain B] [Module.Finite B A] [IsFractionRing B E] in
theorem lattice_bounded [Module.Finite E F] {φ : F →ₗ[E] E} (hφ : φ 1 ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ z ∈ lattice B A φ, IsLocalization.IsInteger A (algebraMap A F a * z) := by
  let b := Module.finBasis E F
  choose c hc using (fun i => (pairing_bijective hφ).2 (b.coord i))
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) c
  obtain ⟨t,ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (fun i => b i)
  choose u hu using hs
  choose v hv using ht
  refine ⟨t.val*s.val,mem_nonZeroDivisors_iff_ne_zero.mp (t*s).property,fun z hz => ?_⟩
  let d := algebraMap A F s.val * z
  have h (i) : IsLocalization.IsInteger B (b.coord i d) := by
    rw [← hc]
    change IsLocalization.IsInteger B (φ (c i * d))
    have hcd : c i*d = z*algebraMap A F (u i) := by
      unfold d
      rw [hu,Algebra.smul_def]
      ring
    rw [hcd]
    exact hz _
  choose a ha using h
  refine ⟨∑ i, algebraMap B A (a i) * v i,?_⟩
  rw [map_sum,map_mul,mul_assoc,← show d = algebraMap A F s.val * z from rfl,
    ← b.sum_repr d,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_mul,he,ha,hv,Algebra.smul_def,Algebra.smul_def]
  exact mul_left_comm _ _ _

include he in
theorem lattice_local [UniqueFactorizationMonoid B] [IsNoetherianRing B]
    (φ : F →ₗ[E] E) (v : F)
    (hl : ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ∃ a ∉ Q, a • v ∈ lattice B A φ) :
    v ∈ lattice B A φ := by
  by_cases hv : v = 0
  · rw [hv];exact Submodule.zero_mem _
  let I : Ideal A :=
    { carrier := {a | a • v ∈ lattice B A φ}
      zero_mem' := by simp
      add_mem' := fun hx hy => by rw [Set.mem_ofPred_eq,add_smul];exact Submodule.add_mem _ hx hy
      smul_mem' := fun a x hx => by rw [Set.mem_ofPred_eq,smul_eq_mul,mul_smul];exact Submodule.smul_mem _ _ hx }
  have hI : I ≠ ⊥ := by
    obtain ⟨z,hz,hz'⟩ := lattice_nonzero he φ
    obtain ⟨a,b,hb,heq⟩ := IsFractionRing.div_surjective A (v/z)
    have hb' : algebraMap A F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have he' : b • v = a • z := by
      rw [Algebra.smul_def,Algebra.smul_def,mul_comm]
      exact ((div_eq_div_iff hb' hz').mp heq).symm
    intro e
    have h : b ∈ I := show b • v ∈ lattice B A φ from he'.symm ▸ Submodule.smul_mem _ _ hz
    rw [e,Submodule.mem_bot] at h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) h
  have hQ (Q : Ideal A) (hp : Q.IsPrime) (hq : Q.height = 1) : ¬ I ≤ Q := by
    obtain ⟨a,ha,ha'⟩ := hl _ hp hq
    exact fun h => ha (h (show a ∈ I from ha'))
  intro x
  refine denominator_test I hI hQ _ (fun b hb => ?_)
  have h : algebraMap B A b • v ∈ lattice B A φ := hb
  rw [← smul_eq_mul,← map_smul,Algebra.smul_def,← he,← mul_assoc,← Algebra.smul_def]
  exact h x
end

end
variable {k F : Type u} [Field F] [Field k] {X : Variety k} {U : X.S.Opens}

structure ChartData (U : X.S.Opens) (C : X.F → Prop) : Prop where
  nonzero : ∃ z, C z ∧ z ≠ 0
  bounded : ∃ b : X.F, b ≠ 0 ∧ ∀ z, C z → z ≠ 0 →
    ∀ P : Prime X, P.val ∈ U → -ord P b ≤ ord P z
  detect : ∀ v, v ≠ 0 →
    (∀ P : Prime X, P.val ∈ U → ∃ z, C z ∧ z ≠ 0 ∧ ord P z ≤ ord P v) → C v

private theorem affine_division [Nonempty U] (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (M : Submodule Γ(X.S,U) X.F) (P : Prime X) (hp : P.val ∈ U)
    {z v : X.F} (hz : z ∈ M) (hz' : z ≠ 0) (hv : v ≠ 0) (ho : ord P z ≤ ord P v) :
    ∃ a ∉ (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal, a • v ∈ M := by
  have := primeStalkDVR hx P
  let T := X.S.presheaf.stalk P.val
  let J := (hu.primeIdealOf ⟨P.val,hp⟩).asIdeal
  let : Algebra Γ(X.S,U) T := X.S.presheaf.algebra_section_stalk (⟨P.val,hp⟩ : U)
  have : IsLocalization J.primeCompl T := hu.isLocalization_stalk ⟨P.val,hp⟩
  obtain ⟨t,ht⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := P.val) (v/z)).mpr
    (by rw [Scheme.ord_div _ hv hz'];exact sub_nonneg.mpr ho)
  obtain ⟨⟨b,a⟩,he⟩ := IsLocalization.surj J.primeCompl (show T from t)
  change t * algebraMap Γ(X.S,U) T a.val = algebraMap Γ(X.S,U) T b at he
  have he' := congrArg (algebraMap T X.F) he
  have hg (c) : algebraMap T X.F (algebraMap Γ(X.S,U) T c) = algebraMap Γ(X.S,U) X.F c :=
    X.S.algebraMap_germ_eq_germToFunctionField hp c
  rw [map_mul,ht,hg,hg,mul_comm,← mul_div_assoc,div_eq_iff hz'] at he'
  refine ⟨a.val,a.property,?_⟩
  rw [Algebra.smul_def,he',← Algebra.smul_def]
  exact M.smul_mem b hz

section
variable {E : Type u} [Field E] [Nonempty U] {B : Type u} [CommRing B] [IsDomain B]
  [UniqueFactorizationMonoid B] [IsNoetherianRing B]
  [Algebra B Γ(X.S,U)] [Module.Finite B Γ(X.S,U)] [Algebra E X.F] [Module.Finite E X.F]
  [Algebra B E] [IsFractionRing B E]

theorem lattice_chart (hx : IsNormal X.S) (hu : IsAffineOpen U)
    (he : ∀ b : B, algebraMap Γ(X.S,U) X.F (algebraMap B Γ(X.S,U) b) =
      algebraMap E X.F (algebraMap B E b)) {φ : X.F →ₗ[E] E} (hφ : φ 1 ≠ 0) :
    ChartData U (fun z => z ∈ lattice B Γ(X.S,U) φ) := by
  have : IsFractionRing Γ(X.S,U) X.F := functionField_isFractionRing_of_isAffineOpen _ _ hu
  refine ⟨lattice_nonzero he φ,?_,fun v hv h => ?_⟩
  · obtain ⟨b,hb,hb'⟩ := lattice_bounded he hφ
    let d := algebraMap Γ(X.S,U) X.F b
    have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb
    refine ⟨d,hd,fun z hz hz' P hP => ?_⟩
    obtain ⟨a,ha⟩ := hb' _ hz
    have ha' : a ≠ 0 := fun h => (mul_ne_zero hd hz') (ha.symm.trans (by simp [h]))
    have h := Scheme.ord_algebraMap_section_nonneg (U := U) ⟨P.val,hP⟩ ha'
    change 0 ≤ ord P (algebraMap _ X.F a) at h
    rw [ha,ord,Scheme.ord_mul hd hz'] at h
    exact neg_le_iff_add_nonneg'.mpr h
  · refine lattice_local he φ v fun J hJ hj => ?_
    obtain ⟨x,hx'⟩ := hu.isoSpec.hom.surjective (⟨J,hJ⟩ : PrimeSpectrum Γ(X.S,U))
    have hj' : (hu.primeIdealOf ⟨x.val,x.property⟩).asIdeal = J := congrArg PrimeSpectrum.asIdeal hx'
    have hheight : Order.coheight x.val = 1 := by
      let := X.S.presheaf.algebra_section_stalk (⟨x.val,x.property⟩ : U)
      have := hu.isLocalization_stalk ⟨x.val,x.property⟩
      rw [← hj'] at hj
      apply WithBot.coe_injective (α := ℕ∞)
      rw [← hj,← IsLocalization.AtPrime.ringKrullDim_eq_height _ (X.S.presheaf.stalk x.val)]
      exact (ringKrullDim_stalk_eq_coheight _).symm
    let P : Prime X := ⟨x.val,hheight⟩
    obtain ⟨z,hz,hz',ho⟩ := h P x.property
    rw [← hj']
    exact affine_division hx hu _ P x.property hz hz' hv ho

end

section
variable [Algebra k F] {s : ℕ} {a : Fin (s+2) → F}

theorem field_eq (k : Type u) [Field k] [Algebra k F] (ha : ∀ i, a i ≠ 0) (i : Fin (s+2)) :
    LaurentField k a = IntermediateField.adjoin k (Set.range (coordinate a i)) := by
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨e,rfl⟩
    rw [Laurent_chart ha i]
    exact IntermediateField.prod_mem _ (fun j _ =>
      zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self j)) _)
  · rintro _ ⟨j,rfl⟩
    unfold coordinate
    rw [← Laurent_delta ha]
    exact Laurent_in_field _ _ _

theorem polynomial_le_field (ha : ∀ i, a i ≠ 0) (i : Fin (s+2)) :
    polynomial k a i ≤ (LaurentField k a).toSubalgebra := by
  rw [field_eq k ha i]
  exact IntermediateField.algebra_adjoin_le_adjoin _ _

theorem polynomial_frac (ha : ∀ i, a i ≠ 0) (i : Fin (s+2)) :
    letI : Algebra (polynomial k a i) (LaurentField k a) :=
      (Subalgebra.inclusion (polynomial_le_field (k := k) ha i)).toAlgebra
    IsFractionRing (polynomial k a i) (LaurentField k a) := by
  let : Algebra (polynomial k a i) (LaurentField k a) :=
    (Subalgebra.inclusion (polynomial_le_field (k := k) ha i)).toAlgebra
  have : FaithfulSMul (polynomial k a i) (LaurentField k a) :=
    Subalgebra.inclusion.faithfulSMul (polynomial_le_field (k := k) ha i)
  apply IsFractionRing.of_field
  rintro ⟨x,hx⟩
  rw [field_eq k ha i] at hx
  obtain ⟨u,hu,v,hv,h⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,Subtype.ext h⟩
end

variable {s : ℕ} {M : Divisor X} {W : Rational.Atlas X (s+2)}
  {t : Fin (s+2) → X.F} (ht : ∀ i, BB.Chart M (t i) (W.U i))
  (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)

include ht hx hp in
theorem projection_finite : Module.Finite (LaurentField k t) X.F := by
  let i : Fin (s+2) := 0
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  have := W.live i
  have := functionField_isFractionRing_of_isAffineOpen X.S (W.U i) (W.aff i)
  let B := polynomial k t i
  let A := Γ(X.S,W.U i)
  let E := LaurentField k t
  let : Algebra B E :=
    (Subalgebra.inclusion (polynomial_le_field (k := k) ha i)).toAlgebra
  have : IsFractionRing B E := polynomial_frac ha i
  obtain ⟨e,he,h⟩ := chart_finite W ht hx hp i
  let := e.toAlgebra
  have : Module.Finite B A := he
  exact field_finite (B := B) (A := A) (E := E) h

def Admissible (W : Rational.Atlas X (s+2)) (t : Fin (s+2) → X.F)
    (φ : X.F →ₗ[LaurentField k t] LaurentField k t) (i : Fin (s+2)) (z : X.F) : Prop :=
  ∀ x, IsSection 0 (W.U i) 1 x →
    (φ (z*x)).val / Laurent t (twist i) ∈ polynomial k t i

theorem regular_iff_integer [Nonempty U] (hx : IsNormal X.S) (x : X.F) :
    IsSection 0 U 1 x ↔ IsLocalization.IsInteger Γ(X.S,U) x := by
  constructor
  · rintro (rfl|h)
    · exact IsLocalization.isInteger_zero
    obtain ⟨y,hy,_⟩ := regularInCodimensionOne hx U x (fun P hP => by simpa using h P hP)
    exact ⟨y,hy⟩
  · rintro ⟨y,rfl⟩
    by_cases h : y = 0
    · exact Or.inl (by simp [h])
    exact Or.inr fun P hP => by
      simpa [ord] using Scheme.ord_algebraMap_section_nonneg (U := U) ⟨P.val,hP⟩ h

include ht hx hp in
theorem admissible_chart (hd : topologicalKrullDim X.S = (s+1 : ℕ))
    {φ : X.F →ₗ[LaurentField k t] LaurentField k t} (hφ : φ 1 ≠ 0) (i : Fin (s+2)) :
    ChartData (W.U i) (Admissible W t φ i) := by
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  have := W.live i
  let B := polynomial k t i
  let A := Γ(X.S,W.U i)
  let E := LaurentField k t
  let : Algebra B E :=
    (Subalgebra.inclusion (polynomial_le_field (k := k) ha i)).toAlgebra
  have : IsFractionRing B E := polynomial_frac ha i
  have : Module.Finite E X.F := projection_finite ht hx hp
  let r : MvPolynomial (Fin (s+1)) k ≃ₐ[k] B := (parameters_independent W ht hx hp hd i).aevalEquiv
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _ r.toRingEquiv
  have : UniqueFactorizationMonoid B := r.toMulEquiv.uniqueFactorizationMonoid inferInstance
  obtain ⟨e,he,h⟩ := chart_finite W ht hx hp i
  let := e.toAlgebra
  have : Module.Finite B A := he
  let d : E := ⟨_,Laurent_in_field k t (twist i)⟩
  have hd' : d ≠ 0 := fun hz => Laurent_ne ha _ (congrArg Subtype.val hz)
  let ψ : X.F →ₗ[E] E := d⁻¹ • φ
  have hψ : ψ 1 ≠ 0 := mul_ne_zero (inv_ne_zero hd') hφ
  have hc (x : X.F) :
      IsLocalization.IsInteger B (ψ x) ↔ (φ x).val / Laurent t (twist i) ∈ B := by
    have eq : (ψ x).val = (φ x).val / Laurent t (twist i) := by
      rw [div_eq_inv_mul];rfl
    rw [← eq]
    constructor
    · rintro ⟨b,hb⟩
      rw [← hb]
      exact b.property
    · intro hb
      exact ⟨⟨_,hb⟩,Subtype.ext rfl⟩
  have hm : Admissible W t φ i = (fun z => z ∈ lattice B A ψ) := by
    funext z
    apply propext
    constructor
    · intro hz a
      exact (hc _).mpr (hz _ ((regular_iff_integer hx _).mpr ⟨a,rfl⟩))
    · intro hz x hx'
      obtain ⟨a,rfl⟩ := (regular_iff_integer hx _).mp hx'
      exact (hc _).mp (hz a)
  rw [hm]
  exact lattice_chart (B := B) hx (W.aff i) h hψ

end BCHM.Foundations.Projection
end

/-!
# Gluing orders of a projection functional

On a double intersection, each lattice is obtained by inverting the
coordinate ratio in the corresponding affine lattice. The two minimum
orders at any prime in the intersection therefore agree.
-/

@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace Stacks.HProjective Filter
open scoped Classical
namespace BCHM.Foundations.Projection
attribute [local instance] Variety.scalars
variable {k F : Type u} [Field k] [Field F] [Algebra k F] {s : ℕ}

private theorem polynomial_switch {a : Fin (s+2) → F} (ha : ∀ i, a i ≠ 0)
    (i j : Fin (s+2)) {x : F} (hx : x ∈ polynomial k a i) :
    ∃ m : ℕ, (a i / a j)^m * x ∈ polynomial k a j := by
  let r := a i / a j
  have hr : r ∈ polynomial k a j := ratio_mem_polynomial a j i (ha j)
  change x ∈ Algebra.adjoin k (Set.range (coordinate a i)) at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    refine ⟨1,?_⟩
    rw [pow_one,coordinate,show a i / a j * (a (i.succAbove l) / a i) =
      a (i.succAbove l) / a j by have := ha i;field_simp]
    exact ratio_mem_polynomial _ _ _ (ha j)
  | algebraMap c => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨m+n,?_⟩
    rw [mul_add,pow_add,mul_assoc _ _ x,mul_left_comm _ _ x,mul_assoc _ _ y]
    exact add_mem (mul_mem (pow_mem hr n) hm) (mul_mem (pow_mem hr m) hn)
  | mul x y _ _ hx hy =>
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact mul_mem hm hn

private theorem Laurent_switch {a : Fin (s+2) → F} (ha : ∀ i, a i ≠ 0)
    (i j : Fin (s+2)) (e : balanced (s+2)) (he : ∀ l, l ≠ i → l ≠ j → 0 ≤ e.val l) :
    ∃ m : ℕ, (a i / a j)^m * Laurent a e ∈ polynomial k a j := by
  let m := (- e.val i).toNat
  refine ⟨m,?_⟩
  rw [← Laurent_delta ha,← Laurent_nsmul ha,← Laurent_add ha]
  apply polynomial_monomial ha j
  intro l hl
  change 0 ≤ m • (delta i j).val l + e.val l
  by_cases h : l = i
  · subst l
    simp [delta,hl,m]
    omega
  simpa [delta,Pi.single_apply,hl,h] using he l h hl

variable {X : Variety k} {M : Divisor X} {W : Rational.Atlas X (s+2)}
  {t : Fin (s+2) → X.F} (ht : ∀ i, BB.Chart M (t i) (W.U i))
  (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
  {φ : X.F →ₗ[LaurentField k t] LaurentField k t}

include ht in
private theorem transfer_one (i j : Fin (s+2)) {z : X.F} (hz : Admissible W t φ i z)
    (x : X.F) (hx : IsSection 0 (W.U j) 1 x) :
    ∀ᶠ m : ℕ in atTop,
      (φ (((t i / t j)^m * z)*x)).val / Laurent t (twist j) ∈ polynomial k t j := by
  let v (l : Fin (s+2)) : ℤ := if l = j then 1 else 0
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  let r := t i / t j
  have hv (l) : 0 < v l ↔ l = j := by by_cases h : l = j <;> simp [v,h]
  obtain ⟨u,hu,h⟩ := clear_translate ht i v (by intro l;unfold v;split <;> omega)
    (fun y => by simp [hv]) hx
  let e := twist i - twist j - u
  have he (l) (hi : l ≠ i) (hj : l ≠ j) : 0 ≤ e.val l := by
    change 0 ≤ (twist i).val l - (twist j).val l - u.val l
    rw [twist,twist,weight_ne _ _ hi,weight_ne _ _ hj,hu l hi (by simp [v,hj])]
    norm_num
  let q := (φ (z*(x*Laurent t u))).val / Laurent t (twist i)
  obtain ⟨m,hm⟩ := polynomial_switch ha i j (hz _ h)
  obtain ⟨n,hn⟩ := Laurent_switch (k := k) ha i j e he
  have hq : q * Laurent t e = (φ (z*x)).val / Laurent t (twist j) := by
    unfold q e
    rw [← mul_assoc z,Laurent_mul_linear,Laurent_sub ha,Laurent_sub ha]
    have h₁ := Laurent_ne ha u
    have h₂ := Laurent_ne ha (twist i)
    field_simp
  filter_upwards [eventually_ge_atTop (m+n)] with l hl
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hr : r ∈ polynomial k t j := ratio_mem_polynomial _ _ _ (ha j)
  let b : LaurentField k t := ⟨r,polynomial_le_field ha j hr⟩
  have hφ (l : ℕ) : (φ ((r^l*z)*x)).val = r^l * (φ (z*x)).val := by
    rw [mul_assoc]
    exact congrArg Subtype.val (map_smul φ (b^l) (z*x))
  change (φ ((r^(m+n+a)*z)*x)).val / _ ∈ _
  rw [hφ,mul_div_assoc,← hq,pow_add,pow_add,mul_comm _ (r^a),mul_assoc _ _ (q*_),
    mul_mul_mul_comm (r^m)]
  exact mul_mem (pow_mem hr _) (mul_mem hm hn)

include ht hx hp in
theorem transfer_order (i j : Fin (s+2)) (P : Prime X) (hi : P.val ∈ W.U i) (hj : P.val ∈ W.U j)
    {z : X.F} (hz : Admissible W t φ i z) (hz' : z ≠ 0) :
    ∃ w, Admissible W t φ j w ∧ w ≠ 0 ∧ ord P w = ord P z := by
  have := W.live j
  let A := Γ(X.S,W.U j)
  let B := polynomial k t j
  let g := algebraMap A X.F
  obtain ⟨e,he,h⟩ := chart_finite W ht hx hp j
  let := e.toAlgebra
  have : Module.Finite B A := he
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin (R := B) (M := A)
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  let r := t i / t j
  let d := Laurent t (twist j)
  have hevt (l : Fin n) : ∀ᶠ m : ℕ in atTop,
      (φ (((t i / t j)^m * z)*g (f l))).val / d ∈ B :=
    transfer_one ht i j hz _ ((regular_iff_integer hx _).mpr ⟨f l,rfl⟩)
  obtain ⟨m,hm⟩ := (eventually_all.mpr hevt).exists
  let w := r^m*z
  have hr : r ≠ 0 := div_ne_zero (ha i) (ha j)
  refine ⟨w,?_,mul_ne_zero (pow_ne_zero _ hr) hz',?_⟩
  · intro x hx'
    obtain ⟨a,rfl⟩ := (regular_iff_integer hx _).mp hx'
    clear hx'
    have hmem : a ∈ Submodule.span B (Set.range f) := by rw [hf];trivial
    change (φ (w * g a)).val / d ∈ B
    induction hmem using Submodule.span_induction with
    | mem x h =>
      obtain ⟨l,rfl⟩ := h
      exact hm l
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add,mul_add,map_add,IntermediateField.coe_add,add_div]
      exact add_mem hx hy
    | smul b x _ hx =>
      let c : LaurentField k t := ⟨b.val,polynomial_le_field ha j b.property⟩
      have hφ : (φ (b.val*(w*g x))).val = b.val * (φ (w*g x)).val :=
        congrArg Subtype.val (map_smul φ c (w*g x))
      have hh : g (algebraMap B A b) = b.val := h b
      rw [Algebra.smul_def,map_mul g,hh,mul_left_comm w,hφ,mul_div_assoc]
      exact mul_mem b.property hx
  · have h₁ := chart_order_zero ht i P hi
    have h₂ := chart_order_zero ht j P hj
    unfold divisorOrder ord at h₁ h₂
    have he : Scheme.ord (t i) P.val = Scheme.ord (t j) P.val := by
      exact_mod_cast add_right_cancel (h₁.trans h₂.symm)
    unfold w ord
    rw [Scheme.ord_mul (pow_ne_zero _ hr) hz',Scheme.ord_pow]
    unfold r
    rw [Scheme.ord_div _ (ha i) (ha j),he,sub_self,mul_zero,zero_add]

def Minimum (C : X.F → Prop) (P : Prime X) (m : ℤ) : Prop :=
  (∃ z, C z ∧ z ≠ 0 ∧ ord P z = m) ∧ ∀ z, C z → z ≠ 0 → m ≤ ord P z

theorem ChartData.minimum {U : X.S.Opens} {C : X.F → Prop} (hc : ChartData U C)
    (P : Prime X) (hP : P.val ∈ U) : ∃ m : ℤ, Minimum C P m := by
  obtain ⟨z,hz,hz'⟩ := hc.nonzero
  obtain ⟨b,_,hb⟩ := hc.bounded
  let S (m : ℤ) := ∃ z, C z ∧ z ≠ 0 ∧ ord P z = m
  have hlow : ∃ n : ℤ, ∀ m, S m → n ≤ m := by
    refine ⟨-ord P b,?_⟩
    rintro _ ⟨t,ht,ht',rfl⟩
    exact hb _ ht ht' P hP
  obtain ⟨m,hm,hm'⟩ := Int.exists_least_of_bdd (P := S) hlow ⟨_,z,hz,hz',rfl⟩
  exact ⟨m,hm,fun x hx hx' => hm' _ ⟨x,hx,hx',rfl⟩⟩

include ht hx hp in
theorem simultaneous_minima (hd : topologicalKrullDim X.S = (s+1 : ℕ)) (hφ : φ 1 ≠ 0) :
    ∃ K : Divisor X, IntegralDiv K ∧ ∀ i (P : Prime X), P.val ∈ W.U i →
      ∃ m : ℤ, K P = -(m : ℝ) ∧ Minimum (Admissible W t φ i) P m := by
  have hc := admissible_chart ht hx hp hd hφ
  have hex (P : Prime X) : ∃ m : ℤ, ∀ i, P.val ∈ W.U i → Minimum (Admissible W t φ i) P m := by
    obtain ⟨i,hi⟩ := W.cover P.val
    obtain ⟨m,⟨z,hz,hz',he⟩,hm⟩ := (hc i).minimum P hi
    refine ⟨m,fun j hj => ⟨?_,?_⟩⟩
    · obtain ⟨w,hw,hw',he'⟩ := transfer_order ht hx hp i j P hi hj hz hz'
      exact ⟨w,hw,hw',he'.trans he⟩
    · intro x h h'
      obtain ⟨w,hw,hw',he'⟩ := transfer_order ht hx hp j i P hj hi h h'
      exact (hm _ hw hw').trans_eq he'
  choose m hm using hex
  have hf (i) : {P : Prime X | P.val ∈ W.U i ∧ m P ≠ 0}.Finite := by
    obtain ⟨z,hz,hz'⟩ := (hc i).nonzero
    obtain ⟨b,hb,hb'⟩ := (hc i).bounded
    obtain ⟨Z,hZ,_⟩ := principalExists z hz'
    obtain ⟨B,hB,_⟩ := principalExists b hb
    refine (Z.support.finite_toSet.union B.support.finite_toSet).subset ?_
    rintro P ⟨hi,hP⟩
    by_contra h
    have h₁ : ord P z = 0 := by
      have h₁ : Z P = 0 := Finsupp.notMem_support_iff.mp (fun h₁ => h (.inl h₁))
      rw [hZ.2] at h₁
      exact_mod_cast h₁
    have h₂ : ord P b = 0 := by
      have h₂ : B P = 0 := Finsupp.notMem_support_iff.mp (fun h₂ => h (.inr h₂))
      rw [hB.2] at h₂
      exact_mod_cast h₂
    obtain ⟨⟨w,hw,hw',he⟩,hw''⟩ := hm P i hi
    have hl := hb' _ hw hw' P hi
    have hu := hw'' _ hz hz'
    omega
  let f (P : Prime X) : ℝ := -(m P : ℝ)
  have hf' : (Function.support f).Finite := by
    refine (Set.finite_iUnion hf).subset fun P hP => ?_
    obtain ⟨i,hi⟩ := W.cover P.val
    exact Set.mem_iUnion.mpr ⟨i,hi,fun h => hP (by simp [f,h])⟩
  let K : Divisor X := Finsupp.ofSupportFinite f hf'
  exact ⟨K,fun P => ⟨-m P,by rw [Int.cast_neg];rfl⟩,fun i P hi => ⟨_,rfl,hm P i hi⟩⟩

variable {D K : Divisor X}

include ht hx hp in
theorem compatible_iff (hd : topologicalKrullDim X.S = (s+1 : ℕ))
    (hφ : φ 1 ≠ 0) (hc : Cartier D) (hK : ∀ i (P : Prime X), P.val ∈ W.U i →
      ∃ m : ℤ, K P = -(m : ℝ) ∧ Minimum (Admissible W t φ i) P m) (c : X.F) :
    Compatible W t D (pairing φ c) ↔ IsSection (K-D) ⊤ 1 c := by
  by_cases h0 : c = 0
  · subst c
    exact iff_of_true (fun i x _ => by simp) (Or.inl rfl)
  rw [unroundedSectionTest _ _ _ _ h0]
  constructor
  · intro h P _
    obtain ⟨i,hi⟩ := W.cover P.val
    obtain ⟨m,he,hm⟩ := hK i P hi
    obtain ⟨f,hf,hf',V,hV,hg⟩ := Session1.chart_section hx hc (W.aff i) hi
    have hs : IsSection D (W.U i) 1 f :=
      (unroundedSectionTest _ _ _ _ hf').mpr (fun P hP => by simpa using hf P hP)
    have had : Admissible W t φ i (c*f) := by
      intro x hx'
      rw [mul_assoc]
      exact h i _ (by simpa only [add_zero] using Rational.section_mul D 0 hs hx')
    have hle := hm.2 _ had (mul_ne_zero h0 hf')
    rw [ord,Scheme.ord_mul h0 hf'] at hle
    have hle' : (m : ℝ) ≤ (ord P c : ℝ) + ord P f := by exact_mod_cast hle
    have he' : (ord P f : ℝ) + D P = 0 := by simpa using hg P hV
    rw [Finsupp.sub_apply,he,Nat.cast_one,one_mul]
    linarith
  · intro h i x hx'
    by_cases hz : x = 0
    · simp [hz]
    have hs : Admissible W t φ i (c*x) := by
      refine (admissible_chart ht hx hp hd hφ i).detect _ (mul_ne_zero h0 hz) fun P hP => ?_
      obtain ⟨m,he,⟨z,hz₁,hz₂,he'⟩,_⟩ := hK i P hP
      have h₁ := h P trivial
      have h₂ := (unroundedSectionTest _ _ _ _ hz).mp hx' P hP
      rw [Finsupp.sub_apply,he,Nat.cast_one,one_mul] at h₁
      rw [Nat.cast_one,one_mul] at h₂
      refine ⟨z,hz₁,hz₂,?_⟩
      rw [he',ord,Scheme.ord_mul h0 hz]
      exact_mod_cast (show (m : ℝ) ≤ (ord P c : ℝ) + ord P x by linarith)
    have he := hs 1 (Or.inr (fun _ _ => by simp [ord]))
    rw [mul_one] at he
    exact he

include ht hx hp in
theorem canonical_dimension (hd : topologicalKrullDim X.S = (s+1 : ℕ))
    (hφ : φ 1 ≠ 0) (hK : ∀ i (P : Prime X), P.val ∈ W.U i →
      ∃ m : ℤ, K P = -(m : ℝ) ∧ Minimum (Admissible W t φ i) P m)
    (hc : Cartier D) : hZero (K-D) = Rational.dimension hx D (s+1) := by
  have ha : ∀ i, t i ≠ 0 := fun i => (ht i).1
  have : Module.Finite (LaurentField k t) X.F := projection_finite ht hx hp
  obtain ⟨L,hL⟩ := constant_coefficient (Laurent_independent ha 0
    (parameters_independent W ht hx hp hd 0))
  obtain ⟨w,hi,hs⟩ := dual_test ht hL hx hp hc
  let V := BB.sectionSpace hx (K-D)
  let n := Rational.dimension hx D (s+1)
  let l := evaluate L φ
  let f : V →ₗ[k] (Fin n → k) :=
    { toFun := fun v i => l (v.val * w i)
      map_add' := by
        intro x y;funext i
        change l ((x.val+y.val)*w i) = _
        rw [add_mul,map_add];rfl
      map_smul' := by
        intro c x;funext i
        change l ((c • x.val)*w i) = _
        rw [smul_mul_assoc,map_smul];rfl }
  have hiff := compatible_iff ht hx hp hd hφ hc hK
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx'
    have hzero := hi (pairing φ x.val) ((hiff _).mpr x.property) (fun i => congrFun hx' i)
    exact Subtype.ext ((pairing_bijective hφ).1 (hzero.trans (map_zero _).symm))
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨ψ,hψ,hv⟩ := hs v
    obtain ⟨x,rfl⟩ := (pairing_bijective hφ).2 ψ
    exact ⟨⟨x,(hiff _).mp hψ⟩,funext hv⟩
  have he : Submodule.span k {t : X.F | IsSection (K-D) ⊤ 1 t} = V := Submodule.span_eq V
  rw [hZero,he,(LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem canonical_exists (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (s : ℕ) (hd : topologicalKrullDim X.S = (s+1 : ℕ)) :
    ∃ K : Divisor X, IntegralDiv K ∧ ∀ D : Divisor X, Cartier D →
      hZero (K-D) = Rational.dimension hx D (s+1) := by
  obtain ⟨M,_,W,t,ht⟩ := projective_parameters hx hp (s+1) hd
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero
    (LaurentField k t) (one_ne_zero (α := X.F))
  obtain ⟨K,hint,hK⟩ := simultaneous_minima ht hx hp hd hφ
  exact ⟨K,hint,fun _ hc => canonical_dimension ht hx hp hd hφ hK hc⟩

end BCHM.Foundations.Projection
end
