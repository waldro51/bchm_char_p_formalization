module

public import BCHM.Types.Valuations
public import BCHM.Divisors
public import BCHM.Session3.ValBases
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Proof steps for valuation limits, discrete orders and transverse extension (§15) -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs

variable {k : Type u} [Field k] {X W Y : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

/-! Elementary nonarchimedean estimates, taking care of the unused value at zero. -/
namespace Weight
omit alg

variable {v : X.F → ℝ}

lemma one (h : Weight X v) : v 1 = 0 := by
  have H := h.2.2.1 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at H
  exact (add_left_cancel (H.symm.trans (add_zero _).symm))

lemma neg (h : Weight X v) (a : X.F) : v (-a) = v a := by
  by_cases ha : a = 0
  · simp [ha]
  have H := h.2.2.1 (-a) (-a) (neg_ne_zero.mpr ha) (neg_ne_zero.mpr ha)
  rw [neg_mul_neg, h.2.2.1 _ _ ha ha] at H
  linarith

lemma pow (h : Weight X v) (a : X.F) (ha : a ≠ 0) (n : ℕ) : v (a^n) = n * v a := by
  induction n with
  | zero => simp [h.one]
  | succ n ih =>
    rw [pow_succ, h.2.2.1 _ _ (pow_ne_zero _ ha) ha, ih, Nat.cast_succ, add_mul, one_mul]

lemma add_low (h : Weight X v) {a b : X.F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hl : v a < v b) : a + b ≠ 0 ∧ v (a + b) = v a := by
  have hn : a + b ≠ 0 := fun he => hl.ne ((congrArg v (eq_neg_of_add_eq_zero_left he)).trans (h.neg _))
  refine ⟨hn, le_antisymm ?_ ((min_eq_left hl.le) ▸ h.2.2.2 _ _ ha hb hn : v a ≤ v (a+b))⟩
  have H := h.2.2.2 (a+b) (-b) hn (neg_ne_zero.mpr hb) (by simpa using ha)
  rw [add_neg_cancel_right, h.neg] at H
  exact (min_le_iff.mp H).resolve_right hl.not_ge

lemma term_of_sum {ι : Type*} (h : Weight X v) (s : Finset ι) (f : ι → X.F)
    (hne : ∑ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, f i ≠ 0 ∧ v (f i) ≤ v (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    by_cases h₁ : f a = 0
    · rw [h₁, zero_add] at hne ⊢
      obtain ⟨i, hi, he⟩ := ih hne
      exact ⟨i, Finset.mem_insert_of_mem hi, he⟩
    by_cases h₂ : ∑ i ∈ s, f i = 0
    · exact ⟨a, Finset.mem_insert_self .., h₁, by rw [h₂, add_zero]⟩
    rcases min_le_iff.mp (h.2.2.2 _ _ h₁ h₂ hne) with hl | hl
    · exact ⟨a, Finset.mem_insert_self .., h₁, hl⟩
    · obtain ⟨i, hi, he, hv⟩ := ih h₂
      exact ⟨i, Finset.mem_insert_of_mem hi, he, hv.trans hl⟩

lemma sum_unique {ι : Type*} (h : Weight X v) (s : Finset ι) (f : ι → X.F)
    (i : ι) (hi : i ∈ s) (he : f i ≠ 0)
    (hl : ∀ j ∈ s, j ≠ i → f j ≠ 0 → v (f i) < v (f j)) :
    ∑ j ∈ s, f j ≠ 0 ∧ v (∑ j ∈ s, f j) = v (f i) := by
  rw [← Finset.add_sum_erase s f hi]
  by_cases hn : ∑ j ∈ s.erase i, f j = 0
  · simp [hn, he]
  obtain ⟨j, hj, hj', hj''⟩ := h.term_of_sum _ _ hn
  obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
  exact h.add_low he hn ((hl j hjs hji hj').trans_le hj'')

end Weight

/- The sharp order bound and its converse are in BCHM.Valuations. -/

/- The proof of discrepancyClosed is in BCHM.Valuations. -/

/- The proof of monomialOrder is in BCHM.Valuations. -/

/- The proof of divisorialProjection is in BCHM.Valuations. -/

/-- The residue map of the valuation ring, with its maximal ideal given
both by positive values and by one uniformizer. -/
structure DiscreteRing (X : Variety k) (v : X.F → ℝ) where
  V : Subring X.F
  mem : ∀ f, f ∈ V ↔ 0 ≤ v f
  κ : Type u
  [field : Field κ]
  res : V →+* κ
  surj : Function.Surjective res
  kernel : ∀ t : V, res t = 0 ↔ t = 0 ∨ 0 < v t
  t : V
  positive : 0 < v t
  principal : ∀ x : V, res x = 0 ↔ t ∣ x

attribute [instance] DiscreteRing.field

/- The scaledProjection proof is in BCHM.Valuations, following projectionBound. -/

def PowerBasisSize {K : Type u} [Field K] (p N : ℕ) : Prop :=
  ∃ b : Fin N → K, ∀ f : K, ∃! c : Fin N → K, f = ∑ i, b i * (c i)^p

/- The proof of residueRank is in BCHM.Valuations. -/

include alg ch in
-- @supports val:smoothDvr
-- @proof val:residueTranscendence | 7176 | hard
/-- A residue field of p-degree p to the r contains r elements
algebraically independent over the perfect ground field. -/
theorem residueTranscendence (hp : p.Prime) (K : Type u) [Field K] [Algebra k K]
    (r : ℕ) (h : PowerBasisSize (K := K) p (p^r)) :
    ∃ t : Fin r → K, AlgebraicIndependent k t := by
  obtain ⟨b,hb⟩ := h
  exact independent_residues hp r b hb

/- The proof of heightOneCentre is in BCHM.Valuations. -/

/-! ## Étale charts and the leading coefficient -/

def InducedField (f : Y.S ⟶ X.S) (a : X.F →+* Y.F) : Prop :=
  Y.S.fromSpecStalk (genericPoint Y.S) ≫ f =
    Spec.map (CommRingCat.ofHom a) ≫ X.S.fromSpecStalk (genericPoint X.S)

variable {J : Prime X}

/-- An étale neighbourhood retracting to the divisor. -/
structure Tube (U : PrimeChart J) where
  M : Variety k
  regular : Regular M
  φ : M.S ⟶ X.S
  overK : φ ≫ X.toSpec = M.toSpec
  etale : Etale φ
  π : M.S ⟶ U.S.S
  smooth : Smooth π
  base : π ≫ U.S.toSpec = M.toSpec
  j : U.S.S ⟶ M.S
  sectionMap : j ≫ π = 𝟙 U.S.S
  lifts : j ≫ φ = U.i
  image : Set.range j = φ ⁻¹' J.locus
  a : X.F →+* M.F
  b : U.S.F →+* M.F
  fa : InducedField φ a
  fb : InducedField π b

/- The proof of localTube is in BCHM.Session3.ValGeometry. -/

/- The proof of liftTube is in BCHM.Session3.ValEtale. -/

/- The proof of residualBound is in BCHM.Session3.ValEtale. -/

/- The proof of leadingOrder is in BCHM.Session3.ValResidual. -/


/-! ## Normal coordinates, power series and uniform extension -/

def CostSet {F : Type u} [Field F] (μ : F → ℝ) (s : ℝ)
    (a : LaurentSeries F) : Set ℝ :=
  {d | ∃ i : ℤ, a.coeff i ≠ 0 ∧ d = (i : ℝ) + s * μ (a.coeff i)}

def Growing {F : Type u} [Field F] (μ : F → ℝ) (s : ℝ) (a : LaurentSeries F) : Prop :=
  ∀ C : ℝ, ∀ᶠ i : ℤ in atTop, a.coeff i ≠ 0 → C < (i : ℝ) + s * μ (a.coeff i)

private lemma least_cost {F : Type u} [Field F]
    (μ : F → ℝ) (s : ℝ) (a : LaurentSeries F) (ha : a ≠ 0)
    (hg : Growing μ s a) :
    ∃ i : ℤ, a.coeff i ≠ 0 ∧ IsLeast (CostSet μ s a) ((i:ℝ) + s * μ (a.coeff i)) ∧
      ∀ j, a.coeff j ≠ 0 → (j:ℝ) + s * μ (a.coeff j) = (i:ℝ) + s * μ (a.coeff i) → i ≤ j := by
  let c := fun i : ℤ => (i:ℝ) + s * μ (a.coeff i)
  have hn : a.coeff a.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp ha
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg (c a.order))
  have h0 : a.order ≤ N := le_of_not_ge fun h => (lt_irrefl _ (hN _ h hn))
  let S := (Finset.Icc a.order N).filter (fun i => a.coeff i ≠ 0)
  have hmem : a.order ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h0⟩, hn⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S c ⟨_, hmem⟩
  let T := S.filter (fun i => c i = c k)
  obtain ⟨i, hi, hleast⟩ := Finset.exists_min_image T id
    ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
  obtain ⟨his, hci⟩ := Finset.mem_filter.mp hi
  have hi' := (Finset.mem_filter.mp his).2
  have hsmall : c i ≤ c a.order := hci.trans_le (hmin _ hmem)
  have hS : ∀ j, a.coeff j ≠ 0 → c j ≤ c i → j ∈ S := by
    intro j hj hj'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨HahnSeries.order_le_of_coeff_ne_zero hj, ?_⟩, hj⟩
    exact le_of_not_ge fun h => (hN _ h hj).not_ge (hj'.trans hsmall)
  refine ⟨i, hi', ⟨⟨i, hi', rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    by_cases hl : c j ≤ c i
    · exact hci.trans_le (hmin _ (hS j hj hl))
    · exact le_of_not_ge hl
  · intro j hj he
    exact hleast j (Finset.mem_filter.mpr ⟨hS j hj he.le, he.trans hci⟩)

-- @supports val:series-A val:uniformExtension
-- @proof val:series | 7361 | hard
/-- The least exponent attaining the minimum weight prevents cancellation
in a product of Laurent series whose nonzero term weights tend to infinity. -/
theorem weightedProduct (μ : Y.F → ℝ) (h : Weight Y μ) (s : ℝ) (hs : 0 < s)
    (a b : LaurentSeries Y.F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hga : Growing μ s a) (hgb : Growing μ s b) :
    ∃ u v, IsLeast (CostSet μ s a) u ∧ IsLeast (CostSet μ s b) v ∧
      IsLeast (CostSet μ s (a*b)) (u+v) := by
  obtain ⟨i, hi, hui, hmi⟩ := least_cost μ s a ha hga
  obtain ⟨j, hj, hvj, hmj⟩ := least_cost μ s b hb hgb
  let f := fun t : ℤ × ℤ => a.coeff t.1 * b.coeff t.2
  let S := fun n : ℤ => Finset.antidiagonal a.isPWO_support b.isPWO_support n
  have low : ∀ n t, t ∈ S n →
      ((i:ℝ) + s*μ (a.coeff i)) + ((j:ℝ) + s*μ (b.coeff j)) ≤
        (n:ℝ) + s * μ (f t) := by
    rintro n ⟨u,v⟩ ht
    obtain ⟨hu,hv,rfl⟩ := Finset.mem_antidiagonal.mp ht
    have hi' := hui.2 (show _ ∈ CostSet μ s a from ⟨u,hu,rfl⟩)
    have hj' := hvj.2 (show _ ∈ CostSet μ s b from ⟨v,hv,rfl⟩)
    change _ ≤ ((u+v:ℤ):ℝ) + s * μ (a.coeff u * b.coeff v)
    rw [Int.cast_add, h.2.2.1 _ _ hu hv, mul_add]
    linarith
  refine ⟨_, _, hui, hvj, ⟨i+j, ?_⟩, ?_⟩
  · have hmem : (i,j) ∈ S (i+j) := Finset.mem_antidiagonal.mpr ⟨hi,hj,rfl⟩
    have H : ∀ t ∈ S (i+j), t ≠ (i,j) → f t ≠ 0 → μ (f (i,j)) < μ (f t) := by
      rintro ⟨u,v⟩ ht hn _
      obtain ⟨hu,hv,he⟩ := Finset.mem_antidiagonal.mp ht
      change u + v = i + j at he
      change μ (a.coeff i * b.coeff j) < μ (a.coeff u * b.coeff v)
      rw [h.2.2.1 _ _ hi hj, h.2.2.1 _ _ hu hv]
      by_contra! hle
      have hi' := hui.2 (show _ ∈ CostSet μ s a from ⟨u,hu,rfl⟩)
      have hj' := hvj.2 (show _ ∈ CostSet μ s b from ⟨v,hv,rfl⟩)
      have he' := congrArg (Int.cast (R := ℝ)) he
      rw [Int.cast_add, Int.cast_add] at he'
      have hm := mul_le_mul_of_nonneg_left hle hs.le
      rw [mul_add, mul_add] at hm
      have hu' := hmi u hu (by linarith)
      have hv' := hmj v hv (by linarith)
      exact hn (Prod.ext (show u = i by omega) (show v = j by omega))
    obtain ⟨hne,hval⟩ := h.sum_unique _ f _ hmem (mul_ne_zero hi hj) H
    rw [HahnSeries.coeff_mul]
    refine ⟨hne, ?_⟩
    change _ = ((i + j : ℤ) : ℝ) + s * μ (∑ t ∈ S (i+j), f t)
    rw [hval, Int.cast_add]
    simp only [f, h.2.2.1 _ _ hi hj]
    ring
  · rintro _ ⟨n, hne, rfl⟩
    rw [HahnSeries.coeff_mul] at hne ⊢
    obtain ⟨t, ht, _, hle⟩ := h.term_of_sum (S n) f hne
    exact (low n t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left hle hs.le) _)

/-- A Laurent expansion at the prime with regular coefficients at ξ.
Finite jets in the parameter are all realized in the local ring. -/
structure Expansion (U : PrimeChart J) (ξ : U.S.S) where
  e : X.F →+* LaurentSeries U.S.F
  parameter : ∀ i : ℤ, (e U.t).coeff i = if i = 1 then 1 else 0
  terms : ∀ f : X.F, f ≠ 0 →
    (∀ i : ℤ, i < ord J f → (e f).coeff i = 0) ∧ Leading U f ((e f).coeff (ord J f))
  regular : ∀ a : X.S.presheaf.stalk (U.i ξ), ∀ i : ℕ,
    (e (germ X _ a)).coeff i ∈ Set.range (germ U.S ξ)
  jets : ∀ (m : ℕ) (b : Fin m → U.S.S.presheaf.stalk ξ),
    ∃ a : X.S.presheaf.stalk (U.i ξ), ∀ i, (e (germ X _ a)).coeff i.val = germ U.S ξ (b i)

/-- The separating coordinates other than the parameter have constant
expansions. Together with the parameter they give all p-basis monomials. -/
def Adapted {U : PrimeChart J} {ξ : U.S.S} (A : Expansion U ξ) (p : ℕ) : Prop :=
  ∃ (r : ℕ) (y : Fin r → X.F) (z : Fin r → U.S.F),
    (∀ i, z i ∈ Set.range (germ U.S ξ) ∧
      ∀ j : ℤ, (A.e (y i)).coeff j = if j = 0 then z i else 0) ∧
    (∀ f : U.S.F, ∃! c : (Fin r → Fin p) → U.S.F,
      f = ∑ a, (∏ i, (z i)^(a i).val) * c a ^ p) ∧
    (∀ f : X.F, ∃! c : Fin p × (Fin r → Fin p) → X.F,
      f = ∑ a, U.t^a.1.val * (∏ i, (y i)^(a.2 i).val) * c a ^ p)

/- The proof of adaptedExpansion is in BCHM.Session3.ValGeometry. -/

def Measures {U : PrimeChart J} {ξ : U.S.S} (A : Expansion U ξ)
    (μ : U.S.F → ℝ) (s : ℝ) (w : X.F → ℝ) : Prop :=
  Weight X w ∧ ∀ a : X.S.presheaf.stalk (U.i ξ), a ≠ 0 →
    IsLeast (CostSet μ s (A.e (germ X _ a))) (w (germ X _ a))

/- The proof of divisorialSeries is in BCHM.Valuations. -/

private lemma growing_of_nonneg {F : Type u} [Field F] (a : LaurentSeries F)
    (μ : F → ℝ) (s : ℝ) (hs : 0 < s) (h : ∀ i, 0 ≤ μ (a.coeff i)) : Growing μ s a := by
  intro C
  filter_upwards [(tendsto_intCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop C)]
    with i hi _
  exact hi.trans_le (le_add_of_nonneg_right (mul_nonneg hs.le (h i)))

-- @supports val:series-A
-- @proof val:truncation | 7402 | standard
/-- For a fixed series with nonnegative coefficient values a single
finite truncation computes the minimum, even after sufficiently small
pointwise perturbations through such valuations. -/
theorem truncateWeights (a : LaurentSeries Y.F) (ha : a ≠ 0) (s : ℝ) (hs : 0 < s)
    (μ : Y.F → ℝ) (hm : ∀ i, 0 ≤ μ (a.coeff i)) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℤ, ∀ ν : Y.F → ℝ, (∀ i, 0 ≤ ν (a.coeff i)) →
      (∀ i ≤ N, |μ (a.coeff i) - ν (a.coeff i)| < ε/s) →
      |sInf (CostSet μ s a) - sInf (CostSet ν s a)| < ε ∧
        ∃ j ≤ N, a.coeff j ≠ 0 ∧ sInf (CostSet ν s a) = (j:ℝ) + s*ν (a.coeff j) := by
  obtain ⟨i, hi, hmin, _⟩ := least_cost μ s a ha (growing_of_nonneg a μ s hs hm)
  obtain ⟨N, hN⟩ := exists_int_gt ((i:ℝ) + s * μ (a.coeff i) + ε)
  have hiN : i ≤ N := Int.cast_le (R := ℝ) |>.mp (by linarith [mul_nonneg hs.le (hm i)])
  refine ⟨N, ?_⟩
  intro ν hn hclose
  obtain ⟨j, hj, hjmin, _⟩ := least_cost ν s a ha (growing_of_nonneg a ν s hs hn)
  have bound : ∀ r ≤ N, -ε < s * μ (a.coeff r) - s * ν (a.coeff r) ∧
      s * μ (a.coeff r) - s * ν (a.coeff r) < ε := by
    intro r hr
    have hl := (lt_div_iff₀ hs).mp (hclose r hr)
    rw [mul_comm, ← abs_of_pos hs, ← abs_mul, mul_sub] at hl
    exact abs_lt.mp hl
  have hhi := (bound i hiN).1
  have hji := hjmin.2 (show (i:ℝ) + s * ν (a.coeff i) ∈ CostSet ν s a from ⟨i,hi,rfl⟩)
  have hijn := hmin.2 (show (j:ℝ) + s * μ (a.coeff j) ∈ CostSet μ s a from ⟨j,hj,rfl⟩)
  have hjN : j ≤ N := Int.cast_le (R := ℝ) |>.mp (by linarith [mul_nonneg hs.le (hn j)])
  rw [hmin.csInf_eq, hjmin.csInf_eq]
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith [(bound j hjN).2]⟩, j, hjN, hj, rfl⟩

section LeadingTerm

omit alg
variable {U : PrimeChart J} {ξ : U.S.S} {μ : U.S.F → ℝ}

lemma Leading.unique {f : X.F} {r r' : U.S.F}
    (h : Leading U f r) (h' : Leading U f r') : r = r' := by
  obtain ⟨a, ha, rfl⟩ := h.2.2
  obtain ⟨b, hb, rfl⟩ := h'.2.2
  rw [IsFractionRing.injective _ _ (ha.trans hb.symm)]

lemma Expansion.order_eq (A : Expansion U ξ) {f : X.F} (hf : f ≠ 0) :
    (A.e f).order = ord J f := by
  obtain ⟨hl, hr⟩ := A.terms f hf
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hr.2.1) ?_
  exact le_of_not_gt fun ht =>
    ((map_ne_zero A.e).mpr hf) (HahnSeries.coeff_order_eq_zero.mp (hl _ ht))

lemma Expansion.coeff_eq (A : Expansion U ξ) {f : X.F} {r : U.S.F}
    (hr : Leading U f r) : (A.e f).leadingCoeff = r := by
  rw [HahnSeries.leadingCoeff_eq, A.order_eq hr.1]
  exact (A.terms _ hr.1).2.unique hr

lemma PrimeChart.nonneg {ξ : U.S.S} (a : X.S.presheaf.stalk (U.i ξ)) :
    0 ≤ ord J (germ X _ a) := by
  have hx : U.i ξ ∈ J.locus := ((show U.i ξ ∈ J.locus ∩ (U.V : Set X.S) by
    rw [← U.image]; exact Set.mem_range_self ξ)).1
  have hsp : J.val ⤳ U.i ξ := specializes_iff_mem_closure.mpr hx
  obtain ⟨V, hv, t, rfl⟩ := X.S.presheaf.exists_germ_eq a
  have : Nonempty V := ⟨_, hv⟩
  by_cases ht : t = 0
  · simp [ht, germ, ord]
  unfold ord germ
  rw [X.S.algebraMap_germ_eq_germToFunctionField hv]
  exact Scheme.ord_algebraMap_section_nonneg (X := X.S)
    (U := V) ⟨J.val, hsp.mem_open V.isOpen hv⟩ ht

lemma Expansion.coeff_nonneg (A : Expansion U ξ)
    (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (a : X.S.presheaf.stalk (U.i ξ)) (i : ℤ) :
    0 ≤ μ ((A.e (germ X _ a)).coeff i) := by
  by_cases ha : a = 0
  · simp [ha, hv.1]
  by_cases hi : i < 0
  · have hh := (A.terms _ (Scheme.algebraMap_functionField_ne_zero ha)).1 i
      (hi.trans_le (PrimeChart.nonneg (U := U) (ξ := ξ) a))
    rw [hh, hv.1]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨u, hu⟩ := A.regular a n
  rw [← hu]
  by_cases hu0 : u = 0
  · simp [hu0, hv.1]
  exact (hc u hu0).1

lemma germ_fraction (x : X.S) (f : X.F) (hf : f ≠ 0) :
    ∃ a b : X.S.presheaf.stalk x, a ≠ 0 ∧ b ≠ 0 ∧ f * germ X x b = germ X x a := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (X.S.presheaf.stalk x) f
  have hb' := nonZeroDivisors.ne_zero hb
  have he' := (div_eq_iff (Scheme.algebraMap_functionField_ne_zero hb')).mp he
  exact ⟨a,b,fun ha => mul_ne_zero hf (Scheme.algebraMap_functionField_ne_zero hb')
    (he'.symm.trans (by simp [ha])), hb', he'.symm⟩

private lemma fixedGerm (A : Expansion U ξ)
    (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (a : X.S.presheaf.stalk (U.i ξ)) (h : a ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε → ∀ w, Measures A μ s w →
      w (germ X _ a) = (ord J (germ X _ a) : ℝ) + s * μ (A.e (germ X _ a)).leadingCoeff := by
  have ha := Scheme.algebraMap_functionField_ne_zero h
  let n := ord J (germ X _ a)
  let c := fun i => μ ((A.e (germ X _ a)).coeff i)
  have hnon : ∀ i, 0 ≤ c i := A.coeff_nonneg hv hc a
  have hpos : 0 < c n + 1 := add_pos_of_nonneg_of_pos (hnon _) one_pos
  refine ⟨1 / (c n + 1), one_div_pos.mpr hpos, ?_⟩
  intro s hs hs' w hw
  rw [HahnSeries.leadingCoeff_eq, A.order_eq ha]
  obtain ⟨hl, hr⟩ := A.terms _ ha
  refine (hw.2 a h).unique ⟨⟨n,hr.2.1,rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  change (n:ℝ) + s * c n ≤ (i:ℝ) + s * c i
  have hni : n ≤ i := le_of_not_gt fun hlt => hi (hl i hlt)
  rcases hni.eq_or_lt with he | ht
  · rw [he]
  have hgap : (n:ℝ) + 1 ≤ (i:ℝ) := by exact_mod_cast (show n + 1 ≤ i by omega)
  linarith [(lt_div_iff₀ hpos).mp hs', mul_nonneg hs.le (hnon i)]

end LeadingTerm

include alg ch in
-- @supports val:series-A val:perturb val:generic
-- @proof val:fixed | 7375 | hard
/-- For each fixed numerator and denominator the leading term controls
the series valuation at every sufficiently small positive weight. -/
theorem fixedTerm (hp : p.Prime) (hx : Regular X)
    {U : PrimeChart J} {ξ : U.S.S} (A : Expansion U ξ) (ha : Adapted A p)
    (μ : U.S.F → ℝ) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (f : X.F) (r : U.S.F) (hr : Leading U f r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε →
      ∀ w, Measures A μ s w → w f = (ord J f : ℝ) + s * μ r := by
  obtain ⟨a,b,ha',hb,he⟩ := germ_fraction (U.i ξ) f hr.1
  obtain ⟨ε, he₁, h₁⟩ := fixedGerm A hv hc a ha'
  obtain ⟨δ, he₂, h₂⟩ := fixedGerm A hv hc b hb
  refine ⟨min ε δ, lt_min he₁ he₂, ?_⟩
  intro s hs hsmall w hw
  have hb' : germ X _ b ≠ 0 := Scheme.algebraMap_functionField_ne_zero hb
  have hh := h₁ s hs (lt_min_iff.mp hsmall).1 w hw
  rw [← he, hw.1.2.2.1 _ _ hr.1 hb', map_mul, HahnSeries.leadingCoeff_mul,
    A.coeff_eq hr, hv.2.2.1 _ _ hr.2.1 (HahnSeries.leadingCoeff_ne_zero.mpr
      ((map_ne_zero A.e).mpr hb'))] at hh
  have hord : ord J (f * germ X _ b) = ord J f + ord J (germ X _ b) :=
    Scheme.ord_mul hr.1 hb'
  rw [hord, Int.cast_add] at hh
  linarith [h₂ s hs (lt_min_iff.mp hsmall).2 w hw]

def InitialBound (U : PrimeChart J) (μ : U.S.F → ℝ) (C : Set X.F) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ C, ∀ r, Leading U f r → -B * (ord J f : ℝ) ≤ μ r

def Decay {U : PrimeChart J} {ξ : U.S.S} (A : Expansion U ξ)
    (μ : U.S.F → ℝ) (C : Set X.F) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ C, ∀ r : ℤ, 0 < r → (A.e f).coeff r ≠ 0 →
    -B * (r:ℝ) ≤ μ ((A.e f).coeff r)

/- The proof of uniformCoefficients is in BCHM.Valuations. -/

/-- For series satisfying growth, the minimum rule extends from germs by
clearing a single local denominator. -/
lemma Measures.cost {U : PrimeChart J} {ξ : U.S.S} {A : Expansion U ξ}
    {μ : U.S.F → ℝ} {s : ℝ} {w : X.F → ℝ}
    (hw : Measures A μ s w) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (hs : 0 < s) (f : X.F) (hf : f ≠ 0) (hg : Growing μ s (A.e f)) :
    IsLeast (CostSet μ s (A.e f)) (w f) := by
  obtain ⟨a,b,ha,hb,he⟩ := germ_fraction (U.i ξ) f hf
  have hb' : germ X _ b ≠ 0 := Scheme.algebraMap_functionField_ne_zero hb
  obtain ⟨u,v,hu,hv',huv⟩ := weightedProduct μ hv s hs _ _
    ((map_ne_zero A.e).mpr hf) ((map_ne_zero A.e).mpr hb') hg
    (growing_of_nonneg _ _ _ hs (A.coeff_nonneg hv hc b))
  rw [← map_mul, he] at huv
  have heq := huv.unique (hw.2 a ha)
  rw [← he, hw.1.2.2.1 _ _ hf hb', hv'.unique (hw.2 b hb)] at heq
  exact add_right_cancel heq ▸ hu

section LocalWeight
omit alg

/-- Every local function determining a valuation on the punctured stalk
extends by subtraction of the denominator value. -/
lemma localWeight_fraction (x : X.S)
    (u : X.S.presheaf.stalk x → ℝ)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → u (a*b) = u a + u b)
    (hadd : ∀ a b, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (u a) (u b) ≤ u (a+b))
    (hcent : ∀ a, a ≠ 0 → 0 ≤ u a ∧ (0 < u a ↔ ¬ IsUnit a)) :
    ∃ w, Weight X w ∧ Center X w x ∧
      ∀ a : X.S.presheaf.stalk x, a ≠ 0 → w (germ X x a) = u a := by
  have ex (f : X.F) : ∃ z : ℝ, (f = 0 → z = 0) ∧
      ∀ a b : X.S.presheaf.stalk x, a ≠ 0 → b ≠ 0 →
        f * germ X x b = germ X x a → z + u b = u a := by
    by_cases hn : f = 0
    · refine ⟨0, fun _ => rfl, ?_⟩
      intro a b ha _ he
      rw [hn, zero_mul] at he
      exact (Scheme.algebraMap_functionField_ne_zero ha he.symm).elim
    obtain ⟨c,d,hc,hd,hcd⟩ := germ_fraction x f hn
    refine ⟨u c - u d, fun he => (hn he).elim, ?_⟩
    intro a b ha hb hab
    have he : c * b = a * d := by
      apply IsFractionRing.injective (X.S.presheaf.stalk x) X.S.functionField
      unfold germ at hcd hab
      rw [map_mul, map_mul, ← hcd, ← hab]
      ring
    have he' := congrArg u he
    rw [hmul _ _ hc hb, hmul _ _ ha hd] at he'
    linarith
  choose w hw0 hw using ex
  have hu (a : X.S.presheaf.stalk x) (ha : IsUnit a) : u a = 0 :=
    le_antisymm (le_of_not_gt (fun h => (hcent _ ha.ne_zero).2.mp h ha)) (hcent _ ha.ne_zero).1
  have hg (a : X.S.presheaf.stalk x) (ha : a ≠ 0) : w (germ X x a) = u a := by
    simpa [hu _ isUnit_one] using hw (germ X x a) a 1 ha one_ne_zero (by rw [map_one, mul_one])
  refine ⟨w, ⟨hw0 0 rfl, ?_, ?_, ?_⟩, fun a ha => by rw [hg a ha]; exact hcent a ha, hg⟩
  · intro c
    letI := X.scalars
    by_cases hc : c = 0
    · rw [hc, map_zero]; exact hw0 0 rfl
    let t := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop
    let a := X.S.presheaf.germ ⊤ x trivial (t c)
    have ha : IsUnit a := ((isUnit_iff_ne_zero.mpr hc).map t.hom).map (X.S.presheaf.germ ⊤ x trivial).hom
    have he : germ X x a = algebraMap k X.F c :=
      X.S.algebraMap_germ_eq_germToFunctionField (Opens.mem_top x) (t c)
    exact (congrArg w he.symm).trans ((hg a ha.ne_zero).trans (hu a ha))
  · intro f g hf hgf
    obtain ⟨a,b,ha,hb,he⟩ := germ_fraction x f hf
    obtain ⟨c,d,hc,hd,he'⟩ := germ_fraction x g hgf
    have H := hw (f*g) (a*c) (b*d) (mul_ne_zero ha hc) (mul_ne_zero hb hd) (by
      rw [map_mul, map_mul, ← he, ← he']; ring)
    rw [hmul _ _ ha hc, hmul _ _ hb hd] at H
    linarith [hw _ _ _ ha hb he, hw _ _ _ hc hd he']
  · intro f g hf hgf hsum
    obtain ⟨a,b,ha,hb,he⟩ := germ_fraction x f hf
    obtain ⟨c,d,hc,hd,he'⟩ := germ_fraction x g hgf
    have H : (f+g) * germ X x (b*d) = germ X x (a*d+c*b) := by
      rw [map_mul, map_add, map_mul, map_mul, ← he, ← he']; ring
    have hn : a*d+c*b ≠ 0 := by
      intro hz
      rw [hz, map_zero] at H
      exact mul_ne_zero hsum (Scheme.algebraMap_functionField_ne_zero (mul_ne_zero hb hd)) H
    have He := hw _ _ _ hn (mul_ne_zero hb hd) H
    have Hl := hadd _ _ (mul_ne_zero ha hd) (mul_ne_zero hc hb) hn
    rw [hmul _ _ hb hd] at He
    rw [hmul _ _ ha hd, hmul _ _ hc hb] at Hl
    rcases min_le_iff.mp Hl with h | h
    · exact min_le_of_left_le (by linarith [hw _ _ _ ha hb he])
    · exact min_le_of_right_le (by linarith [hw _ _ _ hc hd he'])

/-- Restriction of a regular germ agrees with restriction at the generic
point of the chart, followed by the canonical function field injection. -/
private lemma restrict_germ {U : PrimeChart J} {ξ : U.S.S}
    (a : X.S.presheaf.stalk (U.i ξ)) :
    RestrictsFunction U.i (germ X _ a) (germ U.S ξ (U.i.stalkMap ξ a)) := by
  obtain ⟨V, hV, t, rfl⟩ := X.S.presheaf.exists_germ_eq a
  have : Nonempty V := ⟨_,hV⟩
  have : Nonempty (U.i ⁻¹ᵁ V) := ⟨ξ,hV⟩
  have hη : U.i (genericPoint U.S.S) ∈ V :=
    ((genericPoint_spec U.S.S).specializes (Set.mem_univ ξ)).mem_open (U.i ⁻¹ᵁ V).isOpen hV
  refine ⟨X.S.presheaf.germ V _ hη t, ?_, ?_⟩
  · unfold germ
    rw [X.S.algebraMap_germ_eq_germToFunctionField (U := V) (x := U.i _) hη,
      X.S.algebraMap_germ_eq_germToFunctionField hV]
  · unfold germ
    rw [U.i.germ_stalkMap_apply, U.i.germ_stalkMap_apply]
    exact (U.S.S.algebraMap_germ_eq_germToFunctionField (U := U.i ⁻¹ᵁ V) (x := ξ) hV _).symm

end LocalWeight

include alg ch in
-- @supports val:series-A
-- @proof val:localWeights | 7370 | hard
/-- The minimum rule on regular functions extends uniquely to the
function field, has centre at the prescribed point and gives prime value one. -/
theorem extendWeights (hp : p.Prime) (hx : Regular X) {U : PrimeChart J} {ξ : U.S.S}
    (A : Expansion U ξ) (ha : Adapted A p) (μ : U.S.F → ℝ)
    (hv : Weight U.S μ) (hc : Center U.S μ ξ) (s : ℝ) (hs : 0 < s) :
    ∃! w, Measures A μ s w ∧ Center X w (U.i ξ) ∧ Value w J.divisor 1 := by
  let R := X.S.presheaf.stalk (U.i ξ)
  let e := A.e.comp (germ X (U.i ξ))
  let u := fun a : R => sInf (CostSet μ s (e a))
  have he (a : R) (h : a ≠ 0) : e a ≠ 0 :=
    (map_ne_zero A.e).mpr (Scheme.algebraMap_functionField_ne_zero h)
  have hg (a : R) : Growing μ s (e a) :=
    growing_of_nonneg _ _ _ hs (A.coeff_nonneg hv hc a)
  have least (a : R) (h : a ≠ 0) : IsLeast (CostSet μ s (e a)) (u a) := by
    obtain ⟨i,_,hi,_⟩ := least_cost μ s (e a) (he a h) (hg a)
    unfold u
    rw [hi.csInf_eq]
    exact hi
  have mul (a b : R) (h : a ≠ 0) (h' : b ≠ 0) : u (a*b) = u a + u b := by
    obtain ⟨y,z,hy,hz,hyz⟩ := weightedProduct μ hv s hs _ _ (he _ h) (he _ h') (hg _) (hg _)
    rw [← map_mul, hy.unique (least _ h), hz.unique (least _ h')] at hyz
    exact hyz.csInf_eq
  have add (a b : R) (h : a ≠ 0) (h' : b ≠ 0) (hn : a + b ≠ 0) :
      min (u a) (u b) ≤ u (a+b) := by
    obtain ⟨i, hi, hh⟩ := (least _ hn).1
    rw [hh]
    rw [map_add, HahnSeries.coeff_add] at hi ⊢
    have la (ha : (e a).coeff i ≠ 0) : u a ≤ i + s * μ ((e a).coeff i) :=
      (least a h).2 ⟨i,ha,rfl⟩
    have lb (hb : (e b).coeff i ≠ 0) : u b ≤ i + s * μ ((e b).coeff i) :=
      (least b h').2 ⟨i,hb,rfl⟩
    by_cases ha : (e a).coeff i = 0
    · rw [ha, zero_add] at hi ⊢
      exact min_le_of_right_le (lb hi)
    by_cases hb : (e b).coeff i = 0
    · rw [hb, add_zero] at hi ⊢
      exact min_le_of_left_le (la hi)
    rcases min_le_iff.mp (hv.2.2.2 _ _ ha hb hi) with hl | hl
    · exact min_le_of_left_le ((la ha).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hl hs.le) _))
    · exact min_le_of_right_le ((lb hb).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hl hs.le) _))
  have nn (a : R) (h : a ≠ 0) : 0 ≤ u a ∧ (u a = 0 → IsUnit a) := by
    obtain ⟨i,hi,hh⟩ := (least _ h).1
    have hgi : germ X (U.i ξ) a ≠ 0 := Scheme.algebraMap_functionField_ne_zero h
    have hl : ord J (germ X _ a) ≤ i := le_of_not_gt fun hlt => hi ((A.terms _ hgi).1 _ hlt)
    have hni := (PrimeChart.nonneg (U := U) (ξ := ξ) a).trans hl
    have hvn : 0 ≤ μ ((e a).coeff i) := A.coeff_nonneg hv hc _ _
    have hnn : (0 : ℝ) ≤ i := by exact_mod_cast hni
    refine ⟨hh.symm ▸ add_nonneg hnn (mul_nonneg hs.le hvn), ?_⟩
    intro hz
    have hi0 : (i:ℝ) = 0 := by linarith [mul_nonneg hs.le hvn]
    have hμ : μ ((e a).coeff i) = 0 := by
      exact (mul_eq_zero.mp (show s * μ ((e a).coeff i) = 0 by linarith)).resolve_left hs.ne'
    have hi' : i = 0 := by exact_mod_cast hi0
    subst i
    have ho := le_antisymm hl (PrimeChart.nonneg (U := U) (ξ := ξ) a)
    have hr := (A.terms _ hgi).2.2.2
    rw [ho, neg_zero, zpow_zero, mul_one] at hr
    obtain ⟨a₁,h₁,h₁'⟩ := hr
    obtain ⟨a₂,h₂,h₂'⟩ := restrict_germ (U := U) (ξ := ξ) a
    have eq : (e a).coeff 0 = germ U.S ξ (U.i.stalkMap ξ a) := by
      rw [IsFractionRing.injective _ _ (h₁.trans h₂.symm)] at h₁'
      exact h₁'.symm.trans h₂'
    rw [eq] at hi hμ
    have hn : U.i.stalkMap ξ a ≠ 0 := fun hz => hi (by rw [hz, map_zero])
    apply isUnit_of_map_unit (U.i.stalkMap ξ).hom a
    by_contra hnu
    exact (hc _ hn).2.mpr hnu |>.ne hμ.symm
  have center (a : R) (h : a ≠ 0) : 0 ≤ u a ∧ (0 < u a ↔ ¬ IsUnit a) := by
    refine ⟨(nn a h).1, ⟨?_, fun hnu =>
      lt_of_le_of_ne (nn a h).1 (fun eq => hnu ((nn _ h).2 eq.symm))⟩⟩
    intro hp hu
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    have hb' : b ≠ 0 := by rintro rfl; simp at hb
    have H := mul a b h hb'
    rw [hb] at H
    have h1 := mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h1
    linarith [(nn _ hb').1]
  obtain ⟨w,hw,hwc,hwg⟩ := localWeight_fraction (X := X) (U.i ξ) u mul add center
  have hm : Measures A μ s w := ⟨hw, fun a h => (hwg a h).symm ▸ least _ h⟩
  refine ⟨w, ⟨hm,hwc,?_⟩, ?_⟩
  · have ht : Growing μ s (A.e U.t) := by
      intro C
      filter_upwards [eventually_gt_atTop (1 : ℤ)] with i hi hi'
      exact (hi' (by rw [A.parameter, if_neg hi.ne'])).elim
    obtain ⟨i,hi,heq⟩ := (hm.cost hv hc hs _ U.cuts.1 ht).1
    have hi' : i = 1 := by by_contra hn; exact hi (by rw [A.parameter, if_neg hn])
    rw [hi', A.parameter, if_pos rfl, hv.one, mul_zero, add_zero, Int.cast_one] at heq
    refine ⟨U.i ξ, U.V, 1, fun _ => 1, fun _ => U.t, hwc, ?_, fun _ => U.cuts.1, ?_, ?_⟩
    · exact ((show U.i ξ ∈ J.locus ∩ (U.V : Set X.S) by
        rw [← U.image]; exact Set.mem_range_self ξ)).2
    · intro P hP
      simpa using U.cuts.2 P hP
    · simp [heq]
  · rintro v ⟨⟨hv',hv''⟩,_⟩
    funext f
    by_cases hf : f = 0
    · rw [hf,hv'.1,hw.1]
    obtain ⟨a,b,ha',hb,heq⟩ := germ_fraction (U.i ξ) f hf
    have hb' := Scheme.algebraMap_functionField_ne_zero hb
    have hh := (hv'' a ha').unique (hm.2 a ha')
    rw [← heq, hv'.2.2.1 _ _ hf hb', hw.2.2.1 _ _ hf hb',
      (hv'' b hb).unique (hm.2 b hb)] at hh
    exact add_right_cancel hh

include alg ch in
-- @supports val:perturb val:generic
-- @proof val:uniformExtension | 7470 | hard
/-- The coefficient bound gives one smallness interval valid for all
kernel elements. Dividing by a common local denominator preserves the
minimum rule and gives positive values throughout the kernel. -/
theorem uniformExtension (hp : p.Prime) (hx : Regular X)
    {U : PrimeChart J} {ξ : U.S.S} (A : Expansion U ξ) (ha : Adapted A p)
    (μ : U.S.F → ℝ) (hv : Weight U.S μ) (hc : Center U.S μ ξ)
    (C : Set X.F) (hb : Decay A μ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 < s → s < ε → ∀ w, Measures A μ s w →
      ∀ f ∈ C, 0 < ord J f → 0 < w f := by
  obtain ⟨B,hB,hbound⟩ := hb
  have hp' : 0 < B + 1 := by linarith
  refine ⟨1 / (B + 1), one_div_pos.mpr hp', ?_⟩
  intro s hs hs' w hw f hf ho
  have hn : f ≠ 0 := by rintro rfl; simp [ord] at ho
  have hp'' : 0 < 1 - s*B := by linarith [(lt_div_iff₀ hp').mp hs']
  have low : ∀ i, (A.e f).coeff i ≠ 0 →
      (i:ℝ) * (1 - s*B) ≤ i + s * μ ((A.e f).coeff i) := by
    intro i hi
    have hi' : 0 < i := ho.trans_le (le_of_not_gt fun he => hi ((A.terms f hn).1 i he))
    linarith [mul_le_mul_of_nonneg_left (hbound _ hf _ hi' hi) hs.le]
  have hg : Growing μ s (A.e f) := by
    intro M
    filter_upwards [(tendsto_intCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (M/(1 - s*B)))] with i hi hi'
    exact ((div_lt_iff₀ hp'').mp hi).trans_le (low _ hi')
  obtain ⟨j,hj,he⟩ := (hw.cost hv hc hs _ hn hg).1
  have hj' : 0 < j := ho.trans_le (le_of_not_gt fun h => hj ((A.terms f hn).1 j h))
  rw [he]
  exact lt_of_lt_of_le (mul_pos (Int.cast_pos.mpr hj') hp'') (low _ hj)


/-- The residual value of a rational function computed on the prime.
Zero is given the unused value zero, as for the ambient order. -/
def residual (U : PrimeChart J) (μ : U.S.F → ℝ) (f : X.F) : ℝ :=
  sInf {d | ∃ r, Leading U f r ∧ μ r = d}

def Recorded (U : PrimeChart J) (Θ : Divisor X) (P : Profile X) : Prop :=
  ∀ Q : Prime X, Q.val ∈ U.V → evaluate P (fun f => (ord Q f : ℝ)) = Θ Q

def ResidualLimit {Θ : Divisor X} {C : Set X.F} (D : ResidualData J Θ C)
    (U : PrimeChart J) (μ : U.S.F → ℝ) : Prop :=
  ∃ (a : ℕ → ℕ) (v : ℕ → U.S.F → ℝ), StrictMono a ∧
    (∀ i, ∃ d ≤ 1, Discrepancy U.S (v i) d) ∧
    (∀ f : X.F, f ≠ 0 → ∀ᶠ i in atTop,
      ∃ j, Value (D.sequence (a i)) J.divisor j ∧
        D.sequence (a i) f = (ord J f : ℝ)*j + D.L (a i)*residual U (v i) f) ∧
    ClusterPt μ (map v atTop)

/- The proof of residualProfiles is in BCHM.Valuations. -/

section Residual
omit alg

lemma Leading.residual_eq {U : PrimeChart J} {f : X.F} {r : U.S.F}
    (hr : Leading U f r) (μ : U.S.F → ℝ) : residual U μ f = μ r := by
  have he : {d | ∃ r', Leading U f r' ∧ μ r' = d} = {μ r} := by
    ext d
    change (∃ r', Leading U f r' ∧ μ r' = d) ↔ d = μ r
    exact ⟨fun ⟨r',hr',h⟩ => h.symm.trans (congrArg μ (hr'.unique hr)),
      fun h => ⟨r,hr,h.symm⟩⟩
  unfold residual
  rw [he, csInf_singleton]

lemma continuous_residual (U : PrimeChart J) (f : X.F) :
    Continuous (fun μ => residual U μ f) := by
  by_cases h : ∃ r, Leading U f r
  · obtain ⟨r,hr⟩ := h
    simp_rw [hr.residual_eq]
    exact continuous_apply _
  · push Not at h
    simp only [residual, h, false_and, exists_false]
    exact continuous_const

lemma PrimeChart.ord_parameter (U : PrimeChart J) : ord J U.t = 1 := by
  let y := genericPoint U.S.S
  have hmem : U.i y ∈ J.locus ∩ (U.V : Set X.S) := by
    rw [← U.image]
    exact Set.mem_range_self _
  have hsp : J.val ⤳ U.i y := specializes_iff_mem_closure.mpr hmem.1
  have h := U.cuts.2 J (hsp.mem_open U.V.isOpen hmem.2)
  simpa [Prime.divisor] using h.symm

/-- Divide out the leading power of the parameter before taking limits.
The resulting expression does not require choosing a common representative
for the value of the prime in the different eventual identities. -/
private lemma residual_adjust {Θ : Divisor X} {C : Set X.F}
    (D : ResidualData J Θ C) (U : PrimeChart J)
    (a : ℕ → ℕ) (v : ℕ → U.S.F → ℝ)
    (h : ∀ f : X.F, f ≠ 0 → ∀ᶠ i in atTop,
      ∃ j, Value (D.sequence (a i)) J.divisor j ∧
        D.sequence (a i) f = (ord J f : ℝ)*j + D.L (a i)*residual U (v i) f)
    (f : X.F) (hf : f ≠ 0) :
    ∀ᶠ i in atTop, D.sequence (a i) f - (ord J f : ℝ) * D.sequence (a i) U.t =
      D.L (a i) * residual U (v i) f := by
  let g := f * U.t ^ (-ord J f)
  have ht := U.cuts.1
  have hg : g ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ ht)
  have ho : ord J g = 0 := by
    change Scheme.ord (f * U.t ^ (-ord J f)) J.val = 0
    rw [Scheme.ord_mul hf (zpow_ne_zero _ ht), Scheme.ord_zpow]
    change ord J f + -ord J f * ord J U.t = 0
    rw [U.ord_parameter, mul_one, add_neg_cancel]
  have hr (μ : U.S.F → ℝ) : residual U μ g = residual U μ f := by
    have he (r : U.S.F) : Leading U g r ↔ Leading U f r := by
      simp only [Leading, hg, hf, ho, neg_zero, zpow_zero, mul_one, ne_eq,
        not_false_eq_true, true_and]
      rfl
    simp only [residual, he]
  filter_upwards [h g hg] with i hi
  obtain ⟨j,_,he⟩ := hi
  rw [ho, Int.cast_zero, zero_mul, zero_add, hr] at he
  rw [← he]
  obtain ⟨T,_,b,P,r,_,hdiv⟩ := D.divisorial (a i)
  rw [hdiv, hdiv, hdiv]
  unfold g ord
  rw [map_mul, map_zpow₀, Scheme.ord_mul ((map_ne_zero b.pull).mpr hf)
    (zpow_ne_zero _ ((map_ne_zero b.pull).mpr ht)), Scheme.ord_zpow]
  push_cast
  ring

end Residual

include alg ch in
-- @supports val:perturb val:generic
-- @proof val:initial | 7342 | hard
/-- The uniform kernel estimate passes to the residual limit one function
at a time. When order-zero residues have value zero the resulting single
linear lower bound applies to all nonzero functions of the ring. -/
theorem leadingBound (hp : p.Prime) (hx : Regular X)
    {Θ : Divisor X} {C : Set X.F} (D : ResidualData J Θ C)
    (U : PrimeChart J) (μ : U.S.F → ℝ) (h : ResidualLimit D U μ)
    (hz : ∀ f ∈ C, ord J f = 0 → residual U μ f = 0) : InitialBound U μ C := by
  obtain ⟨a,v,ha,_,hv,hcl⟩ := h
  obtain ⟨B,hB,hbound⟩ := D.bound
  let m := 1 - Θ J
  let K := (D.c * residual U μ D.b - B) / m
  refine ⟨|K|, abs_nonneg _, ?_⟩
  intro f hf r hr
  rw [← hr.residual_eq μ]
  by_cases ho : ord J f = 0
  · rw [hz f hf ho, ho, Int.cast_zero, mul_zero]
  have hm : 0 < m := D.positive
  let q := primeWeight J Θ f
  have hq : 0 < q := (D.u_nonnegative f hf).lt_of_ne (by
    exact (div_ne_zero (by exact_mod_cast ho) hm.ne').symm)
  have hnf : 0 < (ord J f : ℝ) := by simpa using (lt_div_iff₀ hm).mp hq
  have hb : D.b ≠ 0 := by
    intro he
    have hsc := D.scale
    rw [he] at hsc
    simp [primeWeight,ord] at hsc
  have hnb : D.c * q * (ord J D.b : ℝ) = (ord J f : ℝ) := by
    have hsc := D.scale
    unfold q primeWeight at *
    rw [show D.c * ((ord J f : ℝ) / (1 - Θ J)) * ord J D.b =
        D.c * ((ord J D.b : ℝ) / (1 - Θ J)) * ord J f by ring, hsc, one_mul]
  have hull : q * (D.c * residual U μ D.b - B) ≤ residual U μ f := by
    apply (isClosed_le (continuous_const.mul
      ((continuous_const.mul (continuous_residual U D.b)).sub continuous_const))
      (continuous_residual U f)).mem_of_mapClusterPt (mapClusterPt_def.mpr hcl)
    filter_upwards [residual_adjust D U a v hv f hr.1, residual_adjust D U a v hv D.b hb,
      ha.tendsto_atTop.eventually (hbound f hf hq)] with i h₁ h₂ h₃
    change q * (D.c * residual U (v i) D.b - B) ≤ residual U (v i) f
    apply le_of_mul_le_mul_left _ (D.transverse (a i))
    change -B*q*D.L (a i) ≤ D.sequence (a i) f - D.c*q*D.sequence (a i) D.b at h₃
    linarith only [h₁,h₃,congrArg (fun z : ℝ => D.c*q*z) h₂,
      congrArg (fun z : ℝ => z * D.sequence (a i) U.t) hnb]
  apply le_trans _ hull
  rw [show q * (D.c * residual U μ D.b - B) = K * ord J f by unfold K q m primeWeight; ring]
  exact mul_le_mul_of_nonneg_right (neg_abs_le K) hnf.le

include alg ch in
-- @supports val:generic
-- @proof val:baseUnits | 7501 | hard
/-- A valuation trivial on the coordinate ring of the base has horizontal
centre. Every nonzero base element is a unit at that centre, including on
a proper modification. -/
theorem horizontalUnits (hp : p.Prime) (a : Modification X W)
    (A : Subring X.F) (ha : ∀ f ∈ A, IsSection (0 : Divisor W) ⊤ 1 (a.pull.symm f))
    (hw : IsNormal W.S) (v : X.F → ℝ) (x : X.S)
    (hv : Center X v x) (h : TrivialOn A v) :
    ∀ f ∈ A, f ≠ 0 → ∃ t : X.S.presheaf.stalk x, IsUnit t ∧ germ X x t = f := by
  intro f hf hn
  have hn' : a.pull.symm f ≠ 0 := by simpa using hn
  obtain ⟨t,ht⟩ := pullRegularGerm a hw ⊤ x trivial _ (fun P hp' => by
    simpa using (ha f hf).resolve_left hn' P hp')
  rw [RingEquiv.apply_symm_apply] at ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hn ht.symm
  refine ⟨t, ?_, ht⟩
  by_contra hnu
  have hpos := (hv t ht0).2.mpr hnu
  change 0 < v (algebraMap _ _ t) at hpos
  rw [ht, h f hf] at hpos
  exact lt_irrefl _ hpos

/- Strip powers of X before comparing the constant term and the leading term. -/
omit alg in
lemma relation_of_value_zero {A : Subring X.F} {u : X.F → ℝ}
    {f : X.F} (hu : Weight X u) (hf : f ≠ 0) (hfu : u f = 0)
    (hr : AlgebraicResidue A u f) :
    ∃ P : Polynomial A, P.coeff 0 ≠ 0 ∧
      (P.eval₂ A.subtype f = 0 ∨ 0 < u (P.eval₂ A.subtype f)) := by
  obtain ⟨P, hP, he⟩ := hr
  induction P using WellFounded.induction
      (measure (fun Q : Polynomial A => Q.natDegree)).wf with
  | h P ih =>
    by_cases h : P.coeff 0 = 0
    · obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.mpr h
      have hQ : Q ≠ 0 := fun eq => hP (by rw [eq, mul_zero])
      apply ih Q (show Q.natDegree < (Polynomial.X * Q).natDegree by
        rw [Polynomial.natDegree_X_mul hQ]; exact Nat.lt_succ_self _) hQ
      rw [Polynomial.eval₂_X_mul] at he
      by_cases h0 : Q.eval₂ A.subtype f = 0
      · exact Or.inl h0
      right
      simpa [hu.2.2.1 _ _ h0 hf, hfu] using he.resolve_left (mul_ne_zero h0 hf)
    · exact ⟨P, h, he⟩

omit alg in
lemma eval_weight_nonpos {A : Subring X.F} {v : X.F → ℝ}
    (hv : Weight X v) (ht : TrivialOn A v) (f : X.F) (hf : f ≠ 0)
    (hfv : v f ≠ 0) (P : Polynomial A) (hc : P.coeff 0 ≠ 0) :
    P.eval₂ A.subtype f ≠ 0 ∧ v (P.eval₂ A.subtype f) ≤ 0 := by
  have hP : P ≠ 0 := by rintro rfl; simp at hc
  let a := fun i => A.subtype (P.coeff i) * f^i
  have vn : ∀ i, P.coeff i ≠ 0 → a i ≠ 0 := by
    intro i hi
    exact mul_ne_zero (show (P.coeff i).val ≠ 0 from fun he => hi (Subtype.ext he))
      (pow_ne_zero _ hf)
  have ve : ∀ i, a i ≠ 0 → v (a i) = (i:ℝ) * v f := by
    intro i hi
    have hc' : A.subtype (P.coeff i) ≠ 0 := left_ne_zero_of_mul hi
    unfold a
    rw [hv.2.2.1 _ _ hc' (pow_ne_zero _ hf),
      ht (A.subtype (P.coeff i)) (P.coeff i).property, hv.pow f hf, zero_add]
  obtain ⟨i, hi, hi', hlow, hstrict⟩ :
      ∃ i ∈ Finset.range (P.natDegree+1), a i ≠ 0 ∧ (i:ℝ)*v f ≤ 0 ∧
        ∀ j ∈ Finset.range (P.natDegree+1), j ≠ i → (i:ℝ)*v f < (j:ℝ)*v f := by
    rcases lt_or_gt_of_ne hfv with hn | hp
    · refine ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _),
        vn _ (Polynomial.leadingCoeff_ne_zero.mpr hP),
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn.le, ?_⟩
      intro j hj hji
      have hj' : j < P.natDegree := lt_of_le_of_ne
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hji
      exact mul_lt_mul_of_neg_right (by exact_mod_cast hj') hn
    · refine ⟨0, by simp, vn _ hc, by simp, ?_⟩
      intro j _ hj
      exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.pos_of_ne_zero hj) hp
  rw [Polynomial.eval₂_eq_sum_range]
  obtain ⟨hne, he⟩ := hv.sum_unique _ a _ hi hi' (by
    intro j hj hj' hj''
    rw [ve _ hi', ve _ hj'']
    exact hstrict j hj hj')
  exact ⟨hne, he.trans_le ((ve _ hi').trans_le hlow)⟩

-- @supports val:generic
-- @proof val:algebraicKernel | 7490 | standard
/-- At an algebraic residue, a second valuation trivial on the base and
positive on the old kernel must be zero on every order-zero element.
Thus the residue kernels agree. -/
theorem sameAlgebraicKernel (C A : Subring X.F) (ha : A ≤ C)
    (u w : X.F → ℝ) (hu : Weight X u) (hw : Weight X w)
    (h : NonnegativeOn C u) (h0 : TrivialOn A u) (h1 : TrivialOn A w)
    (hres : ∀ f ∈ C, AlgebraicResidue A u f)
    (hk : ∀ f ∈ C, 0 < u f → 0 < w f) :
    SameResidue C u w := by
  have eq_zero : ∀ f ∈ C, u f = 0 → w f = 0 := by
    intro f hf hu0
    by_cases hf0 : f = 0
    · exact hf0 ▸ hw.1
    by_contra hw0
    obtain ⟨P, hP, hr⟩ := relation_of_value_zero hu hf0 hu0 (hres f hf)
    obtain ⟨hn,hle⟩ := eval_weight_nonpos hw h1 f hf0 hw0 P hP
    have hm : P.eval₂ A.subtype f ∈ C := by
      rw [Polynomial.eval₂_eq_sum_range]
      exact C.sum_mem (fun i _ => C.mul_mem (ha (P.coeff i).property) (C.pow_mem hf i))
    exact hle.not_gt (hk _ hm (hr.resolve_left hn))
  constructor
  · intro f hf
    rcases (h f hf).eq_or_lt with h0 | hp
    · exact (eq_zero f hf h0.symm).symm.le
    · exact (hk f hf hp).le
  · intro f hf
    refine ⟨fun hw' => (h f hf).lt_of_ne ?_, hk f hf⟩
    exact fun he => hw'.ne (eq_zero f hf he.symm).symm

omit alg ch in
lemma Projections.coord_mul_pow {n : ℕ} (b : Projections X p n) (i : Fin (p ^ n))
    (c f : X.F) : b.coord i (c ^ p * f) = c * b.coord i f := by
  apply b.unique _ (fun i => c * b.coord i f)
  conv_lhs => rhs; rw [b.expansion f]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

omit alg ch in
lemma Projections.iterate_mul_pow {n : ℕ} (b : Projections X p n)
    (digits : List (Fin (p ^ n))) (c f : X.F) :
    digits.foldl (fun z i => b.coord i z) (c ^ (p ^ digits.length) * f) =
      c * digits.foldl (fun z i => b.coord i z) f := by
  induction digits generalizing f with
  | nil => simp
  | cons i digits ih =>
    rw [List.length_cons, pow_succ, pow_mul, List.foldl_cons, b.coord_mul_pow,
      ih, List.foldl_cons]

include alg ch in
-- @supports val:generic
-- @proof val:localizedProjection | 7509 | hard
/-- The multiplier clearing all iterated Frobenius projections also
works after inverting the nonzero functions on the base. -/
theorem localizedMultiplier (hp : p.Prime) (hw : IsNormal W.S)
    (haff : IsAffine W.S) (a : Modification X W) (D : Prime W)
    (A : Subring X.F) (ha : ∀ f ∈ A, IsSection (0 : Divisor W) ⊤ 1 (a.pull.symm f))
    (n : ℕ) (b : Projections X p n) (d : X.F)
    (hd : IsSection (0 : Divisor W) ⊤ 1 (a.pull.symm d))
    (h : ∀ f ∈ Complement a D, ∀ digits : List (Fin (p^n)),
      d^2 * digits.foldl (fun z i => b.coord i z) f ∈ Complement a D) :
    ∀ f ∈ Localized (Complement a D) A, ∀ digits : List (Fin (p^n)),
      d^2 * digits.foldl (fun z i => b.coord i z) f ∈ Localized (Complement a D) A := by
  rintro f ⟨t, ht, ht0, htf⟩ digits
  refine ⟨t, ht, ht0, ?_⟩
  have hm : t ^ (p ^ digits.length) * f ∈ Complement a D := by
    by_cases hf : f = 0
    · exact Or.inl (by rw [hf, mul_zero])
    have ht' := (ha t ht).resolve_left (by simpa using ht0)
    have hf' := htf.resolve_left (mul_ne_zero ht0 hf)
    right
    intro P hP
    have htn : 0 ≤ Scheme.ord (a.pull.symm t) P.val := by
      simpa [ord] using ht' P (show P.val ∈ (⊤ : W.S.Opens) from trivial)
    have hτ : a.pull.symm t ≠ 0 := by simpa using ht0
    have hφ : a.pull.symm f ≠ 0 := by simpa using hf
    have hh := hf' P hP
    unfold ord at *
    rw [map_mul, Scheme.ord_mul hτ hφ] at hh
    rw [map_mul, map_pow, Scheme.ord_mul (pow_ne_zero _ hτ) hφ, Scheme.ord_pow]
    have hpos : (1 : ℤ) ≤ (p ^ digits.length : ℕ) := by
      exact_mod_cast (show 1 ≤ p ^ digits.length from pow_pos hp.pos _)
    exact hh.trans (add_le_add_left (le_mul_of_one_le_left htn hpos) _)
  have hh := h _ hm digits
  rw [b.iterate_mul_pow, mul_left_comm] at hh
  exact hh

end BCHM.Graphs
end
end
