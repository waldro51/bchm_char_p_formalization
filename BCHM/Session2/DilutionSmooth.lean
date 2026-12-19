module

public import BCHM.Divisors
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Perturbation using a uniform discrepancy estimate
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u

namespace BCHM.Dilution
variable {k : Type u} [Field k] {X : Variety k}

private theorem half_estimate {v δ u b r : ℝ} (hb : 0 < b) (hr : 2*b ≤ r)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (h : v ≤ b * (δ - u)) :
    2 * (r⁻¹ * v) ≤ δ - u ∧ 0 ≤ δ - r⁻¹ * v ∧
    (δ - r⁻¹ * v = 0 → δ = 0) ∧ (0 < δ → 0 < δ - r⁻¹ * v) := by
  have hr' : 0 < r := by linarith
  have hdu : 0 ≤ δ - u := nonneg_of_mul_nonneg_right (hv.trans h) hb
  have hhalf : 2 * (r⁻¹ * v) ≤ δ - u := by
    rw [mul_left_comm, inv_mul_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_right hr hdu]
  exact ⟨hhalf, by linarith, by intro; linarith, by intro; linarith⟩

/-- For every place, retaining half the discrepancy bound precludes a new
zero discrepancy and preserves strict positivity whenever it was present. -/
theorem perturbByBound [IsAlgClosed k] (K B R D : Divisor X)
    (hb : SubLC K B) (hle : B ≤ R) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hc : ∀ H : Divisor X, RCartier H) (b r : ℕ) (hbp : 0 < b) (hrb : 2*b ≤ r)
    (hbound : ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
      (δ v : ℝ), LogDiscrepancy a K R E δ → PullbackCoeff a D E v → v ≤ (b : ℝ) * δ) :
    let G := (r : ℝ)⁻¹ • D
    LC K (R + (2 : ℝ) • G) ∧ SubLC K (B + G) ∧
    (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
      LogDiscrepancy a K (B+G) E 0 → LogDiscrepancy a K B E 0) ∧
    (Klt K B → Klt K (B+G)) := by
  let G := (r : ℝ)⁻¹ • D
  have hx := hb.1.1
  have hk := hb.1.2.1
  have hbr : (2:ℝ) * b ≤ r := by exact_mod_cast hrb
  have hcalc (T : Variety k) (ht : IsNormal T.S) (a : Modification T X) :
      ∃ (L A A' A'' : Divisor T), IsCanonical L ∧ PushesTo a L K ∧
        PullsTo a (K+B) A ∧ PullsTo a (K+(B+G)) A' ∧
        PullsTo a (K+(R+(2:ℝ) • G)) A'' ∧
        ∀ E, A'' E ≤ 1 + L E ∧ A' E ≤ 1 + L E ∧
          (A' E = 1 + L E → A E = 1 + L E) ∧ (A E < 1 + L E → A' E < 1 + L E) := by
    obtain ⟨L, ⟨hL, hpush⟩, _⟩ := canonicalLift a hx ht K hk
    obtain ⟨A, ha, _, _⟩ := pullbackExists hx ht a (K+B) (hc _)
    obtain ⟨J, hj, _, _⟩ := pullbackExists hx ht a (R-B) (hc _)
    obtain ⟨V, hv, _, _⟩ := pullbackExists hx ht a D (hc _)
    have hJ := effectivePullback a hx ht (R-B) J (hc _) (sub_nonneg.mpr hle) hj
    have hV := effectivePullback a hx ht D V (hc _) hd hv
    have hR : PullsTo a (K + R) (A + J) := by
      have h := pullbackLinear a _ _ _ _ ha hj 1
      rw [one_smul, one_smul, add_assoc, add_sub_cancel] at h
      exact h
    let V' := (r : ℝ)⁻¹ • V
    refine ⟨L, A, A + V', A + J + (2 : ℝ) • V', hL, hpush, ha, ?_, ?_, ?_⟩
    · rw [← add_assoc]
      exact pullbackLinear a _ _ _ _ ha hv _
    · rw [← add_assoc, smul_smul, show (2:ℝ) • V' = ((2:ℝ)* (r:ℝ)⁻¹) • V from
        smul_smul _ _ _]
      exact pullbackLinear a _ _ _ _ hR hv _
    intro E
    have hδ : LogDiscrepancy a K R E (1 + L E - A E - J E) := by
      refine ⟨L, hL, hpush, ?_⟩
      rw [show 1 + L E - (1 + L E - A E - J E) = (A + J) E by
        rw [Finsupp.add_apply]; ring]
      exact hR E
    obtain ⟨h₁, h₂, h₃, h₄⟩ := half_estimate (Nat.cast_pos.mpr hbp) hbr (hV E)
      (hJ E) (hbound T ht a E _ _ hδ (hv E))
    simp only [V', Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact ⟨by linarith, by linarith, fun h => by linarith [h₃ (by linarith)],
      fun h => by linarith [h₄ (by linarith)]⟩
  have hg : 0 ≤ G := smul_nonneg (by positivity : 0 ≤ (r : ℝ)⁻¹) hd
  refine ⟨⟨add_nonneg hr (smul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg),
    ⟨hx, hk, hc _⟩, ?_⟩, ⟨⟨hx, hk, hc _⟩, ?_⟩, ?_, ?_⟩
  · intro T ht a E
    obtain ⟨L, A, A', A'', hL, hpush, _, _, h, he⟩ := hcalc T ht a
    exact ⟨_, ⟨L, hL, hpush, by rw [sub_sub_cancel]; exact h E⟩, sub_nonneg.mpr (he E).1⟩
  · intro T ht a E
    obtain ⟨L, A, A', A'', hL, hpush, _, h, _, he⟩ := hcalc T ht a
    exact ⟨_, ⟨L, hL, hpush, by rw [sub_sub_cancel]; exact h E⟩, sub_nonneg.mpr (he E).2.1⟩
  · rintro T ht a E ⟨L', hL', hpush', h⟩
    obtain ⟨L, A, A', A'', hL, hpush, hA, hA', _, he⟩ := hcalc T ht a
    have hl := (canonicalLift a hx ht K hk).unique ⟨hL', hpush'⟩ ⟨hL, hpush⟩
    subst L'
    rw [sub_zero] at h
    have hEq := (pullbackCoeffUnique hx ht a E _ (hc _)).unique (hA' E) h
    refine ⟨L, hL, hpush, ?_⟩
    rw [sub_zero, ← (he E).2.2.1 hEq]
    exact hA E
  · intro hklt T ht a
    obtain ⟨L', hL', hpush', h⟩ := hklt T ht a
    obtain ⟨L, A, A', A'', hL, hpush, hA, hA', _, he⟩ := hcalc T ht a
    have hl := (canonicalLift a hx ht K hk).unique ⟨hL', hpush'⟩ ⟨hL, hpush⟩
    subst L'
    refine ⟨L, hL, hpush, fun E => ⟨_, hA' E, (he E).2.2.2 ?_⟩⟩
    obtain ⟨d, hd, hlt⟩ := h E
    rw [(pullbackCoeffUnique hx ht a E _ (hc _)).unique (hA E) hd]
    exact hlt

theorem avoidStrataOfSum (R : Divisor X) {ι : Type*} [Fintype ι]
    (D : ι → Divisor X) (c : ℝ)
    (h : ∀ Z : Set X.S, Stratum R Z → ∀ i, ¬ Z ⊆ support (D i)) :
    ∀ Z : Set X.S, Stratum R Z → ¬ Z ⊆ support (c • ∑ i, D i) := by
  intro Z hZ hsub
  obtain ⟨J, hne, hu, hir, hle, hmax⟩ := hZ
  have hcl : closure Z ⊆ Z := hmax _ hir.closure
    (fun P hP => closure_minimal (hle P hP) isClosed_closure) subset_closure
  have hmem := hsub (hcl hir.isGenericPoint_genericPoint_closure.mem)
  obtain ⟨P, hP⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨hp, hl⟩ := Set.mem_iUnion.mp hP
  have hex : ∃ i, (D i) P ≠ 0 := by
    by_contra! hzero
    exact Finsupp.mem_support_iff.mp hp (by
      rw [Finsupp.smul_apply, Finset.sum_apply']
      simp [hzero])
  obtain ⟨i, hi⟩ := hex
  apply h Z ⟨J, hne, hu, hir, hle, hmax⟩ i
  have hZP : Z ⊆ P.locus := by
    refine subset_closure.trans ?_
    rw [← hir.genericPoint_closure_eq]
    exact closure_minimal (Set.singleton_subset_iff.mpr hl) isClosed_closure
  exact hZP.trans (Set.subset_iUnion_of_subset P
    (Set.subset_iUnion_of_subset (Finsupp.mem_support_iff.mpr hi) Set.Subset.rfl))

theorem averageMultiplicities (m b : ℕ) (hm : 0 < m) (hb : 0 < b) (c : ℚ) (hc : 0 < c) :
    ∃ r N : ℕ, 0 < r ∧ 2*b ≤ r ∧ (r : ℝ) * c = (N : ℝ) * m := by
  have hn := Rat.num_pos.mpr hc
  have hd := c.den_pos
  refine ⟨2*b*m*c.den, 2*b*c.num.toNat, by positivity, ?_, ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_right _ hm) (Nat.le_mul_of_pos_right _ hd)
  · have he : (c.num.toNat : ℝ) = c.num := by
      exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [Rat.cast_def]
    push_cast
    rw [he]
    field_simp

theorem averagePrincipal (M H : Divisor X) (hM : Cartier M)
    (m : ℕ) (hm : M = m • H) (N r : ℕ) (hr : 0 < r) (c : ℚ)
    (he : (r : ℝ) * c = (N : ℝ) * m)
    (D : Fin N → Divisor X) (hD : ∀ i, ∃ t, Principal (D i - M) t) :
    let G := (r : ℝ)⁻¹ • ∑ i, D i
    RationalDiv G ∧ LinEq (r • G) (r • ((c : ℝ) • H)) := by
  choose t ht using hD
  let S := ∑ i, D i
  have hl : Principal (S - N • M) (∏ i, t i) := by
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (ht i).1), ?_⟩
    intro P
    have hsum : S - N • M = ∑ i, (D i - M) := by
      rw [Finset.sum_sub_distrib]
      simp [S]
    rw [hsum, Finset.sum_apply']
    unfold ord
    rw [Scheme.ord_prod _ _ _ (fun i _ => (ht i).1), Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => (ht i).2 P
  constructor
  · intro P
    obtain ⟨U, a, ha, _, hord⟩ := hM P.val
    refine ⟨(r : ℚ)⁻¹ * ((ord P (∏ i, t i) : ℚ) + N*(ord P a : ℚ)), ?_⟩
    have hP := hl.2 P
    rw [Finsupp.sub_apply, Finsupp.smul_apply, nsmul_eq_mul, hord P ha, sub_eq_iff_eq_add] at hP
    change ((r : ℝ)⁻¹ • S) P = _
    rw [Finsupp.smul_apply, smul_eq_mul, hP]
    push_cast
    rfl
  · have hr' : (r : ℝ) ≠ 0 := by positivity
    refine ⟨∏ i, t i, ?_⟩
    change Principal (r • ((r : ℝ)⁻¹ • S) - r • ((c : ℝ) • H)) _
    rw [← Nat.cast_smul_eq_nsmul ℝ r, smul_smul, mul_inv_cancel₀ hr', one_smul,
      ← Nat.cast_smul_eq_nsmul ℝ r, smul_smul, he, mul_smul,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← hm]
    exact hl

end BCHM.Dilution
end
end
