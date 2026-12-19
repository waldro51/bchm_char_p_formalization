module

public import BCHM.Session1.SystemsProgram
public import BCHM.SystemsSteps
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import Mathlib.Tactic.FieldSimp

/-! Passage from a threshold to integral counts. A threshold computed on
the source is represented by a term of total weight one. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X Z : Variety k} {n p l : ℕ} {K B : Divisor X}

def rowTotal (w : Fin (n+1) → ℚ) (m : Fin (n+1) → ℕ) : ℚ :=
  ∑ i, w i * m i

def code (w : Fin (n+1) → ℚ) (r : ℕ) (m : Fin (n+1) → ℕ) : ℚ :=
  1 - (1-rowTotal w m)/r

def codes (w : ℕ → Fin (n+1) → ℚ) : Set ℚ :=
  insert 1 {q | ∃ (i r : ℕ) (m : Fin (n+1) → ℕ), 0 < r ∧
    rowTotal (w i) m ≤ 1 ∧ q = code (w i) r m}

theorem codesDCC {w : ℕ → Fin (n+1) → ℚ}
    (hw : ∀ i j, 0 ≤ w i j) (hm : Monotone w) : DCC (codes w) := by
  have hs : codes w ⊆ Set.Icc 0 1 := by
    rintro q (rfl | ⟨i, r, m, hr, ht, rfl⟩)
    · exact ⟨zero_le_one, le_rfl⟩
    have hn : 0 ≤ rowTotal (w i) m :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (Nat.cast_nonneg _)
    have hr' : (1 : ℚ) ≤ r := Nat.one_le_cast.mpr hr
    exact ⟨sub_nonneg.mpr ((div_le_self (sub_nonneg.mpr ht) hr').trans
      (sub_le_self _ hn)), sub_le_self _ (div_nonneg (sub_nonneg.mpr ht) (by positivity))⟩
  refine ⟨hs, fun a ha hanti => ?_⟩
  have ha' (j : ℕ) : ∃ (i r : ℕ) (m : Fin (n+1) → ℕ), 0 < r ∧
      rowTotal (w i) m ≤ 1 ∧ a (j+1) = code (w i) r m := by
    rcases ha (j+1) with he|h
    · exact False.elim ((lt_of_lt_of_le (hanti (Nat.lt_succ_self j)) (hs (ha j)).2).ne he)
    · exact h
  choose i r m h using ha'
  obtain ⟨u, v, huv, hi, hr, hmv⟩ := wellQuasiOrdered_le fun j => (i j, r j, m j)
  have he : rowTotal (w (i u)) (m u) ≤ rowTotal (w (i v)) (m v) := by
    exact Finset.sum_le_sum fun j _ => mul_le_mul (hm hi j) (Nat.cast_le.mpr (hmv j))
      (Nat.cast_nonneg _) (hw _ _)
  have hlt := hanti (Nat.succ_lt_succ huv)
  rw [(h u).2.2, (h v).2.2] at hlt
  exact hlt.not_ge (sub_le_sub_left (div_le_div₀ (sub_nonneg.mpr (h u).2.1)
    (sub_le_sub_left he 1) (Nat.cast_pos.mpr (h u).1) (Nat.cast_le.mpr hr)) _)

theorem noFiniteCodes {w : ℕ → Fin (n+1) → ℚ} (hw : ∀ i j, 0 ≤ w i j)
    (hm : Monotone w) (hstrict : StrictMono fun i => w i 0) {J : Set ℚ}
    (hJ : J.Finite) (h : ∀ i, ∃ (r : ℕ) (m : Fin (n+1) → ℕ),
      0 < r ∧ 0 < m 0 ∧ rowTotal (w i) m ≤ 1 ∧ code (w i) r m ∈ J) : False := by
  choose r m h using h
  obtain ⟨g, hmono⟩ := wellQuasiOrdered_le.exists_monotone_subseq fun i => (r i, m i)
  obtain ⟨i, j, hij, he⟩ := hJ.exists_lt_map_eq_of_forall_mem
    (f := fun i => code (w (g i)) (r (g i)) (m (g i))) (fun i => (h _).2.2.2)
  obtain ⟨hr, hm'⟩ := hmono i j hij.le
  have hi := g.strictMono hij
  have ht : rowTotal (w (g i)) (m (g i)) < rowTotal (w (g j)) (m (g j)) := by
    refine Finset.sum_lt_sum (fun a _ => mul_le_mul (hm hi.le a)
      (Nat.cast_le.mpr (hm' a)) (Nat.cast_nonneg _) (hw _ _)) ⟨0, Finset.mem_univ _, ?_⟩
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hstrict hi) (Nat.cast_pos.mpr (h _).2.1))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm' _)) (hw _ _))
  have hr0 : 0 < (r (g i) : ℚ) := Nat.cast_pos.mpr (h _).1
  have hdiv := (div_le_div_of_nonneg_left (sub_nonneg.mpr (h (g j)).2.2.1)
    hr0 (Nat.cast_le.mpr hr)).trans_lt (div_lt_div_of_pos_right (sub_lt_sub_left ht 1) hr0)
  exact (sub_lt_sub_left hdiv 1).ne he

private theorem boundedLC (h : LC K B) (P : Prime X) : B P ≤ 1 := by
  obtain ⟨d, ⟨L, _, hp, he⟩, hd⟩ := h.2.2 X h.2.1.1 (Modification.identity X) P
  have hval := identityCoeff _ _ he
  rw [hp P P rfl, Finsupp.add_apply] at hval
  linarith

theorem lcCodes {D : Fin (n+1) → Divisor X}
    {w : ℕ → Fin (n+1) → ℚ} (j : ℕ) (hw : ∀ i, 0 < w j i)
    (h : LC K B) (hr : RationalDiv B)
    (he : ∀ i, QCartier (D i) ∧ 0 ≤ D i) (hf : Fractions B (K+B) D)
    (hc : LC K (B + ∑ i, (w j i : ℝ) • D i)) :
    Coefficients (B + ∑ i, (w j i : ℝ) • D i) (codes w) ∧
    (∀ P, 0 < D 0 P → ∃ (r : ℕ) (m : Fin (n+1) → ℕ),
      0 < r ∧ 0 < m 0 ∧ rowTotal (w j) m ≤ 1 ∧
      (B + ∑ i, (w j i : ℝ) • D i) P = (code (w j) r m : ℝ)) := by
  let C := B + ∑ i, (w j i : ℝ) • D i
  have hle (P) : C P ≤ 1 := boundedLC hc P
  have hnn (P) (i) : 0 ≤ (w j i : ℝ)*D i P :=
    mul_nonneg (Rat.cast_pos.mpr (hw i)).le ((he i).2 P)
  have heq (P) : C P = B P + ∑ i, (w j i : ℝ) * D i P := by
    simp only [C, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have hk : IntegralDiv K := by
    obtain ⟨_, _, _, _, hK⟩ := h.2.1.2.1
    intro P
    obtain ⟨z, hz, _⟩ := hK P
    exact ⟨z, hz⟩
  have detail (P) (hp : B P < 1) : ∃ (r : ℕ) (m : Fin (n+1) → ℕ),
      0 < r ∧ (0 < D 0 P → 0 < m 0) ∧ rowTotal (w j) m ≤ 1 ∧ C P = (code (w j) r m : ℝ) := by
    obtain ⟨r, hpos, hb, hD⟩ := cyclicFractions K B hk hr D he hf P hp
    choose m hm using hD
    have hcode : C P = (code (w j) r m : ℝ) := by
      rw [heq, hb]
      simp only [hm, ← mul_div_assoc, ← Finset.sum_div, code, rowTotal,
        Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      ring
    refine ⟨r, m, hpos, fun hD0 => Nat.pos_of_ne_zero fun he => ?_, ?_, hcode⟩
    · simp [hm, he] at hD0
    · have hbound := hle P
      rw [hcode] at hbound
      have hq : code (w j) r m ≤ 1 := by exact_mod_cast hbound
      have hs : 0 ≤ (1 - rowTotal (w j) m)/(r : ℚ) := by unfold code at hq; linarith
      exact sub_nonneg.mp ((le_div_iff₀ (by positivity : (0 : ℚ) < r)).mp hs |>
        (by simpa using ·))
  constructor
  · intro P _
    rcases (h.2.bound P).eq_or_lt with hP | hP
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [Rat.cast_one]
      exact le_antisymm (hle P) (by
        change 1 ≤ C P
        rw [heq, hP]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnn P i))
    · obtain ⟨r, m, hr, _, hsum, he⟩ := detail P hP
      exact ⟨_, Or.inr ⟨j, r, m, hr, hsum, rfl⟩, he⟩
  · intro P hP
    have hlt : B P < C P := by
      rw [heq]
      exact lt_add_of_pos_right _ (Finset.sum_pos' (fun i _ => hnn P i)
        ⟨0, Finset.mem_univ _, mul_pos (Rat.cast_pos.mpr (hw 0)) hP⟩)
    obtain ⟨r, m, hr, hm, hsum, he⟩ := detail P (hlt.trans_le (hle P))
    exact ⟨r, m, hr, hm hP, hsum, he⟩

theorem completionCodes {π : X.S ⟶ Z.S} {D : Fin (n+1) → Divisor X}
    {w : ℕ → Fin (n+1) → ℚ} (j : ℕ) (hw : ∀ i, 0 < w j i)
    (h : LC K B) (hr : RationalDiv B)
    (he : ∀ i, QCartier (D i) ∧ 0 ≤ D i) (hf : Fractions B (K+B) D)
    (hc : Completion π K (B + ∑ i, (w j i : ℝ) • D i)) :
    Coefficients (B + ∑ i, (w j i : ℝ) • D i) (codes w) ∧
    (∀ P, 0 < D 0 P → ∃ (r : ℕ) (m : Fin (n+1) → ℕ),
      0 < r ∧ 0 < m 0 ∧ rowTotal (w j) m ≤ 1 ∧
      (B + ∑ i, (w j i : ℝ) • D i) P = (code (w j) r m : ℝ)) :=
  lcCodes j hw h hr he hf hc.2.1

theorem thresholdWitness [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) {M : Fin (n+1) → Mark X}
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {t : ℝ}
    (ht : IsGreatest {s : ℝ | 0 ≤ s ∧ TestSystems K B M (Fin.cons s w) false} t)
    (h0 : TestSystems K B M (Fin.cons 0 w) true) :
    ∃ (W : Variety k) (_ : IsNormal W.S) (a : Modification W X)
      (E : Prime W) (q : ℚ) (v : Fin (n+1) → ℚ), LogDiscrepancy a K B E q ∧
      (∀ i, MarkOrder a E (M i) (v i)) ∧ 0 < q ∧ 0 < v 0 ∧
      ∑ i, (Fin.cons t w : Fin (n+1) → ℝ) i * v i = (q : ℝ) := by
  obtain ⟨Y, a, S, hy, hs⟩ := finiteSystemTest hp K B h M
  have hY : IsNormal Y.S := isNormal_of_isRegular _ (isRegular_of_smooth_over_field Y.toSpec)
  have hwt (x : ℝ) (hx : 0 ≤ x) : ∀ i, 0 ≤ (Fin.cons x w : Fin (n+1) → ℝ) i := by
    intro i
    cases i using Fin.cases
    · simpa using hx
    · rename_i j
      simpa using hw j
  by_contra hn
  have he : ∀ᶠ x in 𝓝 t, ∀ E ∈ S, ∃ (d : ℝ) (z : Fin (n+1) → ℝ),
      LogDiscrepancy a K B E d ∧ (∀ i, MarkOrder a E (M i) (z i)) ∧
        ∑ i, (Fin.cons x w : Fin (n+1) → ℝ) i * z i ≤ d := by
    refine S.finite_toSet.eventually_all.mpr fun E _ => ?_
    obtain ⟨δ, z, hδ, hz, hle⟩ := ht.1.2 Y hY a E
    change ∑ i, (Fin.cons t w : Fin (n+1) → ℝ) i * z i ≤ δ at hle
    rcases hle.eq_or_lt with he|hlt
    · exfalso
      obtain ⟨δ', z', hδ', hz', hlt⟩ := h0 Y hY a E
      have hez : z' = z := funext fun i => (hz' i).unique h.1.1.1 hY (hz i)
      rw [discUnique h.1.1 hY hδ' hδ, hez] at hlt
      have hz0 : 0 < z 0 := by
        refine lt_of_le_of_ne ((hz 0).nonneg h.1.1.1 hY) fun he0 => ?_
        simp [Fin.sum_univ_succ, ← he0] at he hlt
        exact hlt.ne he
      obtain ⟨d, hd, hd'⟩ := discPositive h.1 hY a E
      rw [discUnique h.1.1 hY hd' hδ] at hd
      obtain ⟨q, rfl⟩ := rationalDisc h hY hδ
      choose v hv using fun i => (hz i).rational h.1.1.1 hY
      have hzv : z = fun i => (v i : ℝ) := funext hv
      rw [hzv] at hz0 he
      exact hn ⟨Y, hY, a, E, q, v, hδ, fun i => (hv i) ▸ hz i,
        Rat.cast_pos.mp hd, Rat.cast_pos.mp hz0, he⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hlt ⊢
      have hc : Continuous (fun x : ℝ => x * z 0 + ∑ i, w i * z i.succ) := by fun_prop
      exact (hc.continuousAt.eventually (gt_mem_nhds hlt)).mono fun x hx =>
        ⟨δ, z, hδ, hz, le_of_lt hx⟩
  obtain ⟨x, hx, htx⟩ := ((he.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] t ≤ 𝓝 t)).and self_mem_nhdsWithin).exists
  have hx0 := ht.1.1.trans (show t < x from htx).le
  exact (show t < x from htx).not_ge (ht.2 ⟨hx0, (hs _ (hwt x hx0) false).mpr hx⟩)

private theorem sourceCode {w : Fin (n+1) → ℚ} {v : Fin (n+1) → ℚ} {q : ℚ}
    (hq : 0 < q) (hv0 : 0 < v 0) (he : ∑ i, w i * v i = q)
    (hint : ∀ i, ∃ m : ℕ, (v i : ℝ) = (m : ℝ) * q)
    (N : ℕ) (hN : 0 < N) :
    ∃ m : Fin (n+1) → ℕ, 0 < m 0 ∧ rowTotal (fun i => w i / N) m = 1 := by
  choose m hm using hint
  have h' (i) : v i = (m i : ℚ)*q := by exact_mod_cast hm i
  refine ⟨fun i => N * m i, Nat.mul_pos hN ?_, ?_⟩
  · refine Nat.pos_of_ne_zero fun hz => ?_
    simp [h' 0, hz] at hv0
  · apply mul_right_cancel₀ hq.ne'
    rw [one_mul, rowTotal, Finset.sum_mul]
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h' i, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]

def capScale (l N : ℕ) (t : ℚ) (w : Fin n → ℚ) : Fin (n+1) → ℚ :=
  fun i => (Fin.cons t (fun i => min (w i) (2*(l : ℚ)+1)) : Fin (n+1) → ℚ) i / N

set_option maxHeartbeats 800000 in
theorem thresholdCode (hp : p.Prime) (hl : 0 < l) (hr : max 5 l < p) (pr : Through.{u} p l)
    (N : ℕ) (hn : l*(l+1)*(2*l+1) < N)
    {t : ℕ → ℚ} {w : ℕ → Fin n → ℚ} (j : ℕ)
    (ht : 0 < t j) (hw : ∀ i, 0 < w j i)
    (hth : SystemThreshold.{u} p l (fun i => (w j i : ℝ)) (t j)) :
    let c := fun i => capScale l N (t i) (w i)
    ∃ (r : ℕ) (m : Fin (n+1) → ℕ), 0 < r ∧ 0 < m 0 ∧ rowTotal (c j) m ≤ 1 ∧
      (code (c j) r m = 1 ∨ HorizontalValue.{u} p l (codes c) (code (c j) r m)) := by
  let c := fun i => capScale l N (t i) (w i)
  have hN := Nat.zero_lt_of_lt hn
  obtain ⟨k, _, _, _, X, K, B, M, hd, h, hf, h0, hth⟩ := hth
  obtain ⟨W, hW, a, E, q, v, hδ, hv, hq, hv0, he⟩ :=
    thresholdWitness hp h (fun i => Rat.cast_nonneg.mpr (hw i).le) hth h0
  let u : Fin (n+1) → ℚ := Fin.cons (t j) (w j)
  let b : Fin (n+1) → ℚ := Fin.cons (t j) (fun i => min (w j i) (2*(l : ℚ)+1))
  have hu : (Fin.cons (t j : ℝ) (fun i => (w j i : ℝ)) : Fin (n+1) → ℝ)
      = fun i => (u i : ℝ) := by
    funext i
    cases i using Fin.cases <;> simp [u]
  have hb (i) : 0 < b i ∧ b i ≤ u i := by
    cases i using Fin.cases
    · simp [b, u, ht]
    · rename_i i
      simpa only [b, u, Fin.cons_succ] using
        And.intro (lt_min (hw i) (by positivity : (0 : ℚ) < 2*l+1))
          (min_le_left (w j i) (2*l+1))
  have htest := hth.1.2
  rw [hu] at htest he
  have hbound (i) (hi : 0 < v i) : u i ≤ 2 * (l : ℚ) + 1 := by
    have hle := activeWeightBound hp hl hd h hf
      (fun i => Rat.cast_nonneg.mpr ((hb i).1.le.trans (hb i).2)) htest
      i ⟨W, hW, a, E, _, hv i, Rat.cast_pos.mpr hi⟩
    have hle' : u i ≤ (l : ℚ) := by exact_mod_cast hle
    linarith [show 0 ≤ (l : ℚ) by positivity]
  have hsum : ∑ i, b i * v i = q := by
    have hsum' : ∑ i, u i * v i = q := by
      apply Rat.cast_injective (α := ℝ)
      simpa only [Rat.cast_sum, Rat.cast_mul] using he
    refine Eq.trans ?_ hsum'
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (Rat.cast_nonneg.mp ((hv i).nonneg h.1.1.1 hW)).eq_or_lt with hz|hp
    · simp [← hz]
    have hle := hbound i hp
    cases i using Fin.cases
    · simp [b, u]
    · congr 1
      simpa only [b, u, Fin.cons_succ] using min_eq_left hle
  by_cases hex : Order.coheight (a.f E.val) = 1
  · obtain ⟨m, hm, hm'⟩ := sourceCode hq hv0 hsum (sourcePrime K B h M hf a hW E
      hex _ hδ (fun i => (v i : ℝ)) hv) N hN
    change rowTotal (c j) m = 1 at hm'
    refine ⟨1, m, one_pos, hm, hm'.le, Or.inl ?_⟩
    change code (c j) 1 m = 1
    simp [code, hm']
  let R : ComputingRows K B M (fun _ : Fin 1 => b) :=
    { lc := fun _ => htest.decrease h.1.1.1 fun i => Rat.cast_le.mpr (hb i).2
      nonneg := fun _ i => (hb i).1.le
      Y := W
      a := a
      normal := hW
      E := E
      exceptional := hex
      δ := q
      pos := hq
      v := v
      discrepancy := hδ
      values := hv
      equal := fun _ => hsum }
  have hb' (i) : b i ≤ 2*(l : ℚ)+1 := by
    cases i using Fin.cases
    · simpa [b, u] using hbound 0 hv0
    · simp [b]
  obtain ⟨Y, Z, π, J, Θ, D, hy, hz, hc, hlc, hr', _, hamp, hfrac, hD, hrow⟩ :=
    completeComputingRowsOfThrough hp hr pr hd one_pos h hf R N hn (fun _ => hb')
  have hpos : (0 : ℚ) < N * R.v 0 / R.δ :=
    div_pos (mul_pos (Nat.cast_pos.mpr hN) hv0) hq
  obtain ⟨P, hP, hP'⟩ := horizontalOfAmple hlc.2.1.1 hc hz (hD 0).1 hamp
    (Rat.cast_pos.mpr hpos) (hD 0).2.2
  have hC : Completion π J (Θ + ∑ i, (c j i : ℝ) • D i) := by
    simpa only [c, capScale, b, Rat.cast_div, Rat.cast_natCast] using hrow 0
  have hpos' (i) : 0 < c j i := div_pos (hb i).1 (Nat.cast_pos.mpr hN)
  obtain ⟨hcoef, hcode⟩ := completionCodes j hpos' hlc hr'
    (fun i => ⟨(hD i).2.1, (hD i).1⟩) hfrac hC
  obtain ⟨r, m, hpos, hm, hs, he'⟩ := hcode P hP'
  refine ⟨r, m, hpos, hm, hs, Or.inr ⟨k, inferInstance, inferInstance, inferInstance,
    Y, Z, π, J, _, P, hy.le, hc, hC, hcoef, hP, ?_, he'⟩⟩
  suffices hpos : (0 : ℝ) < (code (c j) r m : ℝ) from Rat.cast_pos.mp hpos
  rw [← he']
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (hlc.1 P)
    (Finset.sum_pos' (fun i _ => mul_nonneg (Rat.cast_pos.mpr (hpos' i)).le ((hD i).1 P))
      ⟨0, Finset.mem_univ _, mul_pos (Rat.cast_pos.mpr (hpos' 0)) hP'⟩)

end BCHM.Bounded
end
end
