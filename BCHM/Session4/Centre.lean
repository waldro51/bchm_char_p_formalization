module

public import BCHM.Session4.NonLocus
public import BCHM.Session4.Perturb
public import BCHM.Cone
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U W : Variety k}
    {π : X.S ⟶ U.S} {α : CurveClass X} {K B : Divisor X}

omit [IsAlgClosed k] in
theorem qPullback (hx : IsNormal X.S) (hw : IsNormal W.S) (a : Modification W X)
    {D : Divisor X} {J : Divisor W} (hd : QCartier D) (hj : PullsTo a D J) :
    QCartier J := by
  obtain ⟨n, hn, hc⟩ := hd
  refine ⟨n, hn, cartierPull a hx hw hc ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using pullsSmul a hj (n : ℝ)

theorem coeffBound (h : SubLC K B) (a : Modification W X) (hw : IsNormal W.S)
    {L G : Divisor W} (hl : IsCanonical L) (hp : PushesTo a L K)
    (hg : PullsTo a (K+B) (L+G)) (E : Prime W) : G E ≤ 1 := by
  obtain ⟨d, hd, hn⟩ := h.2 W hw a E
  have he : LogDiscrepancy a K B E (1 - G E) :=
    ⟨L, hl, hp, by rw [show 1 + L E - (1 - G E) = (L+G) E by
        rw [Finsupp.add_apply]; ring]; exact hg E⟩
  exact sub_nonneg.mp ((discrepancyUnique h.1 hw hd he) ▸ hn)

/-- Minimize the ratio only over components whose closed centre carries
the given ray. A strict transform ensures nonemptiness. -/
theorem findCentre {p : ℕ} [CharP k p] (hp : p.Prime) (hπ : ProjectiveOver π)
    (h : LC K B) (hq : QFactorial X) (hb : RationalDiv B)
    (he : Extremal π α) (P : Prime X) (hs : α P.divisor < 0) :
    ∃ (c : ℚ) (v : Place X), 0 ≤ c ∧ (c : ℝ) ≤ 1 - B P ∧
      LogDiscrepancy v.a K (B + (c : ℝ) • P.divisor) v.E 0 ∧
      α ∈ ConeOn π (closure {v.center}) ∧
      ∀ Z, IsClosed Z → IsIrreducible Z → Z ⊆ NonLocus K (B + (c : ℝ) • P.divisor) →
        α ∉ ConeOn π Z := by
  have hx := h.2.1.1
  have hP := realCartierOfFactorial hq P.divisor
  have hcone : α ∈ ConeOn π P.locus := by
    obtain ⟨Q, hQ, hr⟩ := negativeSupport hx π hπ α he P.divisor hP
      (Comparison.primeEffective P) hs
    have heq : P = Q := by
      by_contra hn
      simp [Prime.divisor, hn] at hQ
    rwa [heq]
  obtain ⟨W, a, L, G, H, hw, hl, hpush, hg, hh, hsnc⟩ :=
    resolvePencil hp h.2.1 P.divisor hP
  have hbnd := coeffBound h.2 a hw hl hpush hg
  have hGR := Session5.ratOfQC (qPullback hx hw a
    (Session5.qcOfRat hq (Session5.ratAdd (Session5.ratOfCanonical h.2.1.2.1) hb)) hg)
  have hpr : RationalDiv P.divisor := by
    intro Q
    by_cases heq : P = Q
    · exact ⟨1, by simp [Prime.divisor, heq]⟩
    exact ⟨0, by simp [Prime.divisor, heq]⟩
  have hHR := Session5.ratOfQC (qPullback hx hw a (Session5.qcOfRat hq hpr) hh)
  let S := H.support.filter fun E => 0 < H E ∧ α ∈ ConeOn π (closure {a.f E.val})
  let ratio := fun E => (1-G E) / H E
  obtain ⟨Q, hQ⟩ := (a.primeOver hx P).exists
  have hHQ : H Q = 1 := by
    rw [pullPush a hx hw hP hh P Q hQ]
    simp [Prime.divisor]
  have hGQ : G Q = B P := by
    have hq' := pullPush a hx hw h.2.1.2.2 hg P Q hQ
    rw [Finsupp.add_apply, Finsupp.add_apply, hpush P Q hQ] at hq'
    exact add_left_cancel hq'
  have hQS : Q ∈ S := Finset.mem_filter.mpr
    ⟨Finsupp.mem_support_iff.mpr (by rw [hHQ]; exact one_ne_zero),
      by rw [hHQ]; exact one_pos, by rw [hQ]; exact hcone⟩
  obtain ⟨E, hE, hmin⟩ := S.exists_min_image ratio ⟨Q, hQS⟩
  obtain ⟨_, he', hcentre⟩ := Finset.mem_filter.mp hE
  obtain ⟨b, hb'⟩ := hGR E
  obtain ⟨l, hl'⟩ := Session5.ratOfCanonical hl E
  obtain ⟨m, hm⟩ := hHR E
  let c : ℚ := (1-(b-l))/m
  have hrat : (c : ℝ) = ratio E := by
    rw [Finsupp.add_apply, hl'] at hb'
    simp only [c, ratio, Rat.cast_div, Rat.cast_sub, Rat.cast_one, hm,
      show G E = (b : ℝ) - l by linarith]
  have hpos : 0 ≤ (c : ℝ) := hrat.symm ▸ div_nonneg (sub_nonneg.mpr (hbnd E)) he'.le
  have hle : (c : ℝ) ≤ 1 - B P := by
    rw [hrat]
    simpa [ratio, hGQ, hHQ] using hmin Q hQS
  have hval : G E + (c : ℝ) * H E = 1 := by
    rw [hrat, show ratio E = (1 - G E) / H E from rfl, div_mul_cancel₀ _ he'.ne']
    ring
  have hcrep : PullsTo a (K+(B+(c : ℝ) • P.divisor)) (L+(G+(c : ℝ) • H)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hg hh (c : ℝ)
  refine ⟨c, ⟨W,hw,a,E⟩, by exact_mod_cast hpos, hle, ⟨L,hl,hpush,?_⟩, hcentre, ?_⟩
  · have hEq : 1 + L E - 0 = (L + (G + (c : ℝ) • H)) E := by
      simp [hval, add_comm]
    rw [hEq]
    exact hcrep E
  intro Z hz hi hz' hcone'
  have hx' : hi.genericPoint ∈ Z := (hi.isGenericPoint_genericPoint hz).mem
  have hsub : SubPair K (B+(c : ℝ) • P.divisor) :=
    ⟨hx, h.2.1.2.1, realCartierOfFactorial hq _⟩
  obtain ⟨F, hF, hmem⟩ := nonLocusOnResolution hsub a hw hl hpush hcrep (hsnc _) (hz' hx')
  have hinc : Z ⊆ closure {a.f F.val} := by
    rw [← hi.closure_genericPoint hz]
    exact closure_minimal (Set.singleton_subset_iff.mpr hmem) isClosed_closure
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hF
  have hFH : 0 < H F := by
    by_contra! hn
    linarith [hbnd F, mul_nonpos_of_nonneg_of_nonpos hpos hn]
  have hFS : F ∈ S := Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hFH.ne',
    hFH, Session1.cone_on_mono hinc hcone'⟩
  have hlt : ratio F < (c : ℝ) := (div_lt_iff₀ hFH).mpr (by linarith)
  exact (hmin F hFS).not_gt (hlt.trans_eq hrat)

end BCHM.Session4
end
end
