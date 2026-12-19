module

public import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Session4
variable {k : Type u} [Field k] {X W : Variety k} {K : Divisor X}

/-- A rational divisor in a multiplicative interval has precisely the
prescribed support, even when some coefficients vanish. -/
theorem rationalBetween (B : Divisor X) (he : 0 ≤ B) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) :
    ∃ D : Divisor X, RationalDiv D ∧ 0 ≤ D ∧ D.support = B.support ∧
      s • B ≤ D ∧ D ≤ t • B := by
  have hex (P : Prime X) : ∃ q : ℚ, s * B P ≤ q ∧ (q : ℝ) ≤ t * B P := by
    rcases (show 0 ≤ B P from he P).eq_or_lt with h | h
    · exact ⟨0, by simp [← h]⟩
    obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right hst h)
    exact ⟨r, h₁.le, h₂.le⟩
  choose q hq using hex
  have hzero (P : Prime X) : (q P : ℝ) ≠ 0 ↔ P ∈ B.support := by
    rw [Finsupp.mem_support_iff]
    have hh := hq P
    constructor
    · intro h h'
      simp only [h', mul_zero] at hh
      exact h (le_antisymm hh.2 hh.1)
    · intro h
      exact (lt_of_lt_of_le (mul_pos hs (lt_of_le_of_ne (he P) h.symm)) hh.1).ne'
  let D : Divisor X := ⟨B.support, fun P => (q P : ℝ), fun P => (hzero P).symm⟩
  exact ⟨D, fun P => ⟨q P, rfl⟩, fun P => (mul_nonneg hs.le (he P)).trans (hq P).1, rfl,
    fun P => (hq P).1, fun P => (hq P).2⟩

theorem upperPerturbation (G H : Divisor W) :
    ∃ t : ℝ, 0 < t ∧ ∀ E, G E < 1 → G E + t * H E < 1 := by
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ E ∈ H.support, G E < 1 → G E + t * H E < 1 := by
    refine (eventually_all_finset _).mpr fun E _ => ?_
    by_cases h : G E < 1
    · have hc : Continuous (fun t : ℝ => G E + t * H E) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have h' := (hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0 : ℝ)))).eventually
          (gt_mem_nhds (show G E + 0 * H E < 1 by simpa using h))
      exact h'.mono fun t ht _ => ht
    exact Eventually.of_forall fun t h' => (h h').elim
  obtain ⟨t, ht, h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ev).exists
  refine ⟨t, ht, fun E hE => ?_⟩
  by_cases he : E ∈ H.support
  · exact h E he hE
  simpa [Finsupp.notMem_support_iff.mp he] using hE

/-- The crepant boundary at zero is strictly below one. This gives
a positive slope at each coefficient already at least one. Two small
scalar increases sandwich a rational choice on the base. -/
theorem strictPerturbation [IsAlgClosed k] (hx : QFactorial X) (hk : KltPair K 0)
    (B : Divisor X) (he : 0 ≤ B) (a : Modification W X) (hw : IsNormal W.S)
    (K' B' : Divisor W) (hK : IsCanonical K') (hpush : PushesTo a K' K)
    (h : PullsTo a (K+B) (K'+B')) :
    ∃ (D : Divisor X) (G : Divisor W), RationalDiv D ∧ 0 ≤ D ∧ D.support = B.support ∧
      PullsTo a (K+D) (K'+G) ∧ ∀ E, (1 ≤ B' E ↔ 1 < G E) ∧ G E ≠ 1 := by
  have hn := hk.1.1
  obtain ⟨H, hH, _, _⟩ := pullbackExists hn hw a B (realCartierOfFactorial hx _)
  have h0 : PullsTo a (K+0) (K'+(B'-H)) := by
    rw [add_zero, ← add_sub_assoc]
    simpa using pullsSub a h hH
  have hb := Klt.bound hk.1 hk.2.2 a hw _ _ hK hpush h0
  obtain ⟨t, ht, ht'⟩ := upperPerturbation B' H
  have hs := half_pos ht
  obtain ⟨D, hd, hd', hsup, hlo, hhi⟩ := rationalBetween B he (add_pos one_pos hs)
    (add_lt_add_right (half_lt_self ht) 1)
  obtain ⟨J, hJ, _, _⟩ := pullbackExists hn hw a (D-B) (realCartierOfFactorial hx _)
  refine ⟨D, B'+J, hd, hd', hsup, ?_, fun E => ?_⟩
  · simpa [add_assoc] using pullbackLinear a _ _ _ _ h hJ 1
  rw [add_smul, one_smul, add_comm B, ← le_sub_iff_add_le] at hlo
  rw [add_smul, one_smul, add_comm B, ← sub_le_iff_le_add] at hhi
  have h₁ : t / 2 * H E ≤ J E :=
    sub_nonneg.mp (((pullsSub a hJ (pullsSmul a hH (t / 2))) E).nonneg hn
      (sub_nonneg.mpr hlo))
  have h₂ : J E ≤ t * H E :=
    sub_nonneg.mp (((pullsSub a (pullsSmul a hH t) hJ) E).nonneg hn (sub_nonneg.mpr hhi))
  rw [Finsupp.add_apply]
  rcases le_or_gt 1 (B' E) with hh | hh
  · have hp : 0 < H E := by
      have hh' := hb E
      rw [Finsupp.sub_apply] at hh'
      linarith
    have hh' := lt_of_le_of_lt hh (lt_add_of_pos_right _ ((mul_pos hs hp).trans_le h₁))
    exact ⟨iff_of_true hh hh', hh'.ne'⟩
  · have hl := lt_of_le_of_lt (add_le_add_right h₂ (B' E)) (ht' E hh)
    exact ⟨iff_of_false hh.not_ge hl.not_gt, hl.ne⟩

end BCHM.Session4
end
end
