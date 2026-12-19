module

public import BCHM.Session3.GStepsLeadingIdeal
import BCHM.Session3.GStepsBalanced
import BCHM.GraphsSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strictly overbalanced leading sections satisfy the supporting
inequality. This includes arbitrary extra shifts from the complement
ring. A rational decrease reduces lc to klt before balancing. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Inversion Comparison Bounded
variable {k : Type u} [Field k] {T : Variety k} {Y : Chart T}
    {p n : ℕ} {C : ChartFrame Y} {V : Target C.setup}

attribute [local instance] Variety.scalars

variable [IsAlgClosed k] [CharP k p] {u : T.F → ℝ}

def Inverts (C : ChartFrame Y) : Prop :=
  ∀ D, 0 ≤ D → RationalDiv D → D Y.S = 0 → ∀ Θ,
      IsDifferent C.N Y.K D C.R.K Θ → KltPair C.R.K Θ →
      Along Y.K (Y.S.divisor+D) Y.S.locus true

private theorem corrected_bound (hp : p.Prime)
    {g : Fin n → T.F} {D : Fin n → Divisor Y.Y} {w : Fin n → ℝ}
    (hQ : Y.Q u 1) (hx : ∀ x, Center Y.Y (u ∘ Y.ι.symm) x → x ∈ Y.S.locus) (hc : NonnegativeOn Y.C u)
    (hD : ∀ i, Residual Y (g i) (D i))
    {f : T.F} {L : Divisor Y.Y} {b : ℚ}
    (hb : 0 < b) (hf : f ∈ Y.C) (hL : Residual Y f L)
    (he : (∑ i, w i*Y.v (g i)) + (b:ℝ)*Y.v f = Y.q)
    (ha : Along Y.K (Y.S.divisor + (∑ i, w i • D i) + (b:ℝ) • L) Y.S.locus true) :
    ∑ i, w i*u (g i) ≤ 1 := by
  have h := (Y.q_iff u 1).mp hQ
  obtain ⟨hw,x,hx'⟩ := h.2.1
  have hmem := hx x hx'
  have hu : Value (u ∘ Y.ι.symm) (L + Y.v f • Y.S.divisor) (u f) := by
    simpa only [Fin.sum_univ_one,one_smul,one_mul] using
      Y.residual_value hx' (fun _ : Fin 1 => f) (fun _ => L) (fun _ => 1) (fun _ => hL)
  have hv : Value (u ∘ Y.ι.symm)
      (Y.S.divisor + (∑ i, w i • D i) + (b:ℝ) • L - Y.bareBoundary)
      ((∑ i, w i * u (g i)) + (b:ℝ)*u f) := by
    convert (Y.residual_value hx' g D w hD).plus hw (hu.boundary_smul (b:ℝ)) using 1
    ext P
    simp only [Chart.bareBoundary,Finsupp.sub_apply,Finsupp.smul_apply,
      Finsupp.add_apply,smul_eq_mul,← he]
    ring
  have htest := ha.pair_nonneg hp (h.shift_factorial Y.data.1 hv) hx' hmem
  exact (le_add_of_nonneg_right (mul_nonneg (Rat.cast_nonneg.mpr hb.le) (hc f hf))).trans
    (sub_nonneg.mp htest)

set_option maxHeartbeats 1100000 in
theorem Transform.support_klt (hp : p.Prime) (hc : FullComparison p V)
    (R : Transform V) {Λ : Divisor V.T}
    (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q) (invert : Inverts C)
    (hQ : Y.Q u 1) (hx : ∀ x, Center Y.Y (u ∘ Y.ι.symm) x → x ∈ Y.S.locus) (hu : NonnegativeOn Y.C u)
    (g : Fin n → T.F) (w : Fin n → ℚ)
    (hg : ∀ i, g i ∈ Y.C ∧ g i ≠ 0 ∧ 0 ≤ w i)
    (hs : (Y.q:ℝ) < ∑ i, (w i:ℝ)*Y.v (g i))
    (hk : KltPair V.K.K (Λ + ∑ i, (w i:ℝ) • R.G (g i))) :
    ∑ i, (w i:ℝ) * u (g i) ≤ 1 := by
  let D i := R.M (g i)
  have hD (i) : Residual Y (g i) (D i) := R.residual _ (hg i).1 (hg i).2.1
  choose J _ _ hJ using fun i => restrict_effective Y.data.2.1.1.2.1.1 C.N
    (Y.data.1 _ (residual_integral (hD i)).2) (hD i).1 (residual_integral (hD i)).1
  have hpr := proper_sum (fun i => proper_smul (hJ i) (w i:ℝ)) Finset.univ
  have he := Related.sum Finset.univ fun i =>
    (R.compatible (hg i).1 (hD i) (hJ i)).smul (w i:ℝ)
  simp only [mul_neg,Finset.sum_neg_distrib] at he
  let θ : ℚ := (∑ i, w i * ord Y.S (Y.ι (g i))) - Y.q
  have ht : (θ:ℝ) = (∑ i, (w i:ℝ)*Y.v (g i))-Y.q := by simp [θ,Chart.v]
  have hd : 0 ≤ ∑ i, (w i:ℝ) • D i := Finset.sum_nonneg fun i _ =>
    smul_nonneg (Rat.cast_nonneg.mpr (hg i).2.2) (hD i).1
  have hr : RationalDiv (∑ i, (w i:ℝ) • D i) := by
    intro P
    choose z hz using fun i => (residual_integral (hD i)).2 P
    exact ⟨∑ i, w i*z i,by simp [Finsupp.sum_apply,Finset.sum_apply',hz]⟩
  have hz : (∑ i, (w i:ℝ) • D i) Y.S = 0 := weighted_zero w hD
  obtain ⟨f,L,b,hb,hf,-,hL,he',ha⟩ :=
    correct_row hp hc hgraph invert hd hr hz hpr he hk ht hs
  exact corrected_bound hp hQ hx hu hD hb hf hL he' ha

theorem Transform.support (hp : p.Prime) (hc : FullComparison p V)
    (R : Transform V) {Λ : Divisor V.T} (hΛ : RationalPair V.K.K Λ)
    (hgraph : Related V (C.R.K+C.Δ) (V.K.K+Λ) Y.q) (invert : Inverts C)
    (hQ : Y.Q u 1) (hx : ∀ x, Center Y.Y (u ∘ Y.ι.symm) x → x ∈ Y.S.locus) (hu : NonnegativeOn Y.C u)
    (g : Fin n → T.F) (w : Fin n → ℚ)
    (hg : ∀ i, g i ∈ Y.C ∧ g i ≠ 0 ∧ 0 ≤ w i)
    (hs : (Y.q:ℝ) < ∑ i, (w i:ℝ)*Y.v (g i))
    (hk : LC V.K.K (Λ + ∑ i, (w i:ℝ) • R.G (g i))) :
    ∑ i, (w i:ℝ) * u (g i) ≤ 1 := by
  by_contra! h
  have hq : 0 < (Y.q:ℝ) := Rat.cast_pos.mpr Y.slope.1
  have h₁ := hq.trans hs
  have h₂ := zero_lt_one.trans h
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn
    (max_lt ((div_lt_one h₁).mpr hs) ((div_lt_one h₂).mpr h))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp ht
  have ht₀ := (div_pos hq h₁).trans ha
  let a i := t*w i
  have ha₀ (i) : 0 ≤ a i := mul_nonneg (Rat.cast_pos.mp ht₀).le (hg i).2.2
  have hk' : KltPair V.K.K (Λ + ∑ i, (a i:ℝ) • R.G (g i)) := by
    refine dilute hΛ (fun i => R.positive _ (hg i).1 (hg i).2.1)
      (fun i => qCartierReal (R.shift _ (hg i).1 (hg i).2.1).1) hk
      (fun i => Rat.cast_nonneg.mpr (ha₀ i)) ?_ ?_
    · intro i
      rw [show a i = t*w i from rfl,Rat.cast_mul]
      exact mul_le_of_le_one_left (Rat.cast_nonneg.mpr (hg i).2.2) ht'.le
    · intro i hi
      have hw := (hg i).2.2.lt_of_ne (by
        intro e
        simp [a,← e] at hi)
      rw [show a i = t*w i from rfl,Rat.cast_mul]
      exact mul_lt_of_lt_one_left (Rat.cast_pos.mpr hw) ht'
  apply ((div_lt_iff₀ h₂).mp hb).not_ge
  have hs' := (div_lt_iff₀ h₁).mp ha
  rw [Finset.mul_sum] at hs' ⊢
  simpa only [a,Rat.cast_mul,mul_assoc] using
    R.support_klt hp hc hgraph invert hQ hx hu g a
      (fun i => ⟨(hg i).1,(hg i).2.1,ha₀ i⟩)
      (by simpa only [a,Rat.cast_mul,mul_assoc] using hs') hk'

end BCHM.Graphs.SystemGap
end
