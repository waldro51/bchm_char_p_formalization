module

public import BCHM.Session5.WitnessData
import BCHM.Session5.MovConvergence
import BCHM.Session5.MovVolume
import BCHM.Session5.PartsComparison
import Mathlib.Tactic.Linarith

/-! Approximate all coordinates to order smaller than the cost, then choose
a common sequence of sufficiently late traces. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Filter TopologicalSpace Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.NV.FreeLimit
open Session1
variable {k : Type u} [Field k] {X U Z V Y : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
  {S : MovingSequence P} {Q : MapGraph π} (D : FreeLimit S Q)

theorem rationalApproximation {B : Divisor V} (hb : RCartier B)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ i, 0 < t i) :
    ∃ A, Approximates t B A := by
  obtain ⟨r,c,F,hF,rfl⟩ := hb
  have h (i : ℕ) (j : Fin r) : ∃ q : ℚ, c j < (q : ℝ) ∧ (q : ℝ) < c j + t i * t i :=
    exists_rat_btwn (lt_add_of_pos_right _ (mul_pos (hp i) (hp i)))
  choose q hq hq' using h
  let A (i : ℕ) := ∑ j, (q i j : ℝ) • F j
  refine ⟨A,fun i => ?_,r,F,fun i j => (q i j : ℝ) - c j,hF,fun i => ?_,fun j => ?_⟩
  · obtain ⟨N,l,hN,hl⟩ := rationalRealMultiple (fun j => (q i j : ℝ)) (fun j => ⟨q i j,rfl⟩)
    have e : N • A i = ∑ j, l j • F j := by
      unfold A
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hl,Int.cast_smul_eq_zsmul]
    refine ⟨N,hN,?_⟩
    rw [e]
    exact Comparison.cartierSum _ _ fun j => Comparison.cartierInt (hF j) _
  · simp only [sub_smul,Finset.sum_sub_distrib,A,add_sub_cancel]
  · refine squeeze_zero (fun i => div_nonneg (sub_nonneg.mpr (hq i j).le) (hp i).le)
      (fun i => (div_le_iff₀ (hp i)).mpr ?_) ht
    linarith [hq' i j]

theorem selectSeries {A : Divisor D.W} {H G : Divisor D.V}
    (ha : VeryAmple A) (hh : VeryAmple H) (hg : Cartier G) (he : 0 ≤ G)
    (B : ℕ → Divisor D.V) (hB : Approximates S.t D.B B)
    (hc : ∀ᶠ i in atTop, ∀ᶠ s in atTop, ∃ L : Parts (B i + S.t i • G),
      Compares D.g A D.E (B i) G (D.system s) (S.t i) L) : Nonempty D.Series := by
  obtain ⟨R,hR,hr⟩ := uniformCoefficientBound D.L.N D.L.limit D.convergence
  obtain ⟨a,h⟩ := eventually_atTop.mp hc
  have hchoose (j : ℕ) : ∃ s, ∃ L : Parts (B (j+a) + S.t (j+a) • G),
      j ≤ s ∧ Compares D.g A D.E (B (j+a)) G (D.system s) (S.t (j+a)) L ∧
        D.L.limit - D.L.N s ≤ S.t (j+a) • R := by
    obtain ⟨s,⟨L,hL⟩,hs,hr'⟩ := ((h (j+a) (Nat.le_add_left _ _)).and
      ((eventually_ge_atTop j).and (hr _ (S.T (j+a)).pos D.L.eff))).exists
    exact ⟨s,L,hs,hL,hr'⟩
  choose s L hs hL hr' using hchoose
  have ht := tendsto_add_atTop_nat a
  obtain ⟨hq,r,F,c,hF,hc,ht'⟩ := hB
  exact ⟨⟨A,H,G,R,ha,hh,hg,he,hR,fun j => S.t (j+a),S.tends.comp ht,
    fun j => (S.T (j+a)).pos,fun j => S.rational (j+a),s,hs,fun j => B (j+a),
    ⟨fun j => hq (j+a),r,F,fun j => c (j+a),hF,fun j => hc (j+a),fun j => (ht' j).comp ht⟩,
    L,hL,hr'⟩⟩

end BCHM.NV.FreeLimit
end
