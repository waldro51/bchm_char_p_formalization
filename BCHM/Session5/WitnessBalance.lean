module

public import BCHM.Session5.Relative
public import BCHM.Session5.DesModels
import Mathlib.Tactic.Abel

/-! The two estimates used to move the constructed boundary to the
later model. All computations here are on a single common resolution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.NV.Balance
variable {k : Type u} [Field k] {X Y U : Variety k} {π : X.S ⟶ U.S}
  {a : Modification Y X} {D E : Divisor X} {G H : Divisor Y}

theorem add (hd : PullsTo a D G) (he : PullsTo a E H) : PullsTo a (D+E) (G+H) := by
  simpa only [one_smul] using pullbackLinear a _ _ _ _ hd he 1

theorem sub (hd : PullsTo a D G) (he : PullsTo a E H) : PullsTo a (D-E) (G-H) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using pullbackLinear a _ _ _ _ hd he (-1)

theorem scale (hd : PullsTo a D G) (t : ℝ) : PullsTo a (t • D) (t • G) := by
  have h := sub (pullbackLinear a _ _ _ _ hd hd t) hd
  simpa only [add_sub_cancel_left] using h

theorem weighted {n : ℕ} {m : Fin n → ℝ} {T : Fin n → Divisor X}
    {A F : Fin n → Divisor Y} (h : ∀ j, PullsTo a (T j) (A j + F j)) :
    PullsTo a (∑ j, m j • T j) ((∑ j, m j • A j) + ∑ j, m j • F j) := by
  simpa only [smul_add,Finset.sum_add_distrib] using pullsSum a h m Finset.univ

theorem bound {n : ℕ} (m t : Fin n → ℝ) (ε : ℝ)
    (hm : ∀ j, 0 < m j) (hc : (∑ j, m j * t j) < ε)
    {F : Fin n → Divisor X} {L T A R : Divisor X} (hr : 0 ≤ R)
    (hb : ∀ j, L + F j ≤ T - A + t j • R) :
    (∑ j, m j) • L + (∑ j, m j • F j) ≤ (∑ j, m j) • (T-A) + ε • R := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => smul_le_smul_of_nonneg_left (hb j) (hm j).le)
  simp only [smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul] at hs
  exact hs.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right hc.le hr))

theorem upper (m : ℝ) (Γ H N L E F J P T A R : Divisor X)
    (he : 0 ≤ T-A) (h : m • (L-E) + F ≤ m • (T-A) + R) :
    Γ - H + (N + m • L + F + J + P) - m • E - (m+1) • (T-A) ≤
      Γ - H + N + R + J + P := by
  have hd : m • (T-A) ≤ (m+1) • (T-A) := by
    rw [add_smul,one_smul]
    exact le_add_of_nonneg_right he
  rw [smul_sub] at h
  apply sub_le_iff_le_add.mpr
  have h' := add_le_add_left (h.trans (add_le_add hd le_rfl)) (Γ - H + N + J + P)
  convert h' using 1 <;> abel

theorem relation (m : ℝ) (L Γ H N B E F J P T A G Q : Divisor X)
    (ht : RelLinEq π (L + Γ - H + N + m • (B-E) + (Q+F) + G) ((m+1) • T))
    (hj : RelLinEq π J (G + (Q-P))) :
    RelLinEq π (L + (Γ - H + (N + m • B + F + J + P) - m • E - (m+1) • (T-A)))
      ((m+1) • A) := by
  apply (ht.add hj).congrDiff
  simp only [smul_sub]
  abel

end BCHM.NV.Balance
end
