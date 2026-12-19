module

public import BCHM.Session1.SystemsOrders
import Mathlib.Topology.Order.IsLUB
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! Uniform gaps for the two kinds of point-program thresholds.
The maximizing test exists whenever increasing the system weight can
make the test fail. No attainment of the descendant supremum is needed. -/

@[expose] public noncomputable section
open AlgebraicGeometry TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Bounded
variable {n p l : ℕ} {w : Fin n → ℝ} {c t : ℝ}

/-- An ascending chain condition gives a gap immediately to the left
of an arbitrary positive real number, attained or otherwise. -/
theorem acc_gap {S : Set ℝ} (hc : 0 < c)
    (hacc : ∀ f : ℕ → ℝ, (∀ j, f j ∈ S) → ¬StrictMono f) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < c ∧ ∀ s ∈ S, c-ρ < s → c ≤ s := by
  by_contra! h
  let W := S ∩ Set.Iio c
  have hW (y : ℝ) (hy : y < c) : ∃ z ∈ W, y < z := by
    let ρ := min (c/2) (c-y)
    have hρ : 0 < ρ := lt_min (half_pos hc) (sub_pos.mpr hy)
    obtain ⟨z,hz,hz',hz''⟩ := h ρ hρ ((min_le_left _ _).trans_lt (half_lt_self hc))
    exact ⟨z,⟨hz,hz''⟩,lt_of_le_of_lt (by linarith only [show ρ ≤ c-y from min_le_right _ _]) hz'⟩
  have hsup : IsLUB W c := by
    refine ⟨fun z hz => hz.2.le, fun y hy => le_of_not_gt fun h => ?_⟩
    obtain ⟨z,hz,hz'⟩ := hW y h
    exact hz'.not_ge (hy hz)
  obtain ⟨z,hz,-⟩ := hW 0 hc
  obtain ⟨f,hf,_,_,hmem⟩ :=
    hsup.exists_seq_strictMono_tendsto_of_notMem (fun h => lt_irrefl _ h.2) ⟨z,hz⟩
  exact hacc f (fun j => (hmem j).1) hf

namespace SystemGap
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k}
    {K B : Divisor X} {M : Fin (n+1) → Mark X}

private theorem condition (h : RationalPair K B) (h0 : TestSystems K B M (Fin.cons 0 w) true)
    (s : ℝ) :
    TestSystems K B M (Fin.cons s w) false ↔
      ∀ (Y : Variety k), IsNormal Y.S → ∀ (a : Modification Y X) (E : Prime Y)
        (d : ℝ) (v : Fin (n+1) → ℝ), LogDiscrepancy a K B E d →
        (∀ i, MarkOrder a E (M i) (v i)) →
        s * v 0 + ∑ j, w j * v j.succ ≤ d := by
  constructor
  · intro ht Y hy a E d v hd hv
    obtain ⟨d',v',hd',hv',he⟩ := ht Y hy a E
    have hu : v' = v := funext fun i => (hv' i).unique h.1.1.1 hy (hv i)
    rw [hu,discUnique h.1.1 hy hd' hd] at he
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,↓reduceIte] using he
  · intro ht Y hy a E
    obtain ⟨d,v,hd,hv,_⟩ := h0 Y hy a E
    refine ⟨d,v,hd,hv,?_⟩
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,↓reduceIte]
      using ht Y hy a E d v hd hv

theorem maximum (h : RationalPair K B) (h0 : TestSystems K B M (Fin.cons 0 w) true)
    (ht : 0 < t) (hs : TestSystems K B M (Fin.cons t w) false)
    (bad : ∃ d : ℝ, 0 ≤ d ∧ ¬TestSystems K B M (Fin.cons d w) false) :
    ∃ r ≥ t, IsGreatest {s : ℝ | 0 ≤ s ∧ TestSystems K B M (Fin.cons s w) false} r := by
  let S := {s : ℝ | 0 ≤ s ∧ TestSystems K B M (Fin.cons s w) false}
  obtain ⟨d,_,hd⟩ := bad
  have hb : BddAbove S := by
    refine ⟨d,fun s hs => le_of_not_gt fun he => hd (hs.2.decrease h.1.1.1 ?_)⟩
    intro i
    cases i using Fin.cases <;> simp [he.le]
  have hm : t ≤ sSup S := le_csSup hb (show t ∈ S from ⟨ht.le,hs⟩)
  refine ⟨sSup S,hm,⟨ht.le.trans hm,(condition h h0 _).mpr ?_⟩,fun _ hs => le_csSup hb hs⟩
  intro Y hy a E d v hd hv
  have hall (s : ℝ) (hS : s ∈ S) := (condition h h0 s).mp hS.2 Y hy a E d v hd hv
  rcases ((hv 0).nonneg h.1.1.1 hy).eq_or_lt with hzero|hpos
  · simpa only [← hzero,mul_zero] using hall t ⟨ht.le,hs⟩
  apply (le_sub_iff_add_le).mp
  apply (le_div_iff₀ hpos).mp
  exact csSup_le ⟨t,ht.le,hs⟩ fun s hS =>
    (le_div_iff₀ hpos).mpr (le_sub_iff_add_le.mpr (hall s hS))

/-- The same system can be used at the limiting coefficient. If the
limit is irrational, there is also a strictly larger valid coefficient. -/
theorem raise [CharP k p] (hc : 0 < c) {ρ : ℝ} (hρ : ρ < c)
    (hgap : ∀ s, SystemThreshold.{u} p l w s → c-ρ < s → c ≤ s)
    (hrat : ∀ s, SystemThreshold.{u} p l w s → ∃ q : ℚ, s = (q:ℝ))
    (hd : topologicalKrullDim X.S = l) (h : RationalPair K B)
    (hf : Fractions B (K+B) (fun i => (M i).G))
    (h0 : TestSystems K B M (Fin.cons 0 w) true)
    (ht : c-ρ < t) (hs : TestSystems K B M (Fin.cons t w) false) :
    TestSystems K B M (Fin.cons c w) false ∧
      ((¬∃ r : ℚ, c = r) → ∃ d > c, TestSystems K B M (Fin.cons d w) false) := by
  by_cases bad : ∃ d : ℝ, 0 ≤ d ∧ ¬TestSystems K B M (Fin.cons d w) false
  · obtain ⟨s,hst,hmax⟩ := maximum h h0 ((sub_pos.mpr hρ).trans ht) hs bad
    have hs' : SystemThreshold.{u} p l w s :=
      ⟨k,inferInstance,inferInstance,inferInstance,X,K,B,M,hd,h,hf,h0,hmax⟩
    have hle := hgap _ hs' (ht.trans_le hst)
    refine ⟨hmax.1.2.decrease h.1.1.1 ?_,fun hirr => ⟨s,?_,hmax.1.2⟩⟩
    · intro i
      cases i using Fin.cases <;> simp [hle]
    · exact lt_of_le_of_ne hle fun he => hirr (he.symm ▸ hrat s hs')
  push Not at bad
  exact ⟨bad _ hc.le,fun _ => ⟨c+1,lt_add_one _,bad _ (by linarith)⟩⟩

end SystemGap
end BCHM.Graphs
end
