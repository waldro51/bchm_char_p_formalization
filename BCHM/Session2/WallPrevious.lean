module

public import BCHM.Session2.WallIndex
import BCHM.Session2.CutPoint
import BCHM.Session2.Residues
import BCHM.Session2.LocalOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.Primitive
import BCHM.Session2.PencilField
import BCHM.Session2.PencilTerm
import Mathlib.Tactic.LinearCombination
import BCHM.Session1.FrameRelations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! A second order test at the preceding label. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}

variable (T : Joint C R p o) {j : Fin r}

theorem beforeOfPoint (hj : j.succ = o.castSucc) (y : R.Y.S) (hb : p.f y = C.x)
    (hl : (R.E j.castSucc).val ⤳ y) (hr : (R.E j.succ).val ⤳ y) :
    Nonempty (Neighbor T j.castSucc) := by
  rw [hj] at hr
  refine ⟨⟨y,hb,hr,hl,?_,fun Q hQ he hn i l => ?_⟩⟩
  · rw [← hj]
    have h := F.regular j
    have e : det (F.v j.succ) (F.v j.castSucc) = -1 := by
      unfold det at *
      linear_combination -h
    rw [e]
    norm_num
  have h0 (w) : R.E w ≠ Q := by
    intro e
    have hmem : (R.E w).val ⤳ y := by rw [e];exact hQ
    have h₁ : ¬ j.castSucc.val+1 < w.val :=
      fun h => Set.disjoint_left.mp (R.apart _ _ h) hl.mem_closure hmem.mem_closure
    have h₂ : ¬ w.val+1 < o.castSucc.val :=
      fun h => Set.disjoint_left.mp (R.apart _ _ h) hmem.mem_closure hr.mem_closure
    have h₃ := congrArg Fin.val hj
    have h : w.val = j.castSucc.val ∨ w.val = o.castSucc.val := by
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega
    rcases h.imp Fin.ext Fin.ext with rfl|rfl
    · exact hn e
    exact he e
  have hp : p.f Q.val ⤳ C.x := by rw [← hb]; exact hQ.map p.f.continuous
  have ht := parameterOrder p C.avoids.1 C.divt T.start.first Q hp
  have hu := parameterOrder p C.avoids.2 C.divu T.start.second Q hp
  simp [FanModel.total,FanBase.second,Finsupp.finsetSum_apply,Prime.divisor,h0] at ht hu
  unfold ord at ht hu
  rw [mon,ord,Scheme.ord_mul (pow_ne_zero _ ((map_ne_zero _).mpr C.divt.1))
    (pow_ne_zero _ ((map_ne_zero _).mpr C.divu.1)),Scheme.ord_pow,Scheme.ord_pow,ht,hu]
  simp

theorem before [IsAlgClosed k] (hj : j.succ = o.castSucc) :
    Nonempty (Neighbor T j.castSucc) := by
  obtain ⟨y,hb,hl,hr⟩ := adjacent T.start j
  exact T.beforeOfPoint hj y hb hl hr

theorem doubleIndex {f : X.F} (hj : j.succ = o.castSucc) (N : Neighbor T j.castSucc)
    {l m : ℕ} {c : ℕ → ℕ → G.G.F} (hf : Reg C.x f)
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2
      ((F.v o.castSucc).1*l+(F.v o.castSucc).2*m) f c)
    {a b : ℕ} (he : (F.v o.castSucc).1*a+(F.v o.castSucc).2*b =
      (F.v o.castSucc).1*l+(F.v o.castSucc).2*m) (hc : c a b ≠ 0) :
    ∃ z : ℤ, (l:ℤ)-a = (F.v o.castSucc).2*z ∧ (b:ℤ)-m = (F.v o.castSucc).1*z ∧
      ord (R.E o.succ) (p.pull f) - (((F.v o.succ).1*l+(F.v o.succ).2*m:ℕ):ℤ) ≤ z ∧
      z ≤ (((F.v j.castSucc).1*l+(F.v j.castSucc).2*m:ℕ):ℤ) - ord (R.E j.castSucc) (p.pull f) := by
  obtain ⟨z,h₁,h₂,h₃⟩ := T.rangeIndex hf h he hc
  refine ⟨z,h₁,h₂,h₃,?_⟩
  have ho := N.upperOrder hf h he hc
  have hd := F.regular j
  rw [hj,det] at hd
  push_cast at ho ⊢
  linear_combination ho - ((F.v j.castSucc).1:ℤ)*h₁ + ((F.v j.castSucc).2:ℤ)*h₂ - z*hd

end BCHM.Comparison.WallChart.Joint
end
