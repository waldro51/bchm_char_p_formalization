module

public import BCHM.Session2.WallField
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

/-! The order on the next label bounds every exponent in the initial form at a crossing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}

namespace Neighbor
variable {f : X.F} {w : Fin (r+1)} (N : Neighbor T w)
include N

theorem upperOrder {d : ℕ} {c : ℕ → ℕ → G.G.F}
    (hf : Reg C.x f)
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2 d f c)
    {i j : ℕ} (he : (F.v o.castSucc).1*i+(F.v o.castSucc).2*j = d) (hc : c i j ≠ 0) :
    ord (R.E w) (p.pull f) ≤ (((F.v w).1*i+(F.v w).2*j:ℕ):ℤ) := by
  have hh : ∃ u : ℕ, ∃ l m, (F.v o.castSucc).1*l+(F.v o.castSucc).2*m = d ∧
      c l m ≠ 0 ∧ (F.v w).1*l+(F.v w).2*m = u := ⟨_,i,j,he,hc,rfl⟩
  obtain ⟨l,m,hl,hcl,hmin⟩ := Nat.find_spec hh
  have hm : ∀ a b, (F.v o.castSucc).1*a+(F.v o.castSucc).2*b = d → c a b ≠ 0 →
      (F.v w).1*l+(F.v w).2*m ≤ (F.v w).1*a+(F.v w).2*b :=
    fun a b ha hb => hmin.le.trans (Nat.find_min' hh ⟨a,b,ha,hb,rfl⟩)
  obtain ⟨v,hv,hv₀,hE,hvan⟩ := N.isolate h hl hcl hm
  have hreg : Reg N.y (p.pull f) := by
    obtain ⟨z,rfl⟩ := hf
    exact ⟨_,(pull_at p _ N.base z).symm⟩
  have hN : ord (R.E w) v ≤ 0 := by
    by_contra! hpos
    have hv' : Reg N.y v := regOfLocal T.start.normal (.inr fun Q hq => by
      rw [Finsupp.zero_apply,add_zero]
      apply Int.cast_nonneg
      by_cases h₁ : R.E o.castSucc = Q
      · subst Q;omega
      by_cases h₂ : R.E w = Q
      · subst Q;omega
      have hb := nonnegative hreg hq
      rw [hv,ord,Scheme.ord_mul hv₀ (mon_ne C p l m)] at hb
      have hQ := N.off Q hq h₁ h₂ l m
      unfold ord at hQ ⊢
      omega)
    exact hvan (vanOfPrime T.start.normal N.right hv'
      ((atPrime T.start.normal hv₀).mpr (show 1 ≤ ord (R.E w) v by omega)))
  have hle := hm i j he hc
  rw [hv,ord,Scheme.ord_mul hv₀ (mon_ne C p l m)]
  have hQ := ofLabel T.start w l m
  unfold ord at hQ hN
  omega

end Neighbor

variable (T : Joint C R p o) {f : X.F}
include T

theorem rangeIndex {l m : ℕ} {c : ℕ → ℕ → G.G.F}
    (hf : Reg C.x f)
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2
      ((F.v o.castSucc).1*l+(F.v o.castSucc).2*m) f c)
    {i j : ℕ} (he : (F.v o.castSucc).1*i+(F.v o.castSucc).2*j =
      (F.v o.castSucc).1*l+(F.v o.castSucc).2*m) (hc : c i j ≠ 0) :
    ∃ z : ℤ, (l:ℤ)-i = (F.v o.castSucc).2*z ∧ (j:ℤ)-m = (F.v o.castSucc).1*z ∧
      ord (R.E o.succ) (p.pull f) - (((F.v o.succ).1*l+(F.v o.succ).2*m:ℕ):ℤ) ≤ z := by
  obtain ⟨z,h₁,h₂,h₃⟩ := indices o F he
  refine ⟨z,h₁,h₂,?_⟩
  have ho := T.after.upperOrder hf h he hc
  rw [h₃]
  push_cast at *
  linarith

end BCHM.Comparison.WallChart.Joint
end
