module

public import BCHM.Session2.WallScale
import BCHM.Session2.PencilTranscendence
import Mathlib.Tactic.Abel
import BCHM.Comparison
import BCHM.Session2.BundlePositive
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.InitialForm
import BCHM.Session2.Joint
import BCHM.Session2.LocalOrders
import BCHM.Session2.PencilTerm
import BCHM.Session2.LatticeDivisor
import BCHM.Session2.Residues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-! Polynomial expansion of a wall section on the chart at a positive interior label. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart.Joint
open Primitive Cuts
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {r : ℕ} {F : Fan r} {o : Fin r} {R : FanModel F W} {p : Modification R.Y X}
  {G : Cut C} {T : Joint C R p o} {ν : Normalization (R.E o.castSucc) Y}

namespace Coordinates
variable (L : Coordinates G T ν) {n : ℤ}

def Within (n : ℤ) (f : R.Y.F) : Prop :=
  ∃ s, RestrictsFunction ν.ι f s ∧ ∀ x ∈ L.U.U₀, Local (n • L.H) x (L.e s)

theorem withinZero (hr : RestrictsFunction ν.ι (0 : R.Y.F) (0 : Y.F)) :
    L.Within n 0 := ⟨_,hr,fun _ _ => .inl (map_zero _)⟩

theorem withinSum {ι : Type*} (s : Finset ι) {v : ι → R.Y.F}
    (h : ∀ i, L.Within n (v i)) : L.Within n (∑ i ∈ s, v i) := by
  choose w hw hl using h
  refine ⟨_,PencilExpansion.restrictSum s hw,fun x hx => ?_⟩
  rw [map_sum]
  exact localSum L.U.normal s _ (fun i => hl i x hx)

theorem withinTerm [IsAlgClosed k] (hc : Retained C) (hg : G.Valid)
    {f : X.F} {l m : ℕ} {c : ℕ → ℕ → G.G.F}
    (hf : f ∈ Sections (Weight C (n+l) m))
    (ho : (((F.v o.succ).1*l+(F.v o.succ).2*m:ℕ):ℤ) ≤ ord (R.E o.succ) (p.pull f))
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2
      ((F.v o.castSucc).1*l+(F.v o.castSucc).2*m) f c)
    (i j : ℕ) {w : X.F} (hw : G.reduces w (c i j))
    (hlo : (F.v o.castSucc).1*i+(F.v o.castSucc).2*j <
      (F.v o.castSucc).1*l+(F.v o.castSucc).2*m → w = 0) :
    L.Within n (p.pull w * (mon C p i j / mon C p l m)) := by
  rcases lt_or_ge ((F.v o.castSucc).1*i+(F.v o.castSucc).2*j)
    ((F.v o.castSucc).1*l+(F.v o.castSucc).2*m) with hl|hl
  · rw [hlo hl,map_zero,zero_mul]
    exact L.withinZero ⟨0,map_zero _,map_zero (ν.ι.stalkMap _).hom⟩
  let v := mon C p i j / mon C p l m
  have hv := div_ne_zero (mon_ne C p i j) (mon_ne C p l m)
  have he : ord (R.E o.castSucc) v = (((F.v o.castSucc).1*i+(F.v o.castSucc).2*j:ℕ):ℤ) -
      (((F.v o.castSucc).1*l+(F.v o.castSucc).2*m:ℕ):ℤ) := by
    rw [show ord (R.E o.castSucc) v = ord (R.E o.castSucc) (mon C p i j) -
      ord (R.E o.castSucc) (mon C p l m) from Scheme.ord_div _ (mon_ne C p i j) (mon_ne C p l m),
      ofLabel T.start,ofLabel T.start]
  rcases hl.eq_or_lt with h'|ht
  · by_cases hzero : c i j = 0
    · have := primeDVR T.start.normal (R.E o.castSucc)
      obtain ⟨u,hu⟩ := restrictOfReg ν (show Reg (R.E o.castSucc).val v from
        (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (by change 0 ≤ ord (R.E o.castSucc) v;omega))
      exact ⟨_,restrictMul (L.res hw) hu,fun _ _ => .inl (by simp [hzero])⟩
    obtain ⟨z,h₁,h₂,h₃⟩ := T.rangeIndex (InitialForm.wtReg hf) h h'.symm hzero
    obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
    have heq : mon C p i j / mon C p l m = variableOn T ^ d := by
      rw [← zpow_natCast,variableOn,map_div₀,map_pow,map_pow]
      exact PencilExpansion.quotient ((map_ne_zero _).mpr C.divt.1) ((map_ne_zero _).mpr C.divu.1) h₁ h₂
    have hs := weightedCoefficient G hc hg _ _ _ T.pos.1 T.pos.2 _ _ _ hf c h i j h'.symm
    have ha : (n + l - (i:ℤ)) • G.H + ((m:ℤ) - j) • G.Q =
        n • G.H + d • twist G F o := by
      rw [add_sub_assoc,h₁,show (m:ℤ)-j = -((j:ℤ)-m) by omega,h₂,add_smul,neg_smul,
        twist,smul_sub,← mul_smul,← mul_smul,add_assoc]
      simp only [sub_eq_add_neg,← Nat.cast_mul,natCast_zsmul,mul_comm]
    rw [ha] at hs
    rw [heq]
    refine ⟨_,restrictMul (L.res hw) (restrictPow L.root _),fun x hx => ?_⟩
    rw [map_mul,map_pow,L.coeff,L.var]
    exact L.localTerm hx hs
  have hr := (restrictZeroIff T.start.normal ν hv).mpr
    (show 1 ≤ ord (R.E o.castSucc) v by omega)
  exact ⟨_,restrictMul (L.res hw) hr,fun _ _ => .inl (by simp)⟩

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
