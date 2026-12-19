module

public import BCHM.Session2.WallFullTerm
public import BCHM.Session2.WallPrevious
import BCHM.Session1.FrameRelations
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

/-! A Laurent expansion with the exponents bounded on both sides by the adjacent labels. -/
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
variable (L : Coordinates G T ν) {n M N : ℤ} {w : Fin r}

theorem laurentTerm [IsAlgClosed k] (hc : Retained C) (hg : G.Valid)
    (hw' : w.succ = o.castSucc) (A : Neighbor T w.castSucc)
    {f : X.F} {l m : ℕ} {c : ℕ → ℕ → G.G.F}
    (hf : f ∈ Sections (Weight C (n+l) m))
    (ho : -N + (((F.v o.succ).1*l+(F.v o.succ).2*m:ℕ):ℤ) ≤ ord (R.E o.succ) (p.pull f))
    (hp : -M + (((F.v w.castSucc).1*l+(F.v w.castSucc).2*m:ℕ):ℤ) ≤ ord (R.E w.castSucc) (p.pull f))
    (h : Initial G (F.v o.castSucc).1 (F.v o.castSucc).2
      ((F.v o.castSucc).1*l+(F.v o.castSucc).2*m) f c)
    (i j : ℕ) {w : X.F} (hw : G.reduces w (c i j))
    (hlo : (F.v o.castSucc).1*i+(F.v o.castSucc).2*j <
      (F.v o.castSucc).1*l+(F.v o.castSucc).2*m → w = 0) :
    L.Laurent n M N (p.pull w * (mon C p i j / mon C p l m)) := by
  rcases lt_or_ge ((F.v o.castSucc).1*i+(F.v o.castSucc).2*j)
    ((F.v o.castSucc).1*l+(F.v o.castSucc).2*m) with hl|hl
  · rw [hlo hl,map_zero,zero_mul]
    exact L.laurentZero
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
      exact ⟨_,restrictMul (L.res hw) hu,fun _ => .inl (by simp [hzero])⟩
    obtain ⟨z,h₁,h₂,h₃,h₄⟩ := T.doubleIndex hw' A (InitialForm.wtReg hf) h h'.symm hzero
    have heq : mon C p i j / mon C p l m = variableOn T ^ z := by
      rw [variableOn,map_div₀,map_pow,map_pow]
      exact PencilExpansion.quotient ((map_ne_zero _).mpr C.divt.1) ((map_ne_zero _).mpr C.divu.1) h₁ h₂
    have hs := weightedCoefficient G hc hg _ _ _ T.pos.1 T.pos.2 _ _ _ hf c h i j h'.symm
    have ha : (n + l - (i:ℤ)) • G.H + ((m:ℤ) - j) • G.Q =
        n • G.H + z • twist G F o := by
      rw [add_sub_assoc,h₁,show (m:ℤ)-j = -((j:ℤ)-m) by omega,h₂,add_smul,neg_smul,
        twist,smul_sub,add_assoc]
      simp only [sub_eq_add_neg,mul_comm,mul_smul,natCast_zsmul,smul_comm z]
    rw [ha] at hs
    rw [heq]
    have hroot : RestrictsFunction ν.ι (variableOn T ^ z) (L.t ^ z) := by
      cases z with
      | ofNat u => simpa using restrictPow L.root u
      | negSucc u => simpa only [zpow_negSucc] using
          Session1.restrict_inv (restrictPow L.root (u+1)) (pow_ne_zero _ L.nz)
    refine ⟨_,restrictMul (L.res hw) hroot,?_⟩
    rw [map_mul,map_zpow₀,L.coeff,L.var]
    exact L.fullTerm (by omega) (by omega) hs
  have hr := (restrictZeroIff T.start.normal ν hv).mpr
    (show 1 ≤ ord (R.E o.castSucc) v by omega)
  exact ⟨_,restrictMul (L.res hw) hr,fun _ => .inl (by simp)⟩

theorem fullUpperOfNeighbor [IsAlgClosed k] (hc : Retained C) (hg : G.Valid) (hw : w.succ = o.castSucc) (B : Neighbor T w.castSucc) (n M N : ℤ)
    (f : X.F) (h : ∀ P : Prime X, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f:ℝ) + (n • C.P) P)
    (he : 0 ≤ ord (R.E o.castSucc) (p.pull f)) (hn : -N ≤ ord (R.E o.succ) (p.pull f))
    (hp : -M ≤ ord (R.E w.castSucc) (p.pull f)) :
    L.Laurent n M N (p.pull f) := by
  by_cases hf : f = 0
  · rw [hf,map_zero]
    exact L.laurentZero
  obtain ⟨l,m,hv⟩ := clear hf h
  let v := f * (C.t^l * C.u^m)
  have hv' : p.pull v = p.pull f * mon C p l m := by simp [v,mon]
  have hq (a : Fin (r+1)) {u : ℤ} (ha : u ≤ ord (R.E a) (p.pull f)) :
      u + (((F.v a).1*l+(F.v a).2*m:ℕ):ℤ) ≤ ord (R.E a) (p.pull v) := by
    rw [hv',← ofLabel T.start,ord,ord,Scheme.ord_mul ((map_ne_zero _).mpr hf) (mon_ne C p l m)]
    exact add_le_add_left ha _
  obtain ⟨c,hc'⟩ := T.expand G (InitialForm.wtReg hv)
    ((F.v o.castSucc).1*l+(F.v o.castSucc).2*m) (by simpa only [zero_add] using hq _ he)
  have hin := L.laurentTerm hc hg hw B hv (hq _ hn) (hq _ hp) hc'
  obtain ⟨M,w,_,hw,hw'⟩ := hc'
  have hdiv : p.pull f = p.pull v / mon C p l m := by rw [hv',mul_div_cancel_right₀ _ (mon_ne C p l m)]
  rw [hdiv,show v = _ from hw',map_sum,Finset.sum_div]
  refine L.laurentSum _ fun i => ?_
  rw [map_sum,Finset.sum_div]
  refine L.laurentSum _ fun j => ?_
  rw [map_mul,map_mul,map_pow,map_pow,mul_assoc,mul_div_assoc]
  exact hin i j (hw i j).1 (hw i j).2

theorem fullUpper [IsAlgClosed k] (hc : Retained C) (hg : G.Valid) (hw : w.succ = o.castSucc)
    (l m n : ℤ) (f : X.F)
    (h : ∀ P : Prime X, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f:ℝ) + (l • C.P) P)
    (he : 0 ≤ ord (R.E o.castSucc) (p.pull f)) (hn : -n ≤ ord (R.E o.succ) (p.pull f))
    (hp : -m ≤ ord (R.E w.castSucc) (p.pull f)) :
    ∃ s, RestrictsFunction ν.ι (p.pull f) s ∧ L.e s ∈
      Sections (l • L.H + m • L.U.Zᵢ.divisor + n • L.U.Z₀.divisor) := by
  obtain ⟨B⟩ := T.before hw
  exact L.fullUpperOfNeighbor hc hg hw B l m n f h he hn hp

end Coordinates
end BCHM.Comparison.WallChart.Joint
end
