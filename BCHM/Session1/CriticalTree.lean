module

public import BCHM.Session1.CriticalTreeBounds
public import BCHM.Session1.CriticalTreeNear
public import BCHM.Session1.CriticalCompareCore
public import BCHM.Session3.GenericTreePoints
public import BCHM.Session3.GenericResidual
public import BCHM.Session3.GMainSystems
public import BCHM.Graphs
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.GStepsTower
import BCHM.Session3.GenericRows
import BCHM.Session3.GMainResidual
import BCHM.Session2.ResolutionProduct
import BCHM.Session4.ExDimension
import Mathlib.Tactic.Linarith

/-! Inputs for the marked tree at the characteristic.
Only the program and the system results in strictly smaller dimensions
are used to compare the normalized floor and its model. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open BCHM.Comparison
variable {k : Type u} [Field k] [IsAlgClosed k] {p n : ℕ} [CharP k p]

theorem comparison_through_char (hp : p.Prime) (ih : Through.{u} p (n-1))
    {d : ℕ} (A : Setup k d) (hd : d < n) (hd' : 2 ≤ d) (hr : ThroughChar p A.X) :
    ∃ U : Target A, FullComparison p U := by
  have P : Program k d := ih k d (by omega)
  obtain ⟨U⟩ := upperOfProgramCritical hp A hr P
  exact simultaneousComparisonOfEnvelopeCritical hp A hd' hr U

end BCHM.Graphs.SystemGap
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y W U T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
theorem lower_of_systems_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim T.S))
    (hd : ThroughChar p T) {l : ℕ} (hn : topologicalKrullDim T.S = ↑(l+1))
    (ih : Through.{u} p l) (sys : LowerSystems k p l) {Y : Chart T} (B : Marks Y) :
    MarkedTree.Lower_through_char p (l+1) B := by
  obtain ⟨acc,bound,avg,_⟩ := sys
  refine ⟨chart_dim_through_char hp hd,fun _ hx D P => snc_at_prime hp hx P D,
    fun d h => acc d (by omega) B.count,
    fun d h => bound d (by omega) B.count,?_,
    fun {_} A => SystemGap.comparison_through_char (n := l+1) hp ih A,?_⟩
  · intro X hd' L Θ h M
    have hd'' : topologicalKrullDim X.S = l := by
      obtain ⟨d,he⟩ := Session4.dimensionNatural X
      rw [hn,he] at hd'
      have he' : l+1 = d+1 := by exact_mod_cast hd'
      rw [he,show d = l by omega]
    exact avg X hd'' L Θ h _ M
  · intro W hr D hD hrD hz N L Θ h
    exact (inversion_from_near_through_char hp (nearby.atDim (chart_dim_through_char hp hd W)) hr W.data.1 W.S W.K D (by simpa using W.data.2.1)
      hD hrD hz N L Θ h).1

end BCHM.Graphs
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
theorem systemInversion_through_char (hp : p.Prime) (nearby : LcNearInput k (p+1) (topologicalKrullDim T.S))
    (hd : ThroughChar p T) (Z Y : Chart T) (B : Marks Z) (I : Finset T.F)
    (c : ℝ) (hc : 0 < c) (h : FloorTest Y B I c) :
    Inverted Y B.val I c := by
  intro w d s hq hw hs
  exact system_bound_near_through_char hp nearby hd B I hc h hq
    (fun x hx => ⟨x,centered_floor Y hw x hx,specializes_iff_mem_closure.mpr (subset_closure rfl)⟩) hs

include alg ch in
theorem inputs_through_char (hp : p.Prime) (hd : ThroughChar p T) {n : ℕ} (hn : topologicalKrullDim T.S = n)
    (len : ∀ Y : Graphs.Chart T, LengthOn Y.Y)
    (nearby : LcNearInput k (p+1) (topologicalKrullDim T.S))
    {L : Chart T → Prop} (step : Step L) : Tree.Inputs T n L := by
  exact ⟨fun Z => restoreDVR Z.base,
    computesThreshold hp,thresholdMonotone hp,point_generators,below_threshold hp,step,
    (fun Z Y h B I hi => budget_from_length_through_char hp hd n len hn Z.base Y.base h.1 B I
      (fun _ hf => (hi hf).1)),
    (fun Z Y _ B I _ _ _ => systemInversion_through_char hp nearby hd Z Y B I),roundOrder hp,
    fun {_ _} hI hi {_} hw hv => order_generated hI hi hw hv,
    fun Y => (fixedDiscrepancy hp Y.base).2.1,
    fun {_ _ _} h => chart_weight h,fun {_ _ _} h => chart_nonnegative h⟩

end BCHM.Graphs.Generic
end

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {p n l b : ℕ} [ch : CharP k p]
    {T X U W : Variety k}
include alg ch

theorem residual_through_char (hp : p.Prime) (hd : ThroughChar p T)
    (nearby : LcNearInput k (p+1) (topologicalKrullDim T.S)) :
    WideTower.ResidualFacts T := by
  have H := residual_facts_through_char hp nearby hd
  have fixed (Y : Chart T) : Y.Q Y.v Y.q := H.fixed Y.base
  have weight {Y : Chart T} {u d} (h : Y.Q u d) : Weight T u := H.weight (W := Y.base) h
  have reg {Y : Chart T} {u d} (h : Y.Q u d) : NonnegativeOn Y.A u :=
    H.nonnegative (W := Y.base) h
  refine ⟨fixed,fun Y => H.restore Y.base,fun {Y _ _} h => weight (Y := Y) h,
    fun {Y _ _} h => reg (Y := Y) h,?_,?_,H.smooth,H.dilute,H.perturb⟩
  · intro Z R
    refine R.cluster_of_fixed hp fixed (fun Y => reg (Y := Y) (fixed Y))
      (fun {Y _ _} h => weight (Y := Y) h) ?_
    intro Y v d hq hpos
    have hr := reg (Y := Y) hq
    refine ⟨hr,fun f hf hne => ?_⟩
    have hbd : BddBelow {t | ∃ g ∈ Y.m, g ≠ 0 ∧ t = v g} := by
      refine ⟨0,?_⟩
      rintro _ ⟨g,hg,_,rfl⟩
      exact hr g hg.1
    exact hpos.trans_le (csInf_le hbd ⟨f,hf,hne,rfl⟩)
  · intro Z Y B hpos I hi hz ha c hc h he v hr d hq hv hh
    exact equality_discrete_through_char hp nearby hd (Z := Z.base) (Y := Y.base)
      B hpos I hi hz ha c hc h he v hr hq (centered_floor Y hv) hh

end BCHM.Graphs.Generic
end
