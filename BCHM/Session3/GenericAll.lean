module
public import BCHM.Session3.GenericStep
public import BCHM.Session3.GenericResidual
public import BCHM.Session3.GenericTreeFacts
public import BCHM.Session3.GenericTreeLower
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.GStepsFullRun
import BCHM.Session3.GStepsContract
import BCHM.Session3.GMainSystems
import BCHM.Session3.GenericRows
import BCHM.Session3.GMainResidual
import BCHM.Graphs

/-! The base dimension induction and the exclusion on a tower of
marked primes. The ground field is fixed. Lower-dimensional systems
are used only on divisors of models of the current total dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {p n l b : ℕ} [ch : CharP k p]
    {T X U W : Variety k}

include alg ch

theorem reduction (hp : p.Prime) (h3 : 3 ≤ n) (couple : Comparisons k p n) :
    ReductionData k p n := by
  obtain ⟨wall,pencil⟩ := comparison_inputs hp couple (by exact_mod_cast h3)
  exact ⟨wall,couple.zero,pencil,fun {_ _} f z =>
    Discard.fibre_termination_of_through hp (couple.lower (n := n) rfl h3) f z,
    fun {_} Y => restoreDVR Y⟩

theorem residual (hp : p.Prime) (hd : InRange p T)
    (nearby : LcNearInput k p (topologicalKrullDim T.S)) :
    WideTower.ResidualFacts T := by
  have H := residual_facts hp nearby hd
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
    exact equality_discrete hp nearby hd (Z := Z.base) (Y := Y.base)
      B hpos I hi hz ha c hc h he v hr hq (centered_floor Y hv) hh

set_option maxHeartbeats 3000000 in
theorem impossible (hp : p.Prime) (h3 : 3 ≤ l+1)
    (couple : Comparisons k p (l+1)) (sys : LowerSystems k p l)
    (R : ReductionData k p (l+1)) (large : LargerBases k (l+1) b)
    (C : GenericChart k) (hd : InRange p C.X)
    (hn : topologicalKrullDim C.X.S = ↑(l+1)) (hb : topologicalKrullDim C.U.S = b) :
    False := by
  have := C.baseAffine
  obtain ⟨Z,hZ⟩ := start C
  have ih : Through.{u} p l := couple.lower (n := l+1) rfl h3
  have nearby : LcNearInput k p (topologicalKrullDim C.X.S) :=
    lc_of_comparison hp (couple.atDim hn)
      (by rw [hn];exact_mod_cast h3)
  have hr (Y : Graphs.Chart C.X) : InRange p Y.Y :=
    ⟨hd.1,(chart_dim hp hd Y).trans_lt hd.2⟩
  have dim (Y : Graphs.Chart C.X) := (chart_dim hp hd Y).trans hn
  have len (Y : Graphs.Chart C.X) : LengthOn Y.Y :=
    fun {_} j => lengthOn_of_through hp (hr Y) (dim Y) ih j
  have I := inputs hp hd hn len nearby (step hp hd hn ih R C.A C.smooth hb large)
  have low {Y : Chart C.X} (B : Marks Y) : MarkedTree.Lower p (l+1) B :=
    lower_of_systems hp nearby hd hn ih sys (Y := Y.base) B
  obtain ⟨G,hg,hs⟩ := Tree.lower_inputs hp hd hn I Z (fun {Y} B => low (Y := Y) B)
  obtain ⟨D,href,hfull,hP,hrestart⟩ := Tree.restartable I (facts hp) G hg Z hZ
  have hl : l+1 < p := by
    have hh := hd.2
    rw [hn] at hh
    exact_mod_cast hh
  obtain ⟨A⟩ := hZ.2
  refine WideTower.exclude hp (residual hp hd nearby)
    (sys.den (by omega) (max_lt hd.1 (by omega))) hs D href hfull
    (live := fun Y => Tree.Reach (LiveOver C.U C.A) Y Y) hP hrestart C.A A.contains ?_ ?_
  · rintro Y ⟨_,_,⟨H⟩⟩
    exact H.trivial
  · rintro Y ⟨_,_,⟨H⟩⟩
    exact H.algebraic hp (hr Y.base) C.smooth (dim Y.base) hb large

theorem exclude (hp : p.Prime) (h3 : 3 ≤ n)
    (couple : Comparisons k p n) (sys : LowerSystems k p (n-1))
    (R : ReductionData k p n) (large : LargerBases k n b)
    (C : GenericChart k) (hd : InRange p C.X)
    (hn : topologicalKrullDim C.X.S = n) (hb : topologicalKrullDim C.U.S = b) :
    False := by
  cases n with
  | zero => omega
  | succ l => exact impossible hp h3 couple sys R large C hd hn hb

theorem generic_floors (hp : p.Prime) (hd : InRange p X)
    (hn : topologicalKrullDim X.S = n) (couple : Comparisons k p n)
    (sys : LowerSystems k p (n-1)) (a : Modification X W)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
      (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  have h3 : 3 ≤ n := by exact_mod_cast (h.dim_three.trans_eq hn)
  have R := reduction hp h3 couple
  exact floors_of_exclusion hp hd hn (R.generic hp)
    (fun _ _ hi C hr hX hU => exclude hp h3 couple sys R hi C hr hX hU) a S K B h f hf hs hdom

end BCHM.Graphs.Generic
end
