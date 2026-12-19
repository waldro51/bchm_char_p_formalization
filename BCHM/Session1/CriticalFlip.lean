module

public import BCHM.Session1.CriticalReduction
public import BCHM.Session1.CriticalTree
import BCHM.Session1.CriticalWalls
import BCHM.Session1.CriticalTermination
import BCHM.Session1.CriticalContraction
import BCHM.Session3.GenericLive
import BCHM.Session3.GenericReduction
public import BCHM.Session1.LowerSystems
public import BCHM.Session3.GenericAll
public import BCHM.Graphs
import BCHM.Induction
import BCHM.GraphsSpread
import BCHM.Session3.GStepsChartSNC
import BCHM.Session3.GStepsFullRun
import BCHM.Session3.GStepsContract
import BCHM.Session3.GMainShrink
import BCHM.Session3.GMainSystems
import BCHM.Session3.GenericRows
import BCHM.Session3.GMainResidual
import BCHM.Session4.ExDimension

/-! Prime floor flips in dimension at most the characteristic.
The lower systems and lower programs are all used in dimension at
most n − 1. The other induction is descending on the base dimension
with fixed total dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]
    {X U W : Variety k}

include alg ch in
/-- Descending induction on the dimension of the base. The generic
reduction and the exclusion of generic charts are needed only when
the relative dimension is at least three. -/
theorem larger_bases_induction_through_char (_hp : p.Prime) {n : ℕ} (hr : max 5 n < p+1)
    (reduce : ∀ {X W U : Variety k} {b : ℕ}, InRange (p+1) X → ∀ (a : Modification X W)
      (S : Prime X) (K B : Divisor X), NegativeFloor a K S B → ∀ (f : W.S ⟶ U.S),
      f ≫ U.toSpec = W.toSpec → Regular U → topologicalKrullDim X.S = n →
      topologicalKrullDim U.S = b → LargerBases k n b →
      (GenericFailures a K (S.divisor+B) f).Nonempty →
      ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b)
    (exclude : ∀ b : ℕ, 0 < b → b+3 ≤ n → LargerBases k n b → ∀ Z : GenericChart k,
      InRange (p+1) Z.X → topologicalKrullDim Z.X.S = n →
      topologicalKrullDim Z.U.S = b → False) : LargerBases k n 0 := by
  have range (Y : Variety k) (hy : topologicalKrullDim Y.S = n) : InRange (p+1) Y := by
    refine ⟨(max_lt_iff.mp hr).1,?_⟩
    rw [hy]
    exact_mod_cast (max_lt_iff.mp hr).2
  suffices step : ∀ r b : ℕ, n ≤ b+r → LargerBases k n b from step n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro b hb
    exact larger_bases_of_low (by omega)
  | succ r ih =>
    intro b hb X W U a S K B hn hdim hu hneg f hf hdom
    obtain ⟨d,hd⟩ := Session4.dimensionNatural U
    rw [hd] at hdim
    have hbd : b < d := by exact_mod_cast hdim
    by_cases small : n ≤ d+2
    · refine (small_prime_floor_flip a S K B hneg f hf hdom ?_).1
      rw [hn,hd]
      exact_mod_cast small
    have hi := ih d (by omega)
    apply glueOverOpen a S K B hneg f hf hdom
    refine Set.eq_empty_of_forall_notMem ?_
    intro w hw
    obtain ⟨Z,hX,hU⟩ := reduce (range X hn) a S K B hneg f hf hu hn hd hi ⟨w,hw⟩
    exact exclude d (by omega) (by omega) hi Z (range Z.X hX) hX hU

include alg ch in
theorem floors_of_exclusion_through_char (hp : p.Prime) (hd : InRange (p+1) X) {n : ℕ}
    (hn : topologicalKrullDim X.S = n)
    (reduce : ∀ {X W U : Variety k} {b : ℕ}, InRange (p+1) X → ∀ (a : Modification X W)
      (S : Prime X) (K B : Divisor X), NegativeFloor a K S B → ∀ (f : W.S ⟶ U.S),
      f ≫ U.toSpec = W.toSpec → Regular U → topologicalKrullDim X.S = n →
      topologicalKrullDim U.S = b → LargerBases k n b →
      (GenericFailures a K (S.divisor+B) f).Nonempty →
      ∃ Z : GenericChart k, topologicalKrullDim Z.X.S = n ∧ topologicalKrullDim Z.U.S = b)
    (exclude : ∀ b : ℕ, b+3 ≤ n → LargerBases k n b → ∀ Z : GenericChart k,
      InRange (p+1) Z.X → topologicalKrullDim Z.X.S = n →
      topologicalKrullDim Z.U.S = b → False)
    (a : Modification X W) (S : Prime X) (K B : Divisor X)
    (h : NegativeFloor a K S B) (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hreg : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  obtain ⟨d,hdim⟩ := Session4.dimensionNatural U
  by_cases small : n ≤ d+2
  · refine small_prime_floor_flip a S K B h f hf hdom ?_
    rw [hn,hdim]
    exact_mod_cast small
  have hr : max 5 n < p+1 := max_lt hd.1 (by
    have hx := hd.2
    rw [hn] at hx
    exact_mod_cast hx)
  have larger := larger_bases_induction_through_char hp hr reduce (fun b _ => exclude b)
  have hi : LargerBases k n d := by
    intro Y T V b P L G hy he
    exact larger Y T V b P L G hy (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.zero_le d)) he)
  have he : GenericFailures a K (S.divisor+B) f = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    intro w hw
    obtain ⟨Z,hX,hU⟩ := reduce hd a S K B h f hf hreg hn hdim hi ⟨w,hw⟩
    have hz : InRange (p+1) Z.X := ⟨hd.1,(hX.trans hn.symm).trans_lt hd.2⟩
    exact exclude d (by omega) hi Z hz hX hU
  have ok := glueOverOpen a S K B h f hf hdom he
  exact ⟨ok,fun _ => point_flip_of_shrinking a h.2.2.2.2.2.2.1.2.1 K _ f ok⟩

namespace Generic
variable {n l b : ℕ}

include alg ch

theorem reduction_through_char (hp : p.Prime) (h5 : 5 < p) (ih : Through.{u} p (n-1)) :
    ReductionData k (p+1) n := by
  exact ⟨wall_through_char hp h5 ih,zero_input_through_char hp h5,
    reduction_input_through_char hp h5,fun {_ _} f z D hA hneg hr =>
      Discard.fibre_termination_through_char hp ih f z D hA hneg (ThroughChar.ofCap h5 hr),
    fun {_} Y => restoreDVR Y⟩

set_option maxHeartbeats 3000000 in
theorem impossible_through_char (hp : p.Prime) (h3 : 3 ≤ l+1)
    (ih : Through.{u} p l) (sys : LowerSystems k p l)
    (R : ReductionData k (p+1) (l+1)) (large : LargerBases k (l+1) b)
    (C : GenericChart k) (hd : ThroughChar p C.X)
    (hn : topologicalKrullDim C.X.S = ↑(l+1)) (hb : topologicalKrullDim C.U.S = b) :
    False := by
  have := C.baseAffine
  obtain ⟨Z,hZ⟩ := start C
  letI : Fact (5 < p) := ⟨hd.1⟩
  have nearby : LcNearInput k (p+1) (topologicalKrullDim C.X.S) := by
    rw [hn]
    exact lcNear_through_char (k := k) (n := l+1) hp hd.1 ih
  have hr (Y : Graphs.Chart C.X) : ThroughChar p Y.Y :=
    ⟨hd.1,(chart_dim_through_char hp hd Y).trans_lt hd.2⟩
  have dim (Y : Graphs.Chart C.X) := (chart_dim_through_char hp hd Y).trans hn
  have len (Y : Graphs.Chart C.X) : LengthOn Y.Y :=
    criticalLengthOn hp (hr Y)
  have I := inputs_through_char hp hd hn len nearby (step_through_char hp hd.cap hn ih R C.A C.smooth hb large)
  have low {Y : Chart C.X} (B : Marks Y) : MarkedTree.Lower_through_char p (l+1) B :=
    lower_of_systems_through_char hp nearby hd hn ih sys (Y := Y.base) B
  obtain ⟨G,hg,hs⟩ := Tree.lower_inputs_through_char hp hd hn I Z (fun {Y} B => low (Y := Y) B)
  obtain ⟨D,href,hfull,hP,hrestart⟩ := Tree.restartable I (facts hp) G hg Z hZ
  have hl : l+1 ≤ p := hd.bound hn
  obtain ⟨A⟩ := hZ.2
  refine WideTower.exclude hp (residual_through_char hp hd nearby)
    (sys.den (by omega) (max_lt hd.1 (by omega))) hs D href hfull
    (live := fun Y => Tree.Reach (LiveOver C.U C.A) Y Y) hP hrestart C.A A.contains ?_ ?_
  · rintro Y ⟨_,_,⟨H⟩⟩
    exact H.trivial
  · rintro Y ⟨_,_,⟨H⟩⟩
    exact H.algebraic_through_char hp (hr Y.base).cap C.smooth (dim Y.base) hb large

theorem exclude_through_char (hp : p.Prime) (h3 : 3 ≤ n)
    (ih : Through.{u} p (n-1)) (sys : LowerSystems k p (n-1))
    (R : ReductionData k (p+1) n) (large : LargerBases k n b)
    (C : GenericChart k) (hd : ThroughChar p C.X)
    (hn : topologicalKrullDim C.X.S = n) (hb : topologicalKrullDim C.U.S = b) :
    False := by
  cases n with
  | zero => omega
  | succ l => exact impossible_through_char hp h3 ih sys R large C hd hn hb

theorem generic_floors_through_char (hp : p.Prime) (hd : ThroughChar p X)
    (hn : topologicalKrullDim X.S = n) (ih : Through.{u} p (n-1))
    (sys : LowerSystems k p (n-1)) (a : Modification X W)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
      (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  have h3 : 3 ≤ n := by exact_mod_cast (h.dim_three.trans_eq hn)
  letI : Fact (5 < p) := ⟨hd.1⟩
  have R := reduction_through_char (k := k) (n := n) hp hd.1 ih
  exact floors_of_exclusion_through_char hp hd.cap hn (R.generic_through_char hp)
    (fun _ _ hi C hr hX hU => exclude_through_char hp h3 ih sys R hi C (ThroughChar.ofCap hd.1 hr) hX hU) a S K B h f hf hs hdom

end Generic

include alg ch in
theorem primeFloorFlip_through_char (hp : p.Prime) (hd : ThroughChar p X) (a : Modification X W)
    (S : Prime X) (K B : Divisor X) (h : NegativeFloor a K S B)
    (f : W.S ⟶ U.S) (hf : f ≫ U.toSpec = W.toSpec)
    (hs : Regular U) (hdom : DenseRange f) :
    (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
    (IsIso U.toSpec → FlipExists a K (S.divisor+B)) := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural X
  have h3 : 3 ≤ n := by exact_mod_cast (h.dim_three.trans_eq hn)
  have hnp := hd.bound hn
  have h5 := hd.1
  have ih : Through.{u} p (n-1) := byDimension p (n-1) hp (by omega)
  exact Generic.generic_floors_through_char hp hd hn ih (systemsOfThrough hp ih)
    a S K B h f hf hs hdom

end BCHM.Graphs
end
