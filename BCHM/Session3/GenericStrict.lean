module
public import BCHM.Session3.GenericSamples
public import BCHM.Session3.GenericMarking
import BCHM.Valuations
public import BCHM.Types.Systems
public import BCHM.Session3.GenericRows
import BCHM.Session3.GStepsCluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The equality and strict alternatives for the cluster valuation.
The latter uses the denominator theorem on the normalized floors,
in strictly smaller dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T}

namespace WideTower

def SystemSet (p l : ℕ) (r : ℕ) (e : Fin r → ℚ) (s : ℝ) : Prop :=
  Bounded.SystemThreshold.{u} p l (fun i => (e i:ℝ)) s

def DenominatorInput (p l : ℕ) : Prop :=
  ∀ (c e v : ℕ → ℚ), (∀ i, 0 < c i) → (∀ j, 0 < e j) →
    (∀ i, c i / c 0 + ∑ j ∈ Finset.range i, e j * v j = 1) →
    (∀ n, ∃ m ≥ n, Bounded.ChartPrefix.{u} p l m
      (fun j => if j = 0 then (c 0)⁻¹ else v (j-1))
      (fun i j => if j = 0 then c i else e (j-1))) → Bounded.CommonDenominator v

def LastStrict (R : WideTower Z) (m : ℕ) : Prop :=
  ((R.P m).q:ℝ) <
    (∑ i ∈ Finset.range m, (R.e i:ℝ) * (R.P m).v (R.f i)) +
      (R.c m:ℝ) * idealOrder (R.I m) (R.P m).v

def StrictInput (T : Variety k) (p l : ℕ) : Prop :=
  ∀ {Z : Chart T} (R : WideTower Z) (m : ℕ) (v : T.F → ℝ) (z : ℕ → ℚ),
    (∀ i < m, R.f i ∈ (R.P m).A) →
    (∀ j ≤ m, ∃ (X : Chart T) (B : Marks X) (e : Fin B.count ≃ Fin j),
      (∀ i, B.f i = R.f (e i).val ∧ B.e i = R.e (e i).val) ∧
      ∃ t : ℚ, 0 < t ∧ MarkedPair (R.P m) B (R.I m) t ∧
        B.val (R.P m).v + (t:ℝ) * idealOrder (R.I m) (R.P m).v < (R.P m).q ∧
        ∀ s, SystemSet.{u} p l B.count B.e s → (t:ℝ) ≤ s → (R.c j:ℝ) ≤ s) →
    LastStrict R m → (R.P m).Q v 1 → (R.P m).AtPoint v → NonnegativeOn (R.P m).C v →
    idealOrder (R.I m) v = 1/(R.c 0:ℝ) → (∀ i, v (R.f i) = (z i:ℝ)) →
    Bounded.ChartPrefix.{u} p l m
      (fun j => if j = 0 then (R.c 0)⁻¹ else z (j-1))
      (fun i j => if j = 0 then R.c i else R.e (j-1))

def EqualityInput (T : Variety k) : Prop :=
  ∀ {Z Y : Chart T} (B : Marks Z), (∀ v d, Y.PrimeOrder v → Y.Q v d → B.val v < d) →
    ∀ I : Finset T.F, I.Nonempty → 0 ∉ I → (I : Set T.F) ⊆ Y.A →
    ∀ c : ℝ, 0 < c → FloorTest Y B I c →
    (Y.q:ℝ) = B.val Y.v + c*idealOrder I Y.v →
    ∀ v : T.F → ℝ, (∀ f, ∃ q : ℚ, v f = q) → ∀ {d : ℝ},
    Y.Q v d → Y.AtPoint v → d = B.val v + c*idealOrder I v → Discrete v

lemma discrete_of_denominators (R : WideTower Z) {v : T.F → ℝ} (hw : Weight T v)
    (hrec : R.Recorded v) (z : ℕ → ℚ) (hf : ∀ i, v (R.f i) = (z i:ℝ))
    (h : Bounded.CommonDenominator z) : Discrete v := by
  obtain ⟨N,hN,hz⟩ := h
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hA (g) (hg : g ∈ (R.Y 0).A) : ∃ m : ℤ, v g = (N:ℝ)⁻¹*m := by
    by_cases he : g = 0
    · exact ⟨0,by simp [he,hw.1]⟩
    obtain ⟨i,hi⟩ := hrec.level g (chartA_sub_C _ hg) he
    rw [← hi]
    obtain ⟨m,hm⟩ := hz i
    refine ⟨m,?_⟩
    rw [hf,inv_mul_eq_div,eq_div_iff hn.ne',mul_comm]
    exact_mod_cast hm
  refine ⟨_,inv_pos.mpr hn,fun f => ?_⟩
  by_cases he : f = 0
  · exact ⟨0,by simp [he,hw.1]⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := (chartBase (R.Y 0).base).2 f
  obtain ⟨x,hx⟩ := hA a ha
  obtain ⟨y,hy⟩ := hA b hb
  have ha' : a ≠ 0 := fun h => he (by simp [h])
  have hb' : b ≠ 0 := fun h => he (by simp [h])
  refine ⟨x-y,?_⟩
  rw [div_eq_mul_inv,hw.2.2.1 _ _ ha' (inv_ne_zero hb'),hw.inverse,hx,hy,
    Int.cast_sub,mul_sub,sub_eq_add_neg]

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

lemma cluster_scores (hp : p.Prime) (R : WideTower Z)
    (hfixed : ∀ W : Chart T, W.Q W.v W.q)
    {v : T.F → ℝ} (hv : Weight T v)
    (hu : MapClusterPt v atTop R.orderAt) (hC : NonnegativeOn (R.Y 0).C v)
    (hi : ∀ i, idealOrder (R.I i) v = 1/(R.c 0:ℝ))
    (hf : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0))
    (hAt : ∀ i, (R.P i).AtPoint v) :
    ∀ m, (R.P m).Q v 1 ∧ NonnegativeOn (R.P m).C v := by
  intro m
  have hc := (R.centres hv hv hAt ⟨hC,fun _ _ => Iff.rfl⟩ m).2
  have hmem : ∃ d ≤ 1, (R.P m).Q v d := by
    apply ((R.P m).compact_Q hp).isClosed.mem_of_mapClusterPt hu
    filter_upwards [eventually_ge_atTop (m+1)] with i hi
    exact ⟨1,le_rfl,(R.selected m).2.rings.2.2 _ _
      ((R.later hi).rings.2.2 _ _ ((R.selected i).1.2.2.2.2.2 _ _
        (Chart.normalized (hfixed _))))⟩
  obtain ⟨d,hd,hq⟩ := hmem
  have h := R.supports m v d hq (hAt m) hc
  rw [hi,R.saturated hf] at h
  exact ⟨(le_antisymm hd h) ▸ hq,hc⟩

set_option maxHeartbeats 600000 in
/-- In the equality branch an lc calculation supplies discreteness. In
the other branch the strict prefixes have a common denominator on all
listed coordinates. -/
theorem divisorial_cluster (hp : p.Prime) {l : ℕ} (R : WideTower Z)
    (hfixed : ∀ W : Chart T, W.Q W.v W.q)
    (href : Marking.Refined R (SystemSet.{u} p l))
    (hden : DenominatorInput.{u} p l) (hstrict : StrictInput T p l)
    (heq : EqualityInput T)
    {v : T.F → ℝ} (hv : Weight T v) (hq : (R.Y 0).Q v 1)
    (hu : MapClusterPt v atTop R.orderAt) (hC : NonnegativeOn (R.Y 0).C v)
    (hi : ∀ i, idealOrder (R.I i) v = 1/(R.c 0:ℝ))
    (hf : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0))
    (hAt : ∀ i, (R.P i).AtPoint v) (hrec : R.Recorded v) : (R.Y 0).PrimeOrder v := by
  let Y := R.Y 0
  obtain ⟨g,hg,hg'⟩ := R.generators 0
  have hg0 : 0 < v g := by
    have hs : g ∈ (R.P 0).m := by
      have hm := (R.generates 0).1 hg
      rw [(R.selected 0).1.2.1] at hm
      exact hm.2
    exact (hAt 0).2 g hs hg'
  have hs := R.cluster_scores hp hfixed hv hu hC hi hf hAt
  have hd : Discrete v := by
    by_cases h : ∀ m, LastStrict R m
    · let z := fun i => (R.c i - R.c (i+1)) / (R.e i * R.c 0)
      have hz (i) : v (R.f i) = (z i:ℝ) := by unfold z;push_cast;exact hf i
      apply R.discrete_of_denominators hv hrec z hz
      refine hden R.c R.e z R.pos R.weight (fun i => ?_) (fun i => ⟨i,le_rfl,?_⟩)
      · apply Rat.cast_injective (α := ℝ)
        push_cast
        simp only [← hz]
        have hh := R.saturated hf i
        rw [mul_one_div,add_comm] at hh
        exact hh
      · refine hstrict R i v z (href i).1 ?_ (h i) (hs i).1 (hAt i) (hs i).2 (hi i) hz
        intro j hj
        obtain ⟨B,e,hb,_,_,_,ht⟩ := (href i).2 j hj
        exact ⟨R.Y j,B,e,hb,ht⟩
    obtain ⟨i,hi'⟩ := not_forall.mp h
    have hm := le_antisymm (R.rows i i le_rfl) (not_lt.mp hi')
    obtain ⟨B,_,_,hb,hp',ht,-⟩ := (href i).2 i le_rfl
    obtain ⟨f,hf',-⟩ := R.generators i
    refine heq (Y := R.P i) B hp' (R.I i) ⟨f,hf'⟩ (R.generates i).2.1
      (fun _ h => (R.selected i).1.1 ((R.generates i).1 h).1)
      (R.c i) (Rat.cast_pos.mpr (R.pos i)) ht ?_ v (R.rational hv hrec hf)
      (hs i).1 (hAt i) ?_
    · rw [hb]; exact hm
    · rw [hb,hi,R.saturated hf]
  obtain ⟨r,hr,hr'⟩ := hd
  refine discretePairIsDivisorial hp Y.K Y.bareBoundary _ 1 ((Y.q_iff _ _).mp hq)
    ⟨Y.ι g,?_⟩ ⟨r,hr,fun f => hr' _⟩
  simpa [Y] using hg0.ne'

end WideTower
end BCHM.Graphs.Generic
end
