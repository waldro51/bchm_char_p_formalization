module

public import BCHM.Session3.WideTower
public import BCHM.Session3.GStepsCluster
public import BCHM.Session3.GenericTypes
public import BCHM.GraphsSteps

/-! Towers keeping the centres of the prime ideals on the generic scheme. -/
@[expose] public noncomputable section
open Filter Submodule
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T}

namespace Chart

abbrev bareBoundary (Z : Chart T) := Z.base.bareBoundary

lemma barePair (Z : Chart T) : SubPair Z.K Z.bareBoundary := Z.base.barePair

lemma bareKlt [PerfectField k] (Z : Chart T) : Klt Z.K Z.bareBoundary := Z.base.bareKlt

lemma q_iff [PerfectField k] (Z : Chart T) (u : T.F → ℝ) (a : ℝ) :
    Z.Q u a ↔ PairDiscrepancy Z.K Z.bareBoundary (u ∘ Z.ι.symm) a := Z.base.q_iff u a

lemma normalized {Z : Chart T} (h : Z.Q Z.v Z.q) :
    Z.Q (fun f => Z.v f / Z.q) 1 := Graphs.Chart.normalized (Z := Z.base) h

lemma compact_Q [IsAlgClosed k] {p : ℕ} [CharP k p] (Z : Chart T) (hp : p.Prime) :
    IsCompact {u : T.F → ℝ | ∃ a ≤ 1, Z.Q u a} := Z.base.compact_Q hp

end Chart

structure WideTower (Z : Chart T) where
  Y : ℕ → Chart T
  start : Descendant Z (Y 0)
  next : ∀ i, Descendant (Y i) (Y (i+1))
  f : ℕ → T.F
  spans : Wide.Spans (Y 0).C f
  e : ℕ → ℚ
  weight : ∀ i, 0 < e i
  c : ℕ → ℚ
  pos : ∀ i, 0 < c i
  I : ℕ → Finset T.F
  generates : ∀ i, GeneratesIdeal (Y i) (I i)
  P : ℕ → Chart T
  selected : ∀ i, Transition (Y i) (P i) ∧ Descendant (P i) (Y (i+1))
  supports : ∀ j, Supports (P j)
    (fun v => ∑ i ∈ Finset.range j, (e i:ℝ) * v (f i)) (I j) (c j)
  rows : ∀ j l, j ≤ l → ((P l).q:ℝ) ≤
    (∑ i ∈ Finset.range j, (e i:ℝ) * (P l).v (f i)) + (c j:ℝ)*idealOrder (I l) (P l).v
  cofinal : ∀ f ∈ (Y 0).C, ∃ i, f ∈ (Y i).A
  half : ∀ l, (∑ i ∈ Finset.range l, (e i:ℝ) * (P l).v (f i)) ≤ ((P l).q:ℝ)/2


namespace WideTower
variable (D : WideTower Z)

def orderAt (i : ℕ) : T.F → ℝ := fun f => (D.P i).v f / (D.P i).q

def Complete : Prop := Wide.Complete (D.Y 0).base D.f D.orderAt

structure Recorded (v : T.F → ℝ) : Prop where
  level : ∀ x ∈ (D.Y 0).C, x ≠ 0 → ∃ i, v (D.f i) = v x
  isolate : ∀ (F : Finset T.F), (F : Set T.F) ⊆ (D.Y 0).C \ {0} →
    (∀ w, (D.Y 0).Q w 1 → (∀ x ∈ F, w x = v x) → Proportional w v) →
    ∃ G : Finset T.F, (G : Set T.F) ⊆ Set.range D.f ∧
      ∀ w, (D.Y 0).Q w 1 → (∀ x ∈ G, w x = v x) → Proportional w v

theorem recorded (h : D.Complete) {v : T.F → ℝ} (hw : Weight T v)
    (hc : MapClusterPt v atTop D.orderAt) (hu : ∀ i, Weight T (D.orderAt i))
    (hq : (D.Y 0).Q v 1)
    (hf : ∀ i, v (D.f i) = ((D.c i:ℝ)-D.c (i+1)) / ((D.e i:ℝ)*D.c 0)) :
    D.Recorded v := by
  change Wide.Complete _ _ _ at h
  exact ⟨h.value hu hc hw,h.isolate hu hc hw hq (fun i =>
    ⟨(D.c i - D.c (i+1)) / (D.e i * D.c 0),by push_cast;exact hf i⟩)⟩

end WideTower
end BCHM.Graphs.Generic
end
