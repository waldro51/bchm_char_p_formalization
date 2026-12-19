module

public import BCHM.Session3.WideSchedule
public import BCHM.GraphsSteps

/-! The tower with a spanning sequence of functions. The original
countable tower maps to this one, and an exhaustive list recovers
the original stronger enumeration property. -/
@[expose] public noncomputable section
open Filter Submodule
open scoped Classical Topology
universe u
namespace BCHM.Graphs
attribute [local instance] Variety.scalars
variable {k : Type u} [Field k] {T : Variety k} {Z : Chart T}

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


lemma Wide.Spans.of_list {C : Set T.F} {f : ℕ → T.F} (he : Set.range f = C \ {0}) :
    Wide.Spans C f := by
  refine ⟨he.subset,fun x hx => ?_⟩
  by_cases hz : x = 0
  · rw [hz];exact zero_mem _
  exact subset_span (he.symm ▸ (show x ∈ C \ {0} from ⟨hx,hz⟩))

def MarkingTower.wide (R : MarkingTower Z) : WideTower Z :=
  ⟨R.Y,R.start,R.next,R.f,Wide.Spans.of_list R.listed,R.e,R.weight,R.c,R.pos,R.I,
    R.generates,R.P,R.selected,R.supports,R.rows,R.cofinal,R.half⟩

def WideTower.toMarking (R : WideTower Z) (h : Set.range R.f = (R.Y 0).C \ {0}) :
    MarkingTower Z :=
  ⟨R.Y,R.start,R.next,R.f,h,R.e,R.weight,R.c,R.pos,R.I,R.generates,R.P,
    R.selected,R.supports,R.rows,R.cofinal,R.half⟩

namespace WideTower
variable (D : WideTower Z)

def orderAt (i : ℕ) : T.F → ℝ := fun f => (D.P i).v f / (D.P i).q

def Complete : Prop := Wide.Complete (D.Y 0) D.f D.orderAt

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
end BCHM.Graphs
end
