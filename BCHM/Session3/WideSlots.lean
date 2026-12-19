module

public import BCHM.Session3.WideCuts
import Mathlib.Tactic.FieldSimp

/-! Recover a finite isolating list over arbitrary constants. A value
stratum on a finite-dimensional space is the difference of two cuts.
By recording finite generators of the two subspaces, the stratum can
be named using only the indices in the list and a rational label. -/
@[expose] public noncomputable section
open Filter Submodule
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Wide
variable {k : Type u} [Field k] {T : Variety k} {v : T.F → ℝ}
attribute [local instance] Variety.scalars

abbrev Code (T : Variety k) := Finset T.F × Finset T.F × ℚ

def Fits (s : Finset (Code T)) (v : T.F → ℝ) : Prop :=
  ∀ a ∈ s, ∀ x ∈ space a.1, x ∉ space a.2.1 → v x = a.2.2

def Names (s : Finset (Code T)) (S : Set T.F) : Prop :=
  ∀ a ∈ s, (a.1 : Set T.F) ⊆ S ∧ (a.2.1 : Set T.F) ⊆ S

def Test (Y : Chart T) (s : Finset (Code T)) (F : Finset T.F) : Prop :=
  (F : Set T.F) ⊆ Y.C \ {0} ∧ ∀ v, Y.Q v 1 → Fits s v → ∀ w, Y.Q w 1 →
    (∀ x ∈ F, w x = v x) → Proportional w v

def ClosedTests (Y : Chart T) (f : ℕ → T.F) : Prop :=
  ∀ s : Finset (Code T), Names s (Set.range f) → (∃ F, Test Y s F) →
    ∃ G : Finset T.F, (G : Set T.F) ⊆ Set.range f ∧ Test Y s G

variable {Y : Chart T} {f : ℕ → T.F} {u : ℕ → T.F → ℝ}

def Spans (C : Set T.F) (f : ℕ → T.F) : Prop :=
  Set.range f ⊆ C \ {0} ∧ C ⊆ span k (Set.range f)

structure Complete (Y : Chart T) (f : ℕ → T.F) (u : ℕ → T.F → ℝ) : Prop where
  span : Spans Y.C f
  cuts : ClosedCuts f u
  tests : ClosedTests Y f

theorem Complete.level (h : Complete Y f u) (hu : ∀ i, Weight T (u i))
    (hc : MapClusterPt v atTop u) (hv : Weight T v)
    (x : T.F) (hx : x ∈ Y.C) (hx0 : x ≠ 0) :
    ∃ G H : Finset T.F, (G : Set T.F) ⊆ Set.range f ∧ (H : Set T.F) ⊆ Set.range f ∧
      x ∈ space G ∧ x ∉ space H ∧ ∀ y ∈ space G, y ∉ space H → v y = v x := by
  obtain ⟨F,hF,hxF⟩ := Submodule.mem_span_finite_of_mem_span (h.span.2 hx)
  obtain ⟨G,hG,hg⟩ := h.cuts.limit hu hc hv (p := fun a => v x ≤ a)
    (fun _ _ e b => b.trans e) F hF
  obtain ⟨H,hH,hh⟩ := h.cuts.limit hu hc hv (p := fun a => v x < a)
    (fun _ _ e b => lt_of_lt_of_le b e) F hF
  refine ⟨G,H,hG,hH,?_,?_,?_⟩
  · rw [hg];exact ⟨hxF,.inr le_rfl⟩
  · rw [hh]
    exact fun h => (lt_irrefl _) (h.2.resolve_left hx0)
  intro y hy hy'
  rw [hg] at hy
  rw [hh] at hy'
  have hn : y ≠ 0 := fun e => hy' ⟨hy.1,.inl e⟩
  exact le_antisymm (not_lt.mp fun e => hy' ⟨hy.1,.inr e⟩) (hy.2.resolve_left hn)

theorem Complete.value (h : Complete Y f u) (hu : ∀ i, Weight T (u i))
    (hc : MapClusterPt v atTop u) (hv : Weight T v)
    (x : T.F) (hx : x ∈ Y.C) (hx0 : x ≠ 0) : ∃ i, v (f i) = v x := by
  obtain ⟨G,H,hG,_,hxG,hxH,he⟩ := h.level hu hc hv x hx hx0
  have hn : ¬ (G : Set T.F) ⊆ space H :=
    fun hs => hxH ((Submodule.span_le.mpr hs) hxG)
  obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hn
  obtain ⟨i,rfl⟩ := hG hy
  exact ⟨i,he _ (subset_span hy) hn⟩

theorem Complete.isolate (h : Complete Y f u) (hu : ∀ i, Weight T (u i))
    (hc : MapClusterPt v atTop u) (hv : Weight T v) (hq : Y.Q v 1)
    (hr : ∀ i, ∃ q : ℚ, v (f i) = q)
    (F : Finset T.F) (hF : (F : Set T.F) ⊆ Y.C \ {0})
    (hi : ∀ w, Y.Q w 1 → (∀ x ∈ F, w x = v x) → Proportional w v) :
    ∃ G : Finset T.F, (G : Set T.F) ⊆ Set.range f ∧
      ∀ w, Y.Q w 1 → (∀ x ∈ G, w x = v x) → Proportional w v := by
  have encode (x : F) : ∃ a : Code T, (a.1 : Set T.F) ⊆ Set.range f ∧
      (a.2.1 : Set T.F) ⊆ Set.range f ∧ x.val ∈ space a.1 ∧ x.val ∉ space a.2.1 ∧
      ∀ y ∈ space a.1, y ∉ space a.2.1 → v y = a.2.2 := by
    obtain ⟨G,H,hG,hH,hxG,hxH,he⟩ := h.level hu hc hv x.val
      (hF x.property).1 (hF x.property).2
    obtain ⟨i,hix⟩ := h.value hu hc hv x.val (hF x.property).1 (hF x.property).2
    obtain ⟨q,hq⟩ := hr i
    exact ⟨(G,H,q),hG,hH,hxG,hxH,fun y h₁ h₂ => (he y h₁ h₂).trans (hix.symm.trans hq)⟩
  choose a ha using encode
  let s := Finset.univ.image a
  have hn : Names s (Set.range f) := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨(ha x).1,(ha x).2.1⟩
  have hf : Fits s v := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact (ha x).2.2.2.2
  have ht : Test Y s F := by
    refine ⟨hF,fun z hz hz' w hw hw' => ?_⟩
    have he (x) (hx : x ∈ F) : z x = v x := by
      let t : F := ⟨x,hx⟩
      have hb : a t ∈ s := Finset.mem_image_of_mem a (Finset.mem_univ t)
      exact (hz' _ hb x (ha t).2.2.1 (ha t).2.2.2.1).trans
        (hf _ hb x (ha t).2.2.1 (ha t).2.2.2.1).symm
    obtain ⟨r,hr,he'⟩ := hi z hz he
    obtain ⟨b,hb,hb'⟩ := hi w hw (fun x hx => (hw' x hx).trans (he x hx))
    refine ⟨b/r,div_pos hb hr,fun x => ?_⟩
    rw [he',hb',← mul_assoc,div_mul_cancel₀ _ hr.ne']
  obtain ⟨G,hG,hg⟩ := h.tests s hn ⟨F,ht⟩
  exact ⟨G,hG,hg.2 v hq hf⟩

end BCHM.Graphs.Wide
end
