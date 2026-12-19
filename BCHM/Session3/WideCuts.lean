module

public import BCHM.Types.Graphs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-! Finite-dimensional cuts of limiting orders. A countable list suffices
even over uncountable constants if it contains generators of each cut
of each approximating order on spans of finite parts of the list. -/
@[expose] public noncomputable section
open Filter Submodule
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Wide
variable {k : Type u} [Field k] {T : Variety k} {v : T.F → ℝ}
attribute [local instance] Variety.scalars

def space (F : Finset T.F) : Submodule k T.F := span k (F : Set T.F)

instance (F : Finset T.F) : FiniteDimensional k (space F) :=
  FiniteDimensional.span_of_finite k F.finite_toSet

def cut (hv : Weight T v) {p : ℝ → Prop} (hp : Monotone p) : Submodule k T.F where
  carrier := {x | x = 0 ∨ p (v x)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    change x = 0 ∨ p (v x) at hx
    change y = 0 ∨ p (v y) at hy
    change x+y = 0 ∨ p (v (x+y))
    rcases hx with rfl|hx
    · simpa using hy
    rcases hy with rfl|hy
    · simp [hx]
    by_cases h : x+y = 0
    · exact .inl h
    by_cases h₁ : x = 0
    · simp [h₁,hy]
    by_cases h₂ : y = 0
    · simp [h₂,hx]
    apply Or.inr
    apply hp (hv.2.2.2 x y h₁ h₂ h)
    rcases le_total (v x) (v y) with e|e
    · rwa [min_eq_left e]
    · rwa [min_eq_right e]
  smul_mem' := by
    intro c x hx
    change x = 0 ∨ p (v x) at hx
    change c • x = 0 ∨ p (v (c • x))
    rcases hx with rfl|hx
    · exact .inl (smul_zero _)
    rw [Algebra.smul_def]
    by_cases hz : algebraMap k T.F c * x = 0
    · exact .inl hz
    apply Or.inr
    rw [hv.2.2.1 _ _ (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),
      show v (algebraMap k T.F c) = 0 from hv.2.1 c,zero_add]
    exact hx

lemma generators (U : Submodule k T.F) [FiniteDimensional k U] :
    ∃ F : Finset T.F, 0 ∉ F ∧ space F = U := by
  obtain ⟨F,hF⟩ := (Submodule.fg_iff_finiteDimensional U).mpr inferInstance
  refine ⟨F.erase 0,by simp,?_⟩
  rw [← hF]
  refine le_antisymm (Submodule.span_mono (Finset.erase_subset _ _)) (Submodule.span_le.mpr ?_)
  intro x hx
  by_cases hz : x = 0
  · rw [hz];exact zero_mem _
  exact subset_span (Finset.mem_erase.mpr ⟨hz,hx⟩)

def ClosedCuts (f : ℕ → T.F) (u : ℕ → T.F → ℝ) : Prop :=
  ∀ (i : ℕ) (hi : Weight T (u i)) (q : ℚ) (F : Finset T.F), (F : Set T.F) ⊆ Set.range f →
    ∃ G : Finset T.F, (G : Set T.F) ⊆ Set.range f ∧
      space G = space F ⊓ cut hi (p := fun a => (q:ℝ) ≤ a) (fun _ _ h a => le_trans a h)

private lemma separate {u : ℕ → T.F → ℝ} (hu : ∀ i, Weight T (u i))
    (hc : MapClusterPt v atTop u) (hv : Weight T v) {p : ℝ → Prop} (hp : Monotone p)
    (U : Submodule k T.F) [FiniteDimensional k U] (x : T.F) (hx : x ∉ cut hv hp) :
    ∃ i : ℕ, ∃ q : ℚ, U ⊓ cut hv hp ≤
      cut (hu i) (p := fun a => (q:ℝ) ≤ a) (fun _ _ h a => le_trans a h) ∧ u i x < q := by
  obtain ⟨F,hz,hF⟩ := generators (U ⊓ cut hv hp)
  have hx' : ¬ p (v x) := fun h => hx (.inr h)
  have hlt (y) (hy : y ∈ F) : v x < v y := by
    have h : y ∈ U ⊓ cut hv hp := hF ▸ (show y ∈ space F from subset_span hy)
    have h0 : y ≠ 0 := fun he => hz (he ▸ hy)
    exact lt_of_not_ge fun he => hx' (hp he (h.2.resolve_left h0))
  obtain ⟨q,hxq,hq⟩ : ∃ q : ℚ, v x < q ∧ ∀ y ∈ F, (q:ℝ) < v y := by
    rcases F.eq_empty_or_nonempty with h|h
    · obtain ⟨q,hq⟩ := exists_rat_gt (v x)
      exact ⟨q,hq,by simp [h]⟩
    obtain ⟨z,hz,hm⟩ := F.exists_min_image v h
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (hlt _ hz)
    exact ⟨q,hq,fun _ hy => hq'.trans_le (hm _ hy)⟩
  have he : ∀ᶠ w : T.F → ℝ in 𝓝 v, w x < q ∧ ∀ y ∈ F, (q:ℝ) < w y := by
    refine ((continuous_apply x).continuousAt.eventually (gt_mem_nhds hxq)).and ?_
    exact (eventually_all_finset F).mpr fun y hy =>
      (continuous_apply y).continuousAt.eventually (lt_mem_nhds (hq y hy))
  obtain ⟨i,hi,hi'⟩ := (hc.frequently he).exists
  refine ⟨i,q,?_,hi⟩
  rw [← hF]
  exact Submodule.span_le.mpr fun y hy => .inr (hi' y hy).le

/-- Repeated intersections suffice. The process stops by the dimension
of the current span, without enumerating all scalar combinations. -/
theorem ClosedCuts.limit {f : ℕ → T.F} {u : ℕ → T.F → ℝ} (h : ClosedCuts f u)
    (hu : ∀ i, Weight T (u i)) (hc : MapClusterPt v atTop u) (hv : Weight T v)
    {p : ℝ → Prop} (hp : Monotone p) (F : Finset T.F) (hf : (F : Set T.F) ⊆ Set.range f) :
    ∃ G : Finset T.F, (G : Set T.F) ⊆ Set.range f ∧ space G = space F ⊓ cut hv hp := by
  by_cases he : space F ≤ cut hv hp
  · exact ⟨F,hf,(inf_eq_left.mpr he).symm⟩
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
    (show ¬(space F : Set T.F) ⊆ cut hv hp from he)
  have hz : x ≠ 0 := fun he => hx' (he ▸ zero_mem _)
  obtain ⟨i,q,hsub,hlt⟩ := separate hu hc hv hp (space F) x hx'
  obtain ⟨G,hg,heq⟩ := h i (hu i) q F hf
  have hsmall : space G < space F := by
    rw [heq]
    exact lt_of_le_not_ge inf_le_left fun h' => hlt.not_ge ((h' hx).2.resolve_left hz)
  have hdim := Submodule.finrank_lt_finrank_of_lt hsmall
  obtain ⟨B,hb,hB⟩ := ClosedCuts.limit h hu hc hv hp G hg
  refine ⟨B,hb,hB.trans (le_antisymm (inf_le_inf_right _ hsmall.le) ?_)⟩
  rw [heq]
  exact le_inf (le_inf inf_le_left hsub) inf_le_right
termination_by Module.finrank k (space F)

end BCHM.Graphs.Wide
end
