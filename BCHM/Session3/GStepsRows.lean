module

public import BCHM.GraphsSteps
public import BCHM.Session3.WideTower
public import BCHM.Session3.GStepsCluster
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Saturation of the rows on a marked tower. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {T : Variety k} {Z Y : Chart T} {v : T.F → ℝ}

private lemma Transition.ideal (h : Transition Z Y) : Z.m ⊆ Y.m := by
  rw [h.2.1]
  exact Set.inter_subset_right

lemma Descendant.rings (h : Descendant Z Y) :
    Z.A ⊆ Y.A ∧ Z.m ⊆ Y.m ∧ ∀ v d, Y.Q v d → Z.Q v d := by
  induction h with
  | refl => exact ⟨Set.Subset.rfl,Set.Subset.rfl,fun _ _ h => h⟩
  | tail _ ht ih =>
    exact ⟨ih.1.trans ht.1.1,ih.2.1.trans ht.1.ideal,
      fun v d h => ih.2.2 v d (ht.1.2.2.2.2.2 v d h)⟩

private lemma Transition.nonnegative (h : Transition Z Y) (hw : Weight T v)
    (hC : NonnegativeOn Z.C v) (hA : NonnegativeOn Y.A v) : NonnegativeOn Y.C v := by
  obtain ⟨s,_,hs,_,hi,he⟩ := h.2.2.1
  rw [he]
  rintro f ⟨n,hn⟩
  by_cases hf : f = 0
  · rw [hf,hw.1]
  have h₁ := hC _ hn
  have h₂ := hA _ hi
  rw [hw.inverse] at h₂
  rw [hw.2.2.1 _ _ (pow_ne_zero _ hs) hf,hw.pow s hs] at h₁
  exact h₁.trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg _) (neg_nonneg.mp h₂)))

private lemma Descendant.nonnegative (h : Descendant Z Y) (hw : Weight T v)
    (hC : NonnegativeOn Z.C v) (hA : NonnegativeOn Y.A v) : NonnegativeOn Y.C v := by
  induction h with
  | refl => exact hC
  | tail _ ht ih =>
    exact ht.1.nonnegative hw (ih fun f hf => hA f (ht.1.1 hf)) hA

lemma GeneratesIdeal.order_le {I : Finset T.F} (h : GeneratesIdeal Z I)
    (hw : Weight T v) (hA : NonnegativeOn Z.A v) {g : T.F} (hg : g ∈ Z.m) (hn : g ≠ 0) :
    idealOrder (I : Set T.F) v ≤ v g := by
  obtain ⟨a,ha,he⟩ := h.2.2 g hg
  rw [he] at hn ⊢
  obtain ⟨f,hf,hf',hle⟩ := hw.term_of_sum I (fun f => a f * f) hn
  have hfn := right_ne_zero_of_mul hf'
  rw [hw.2.2.1 _ _ (left_ne_zero_of_mul hf') hfn] at hle
  have hb : BddBelow {t | ∃ f ∈ (I : Set T.F), f ≠ 0 ∧ t = v f} :=
    ⟨0,by rintro t ⟨x,hx,_,rfl⟩; exact hA x (h.1 hx).1⟩
  exact (csInf_le hb ⟨f,hf,hfn,rfl⟩).trans ((le_add_of_nonneg_left (hA _ (ha f hf))).trans hle)

namespace WideTower
variable (R : WideTower Z)

private def normalizedV (i : ℕ) : T.F → ℝ := fun f => (R.P i).v f / (R.P i).q
private def profile (i : ℕ) (u : T.F → ℝ) := ∑ j ∈ Finset.range i, (R.e j:ℝ)*u (R.f j)

lemma later {i l : ℕ} (h : i ≤ l) : Descendant (R.Y i) (R.Y l) := by
  induction l, h using Nat.le_induction with
  | base => exact .refl
  | succ l _ ih => exact Relation.ReflTransGen.trans ih (R.next l)

lemma generators (i : ℕ) :
    ∃ f ∈ (R.I i : Set T.F), f ≠ 0 := by
  by_contra h
  have he (v : T.F → ℝ) : idealOrder (R.I i : Set T.F) v = 0 := by
    have hh : {t | ∃ f ∈ (R.I i : Set T.F), f ≠ 0 ∧ t = v f} = (∅ : Set ℝ) :=
      Set.eq_empty_of_forall_notMem fun _ ⟨f,hf,hn,_⟩ => h ⟨f,hf,hn⟩
    rw [idealOrder,hh,Real.sInf_empty]
  have h' := R.rows 0 i (Nat.zero_le _)
  rw [he,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] at h'
  exact (show 0 < ((R.P i).q:ℝ) by exact_mod_cast (R.P i).slope.1).not_ge h'

private lemma lower_row
    (hw : ∀ i, Weight T (R.P i).v) (hA : ∀ i, NonnegativeOn (R.P i).A (R.P i).v)
    (hu : MapClusterPt v atTop R.normalizedV) (j i : ℕ) {f : T.F}
    (hf : f ∈ (R.Y i).m) (hn : f ≠ 0) :
    1 ≤ R.profile j v + (R.c j:ℝ)*v f := by
  have hc : Continuous (fun u : T.F → ℝ => R.profile j u + (R.c j:ℝ)*u f) := by
    unfold profile
    apply Continuous.add
    · exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_apply (R.f i))
    · exact continuous_const.mul (continuous_apply f)
  apply (isClosed_le continuous_const hc).mem_of_mapClusterPt hu
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with l hle hj
  have hq : 0 < ((R.P l).q:ℝ) := by exact_mod_cast (R.P l).slope.1
  have h₁ := (R.generates l).order_le (hw l)
    (fun x hx => hA l x ((R.selected l).1.1 hx)) ((R.later hle).rings.2.1 hf) hn
  have h₂ := (R.rows j l hj).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (R.c j:ℝ) by exact_mod_cast (R.pos j).le)))
  change 1 ≤ R.profile j (R.normalizedV l) + (R.c j:ℝ)*R.normalizedV l f
  simp only [profile,normalizedV,← mul_div_assoc,← Finset.sum_div,← add_div]
  exact (one_le_div hq).mpr h₂

private lemma lower_point
    (hw : ∀ i, Weight T (R.P i).v) (hA : ∀ i, NonnegativeOn (R.P i).A (R.P i).v)
    (hu : MapClusterPt v atTop R.normalizedV) (j : ℕ) {f : T.F}
    (hf : f ∈ (R.Y j).m) (hn : f ≠ 0) :
    1 / (R.c 0:ℝ) ≤ v f := by
  have hc : 0 < (R.c 0:ℝ) := by exact_mod_cast R.pos 0
  apply (div_le_iff₀' hc).mpr
  simpa [profile] using R.lower_row hw hA hu 0 j hf hn

private lemma saturated_rows (hw : Weight T v)
    (hv : ∀ i, (R.P i).AtPoint v)
    (hd : ℕ → ℝ) (hd' : ∀ i, hd i ≤ 1)
    (hQ : ∀ i, (R.P i).Q v (hd i)) (hC : NonnegativeOn (R.Y 0).C v)
    (hlo : ∀ j i, ∀ f ∈ (R.Y i).m, f ≠ 0 → 1 ≤ R.profile j v + (R.c j:ℝ)*v f) :
    (R.Y 0).Q v 1 ∧
      (∀ i, idealOrder (R.I i) v = 1/(R.c 0:ℝ)) ∧
      ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0) := by
  have hreg (i) : NonnegativeOn (R.Y i).A v :=
    fun f hf => (hv i).1 f ((R.selected i).1.1 hf)
  have hbar (i) : NonnegativeOn (R.P i).C v :=
    (R.selected i).1.nonnegative hw
      ((R.later (Nat.zero_le _)).nonnegative hw hC (hreg i)) (hv i).1
  have ne (i) : {t | ∃ f ∈ (R.I i : Set T.F), f ≠ 0 ∧ t = v f}.Nonempty := by
    obtain ⟨f,hf,hn⟩ := R.generators i
    exact ⟨_,f,hf,hn,rfl⟩
  have hc (i) : 0 < (R.c i:ℝ) := by exact_mod_cast R.pos i
  have lower (j i) : 1 ≤ R.profile j v + (R.c j:ℝ)*idealOrder (R.I i) v := by
    rw [← sub_le_iff_le_add',← div_le_iff₀' (hc j)]
    apply le_csInf (ne i)
    rintro t ⟨f,hf,hn,rfl⟩
    rw [div_le_iff₀' (hc j), sub_le_iff_le_add']
    exact hlo j i f ((R.generates i).1 hf) hn
  have upper (j) : R.profile j v + (R.c j:ℝ)*idealOrder (R.I j) v ≤ hd j :=
    R.supports j v _ (hQ j) (hv j) (hbar j)
  have heq (i) : hd i = 1 :=
    le_antisymm (hd' i) ((lower i i).trans (upper i))
  have hrow (i) : R.profile i v + (R.c i:ℝ)*idealOrder (R.I i) v = 1 :=
    le_antisymm ((upper i).trans (hd' i)) (lower i i)
  have hval (i) : idealOrder (R.I i) v = 1/(R.c 0:ℝ) := by
    have hu : idealOrder (R.I i) v ≤ idealOrder (R.I 0) v := by
      apply le_csInf (ne 0)
      rintro t ⟨f,hf,hn,rfl⟩
      exact (R.generates i).order_le hw (hreg i)
        ((R.later (Nat.zero_le _)).rings.2.1 ((R.generates 0).1 hf)) hn
    apply le_antisymm
    · apply hu.trans
      rw [le_div_iff₀' (hc 0)]
      simpa [profile] using (hrow 0).le
    · rw [div_le_iff₀' (hc 0)]
      simpa [profile] using lower 0 i
  have hs (i) : R.profile i v + (R.c i:ℝ)/(R.c 0:ℝ) = 1 := by
    simpa only [hval,mul_one_div] using hrow i
  refine ⟨(R.selected 0).1.2.2.2.2.2 _ _ ((heq 0) ▸ hQ 0),hval,fun i => ?_⟩
  have h₁ := hs i
  have h₂ := hs (i+1)
  unfold profile at h₁ h₂
  rw [Finset.sum_range_succ] at h₂
  have he : 0 < (R.e i:ℝ) := by exact_mod_cast R.weight i
  have h₃ : (R.e i:ℝ)*v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / (R.c 0:ℝ) := by
    rw [sub_div]
    linarith
  rw [eq_div_iff (mul_pos he (hc 0)).ne',mul_left_comm,← mul_assoc]
  exact (eq_div_iff (hc 0).ne').mp h₃

/-- Use compactness at each fixed stage. The zeroth row bounds every
nonzero element of every marked maximal ideal uniformly away from zero.
Consequently the limiting weight still has each of the prescribed centres. -/
theorem cluster_of_fixed [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hfixed : ∀ Y : Chart T, Y.Q Y.v Y.q)
    (hreg : ∀ Y : Chart T, NonnegativeOn Y.A Y.v)
    (hweight : ∀ {Y : Chart T} {u d}, Y.Q u d → Weight T u)
    (hpoint : ∀ {Y : Chart T} {u d}, Y.Q u d → 0 < idealOrder Y.m u → Y.AtPoint u) :
    ∃ u : T.F → ℝ, ClusterPt u (map (fun i => fun f => (R.P i).v f / (R.P i).q) atTop) ∧
      (R.Y 0).Q u 1 ∧ NonnegativeOn (R.Y 0).C u ∧
      (∀ i, idealOrder (R.I i) u = 1/(R.c 0:ℝ)) ∧
      (∀ i, u (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0)) ∧
      ∀ i, (R.P i).AtPoint u := by
  have hq (i l) (hle : i ≤ l) : (R.Y i).Q (R.normalizedV l) 1 :=
    (R.later hle).rings.2.2 _ _ ((R.selected l).1.2.2.2.2.2 _ _
      (Chart.normalized (hfixed (R.P l))))
  obtain ⟨u,_,hu⟩ := ((R.Y 0).compact_Q hp).exists_mapClusterPt
    (u := R.normalizedV) (f := atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun l =>
      ⟨1,le_rfl,hq 0 l (Nat.zero_le _)⟩)))
  have hsub (i) : ∃ d ≤ 1, (R.P i).Q u d := by
    apply ((R.P i).compact_Q hp).isClosed.mem_of_mapClusterPt hu
    filter_upwards [eventually_ge_atTop (i+1)] with l hle
    exact ⟨1,le_rfl,(R.selected i).2.rings.2.2 _ _ (hq _ _ hle)⟩
  choose d hd hQ using hsub
  have hw (i) := hweight (hfixed (R.P i))
  have hA (i) := hreg (R.P i)
  have hpoint' (i) : (R.P i).AtPoint u := by
    apply hpoint (hQ i)
    obtain ⟨f,hf,hn⟩ := R.generators i
    have hm := (R.selected i).1.ideal ((R.generates i).1 hf)
    refine (div_pos one_pos (show 0 < (R.c 0:ℝ) by exact_mod_cast R.pos 0)).trans_le
      (le_csInf ⟨u f,f,hm,hn,rfl⟩ ?_)
    rintro _ ⟨g,hg,hgn,rfl⟩
    exact R.lower_point hw hA hu (i+1) ((R.selected i).2.rings.2.1 hg) hgn
  have hC : NonnegativeOn (R.Y 0).C u := by
    intro f hf
    obtain ⟨i,hi⟩ := R.cofinal f hf
    exact (hpoint' i).1 _ ((R.selected i).1.1 hi)
  obtain ⟨hq',hi,hf⟩ := R.saturated_rows (hweight (hQ 0)) hpoint' d hd hQ hC
    (fun j i _ => R.lower_row hw hA hu j i)
  exact ⟨u,hu,hq',hC,hi,hf,hpoint'⟩

end WideTower
end BCHM.Graphs
end
end
