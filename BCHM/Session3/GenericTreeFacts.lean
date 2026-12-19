module

public import BCHM.Session3.GenericTreePoints
public import BCHM.Session3.GenericMarked
import BCHM.Session3.GStepsTower
import BCHM.Session3.GenericTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The limiting order over the marked prime

The uniform lower bound on the prime ideal passes to a cluster point.
No identification of the residue field with the ground field is used.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T : Variety k} {Z Y : Chart T}

theorem transport_center (ha : Descendant Z Y) {v : T.F → ℝ}
    (h : Y.AtPoint v) (hu : NonnegativeOn Y.C v) :
    Z.AtPoint v ∧ NonnegativeOn Z.C v := by
  obtain ⟨hA,hm,-⟩ := descendant_data ha
  refine ⟨⟨fun _ hf => h.1 _ (hA hf),fun _ hf => h.2 _ (hm hf)⟩,?_⟩
  suffices Z.C ⊆ Y.C from fun g hg => hu g (this hg)
  clear h hu hA hm
  induction ha with
  | refl => exact Set.Subset.rfl
  | tail _ step ih =>
    obtain ⟨s,_,_,_,_,he⟩ := step.1.2.2.1
    rw [he]
    exact fun g hg => ⟨0,by simpa using ih hg⟩

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

omit alg in
private lemma Chart.rescale_q {v : T.F → ℝ} {d r : ℝ} (h : Y.Q v d) (hr : 0 < r) :
    Y.Q (fun f => r*v f) (r*d) := by
  obtain ⟨a,s,⟨K,ha⟩,hs,rfl⟩ := h
  exact ⟨_,_,⟨K,ha.rescale hr⟩,hs.rescale hr,by ring⟩

namespace Tower
variable {B : Marks Z} {a : ℝ} (R : Tower B Y a)

omit alg in
private lemma from_start (i : ℕ) : Descendant Y (R.Y i) := by
  induction i with
  | zero => rw [R.start]; exact .refl
  | succ i ih => exact Relation.ReflTransGen.tail ih ⟨R.step i,R.failed _⟩

omit alg in
private lemma later {i j : ℕ} (h : i ≤ j) : Descendant (R.Y i) (R.Y j) := by
  induction j, h using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact Relation.ReflTransGen.tail ih ⟨R.step j,R.failed _⟩

omit alg in
private lemma bound_at_ideal (hp : 0 < a)
    (hreg : ∀ X : Chart T, NonnegativeOn X.A X.v)
    (hgap : ∀ i, B.val (R.Y (i+1)).v < ((R.Y (i+1)).q:ℝ))
    (i : ℕ) :
    (∃ g ∈ (R.Y i).m, g ≠ 0) ∧
      ∀ f ∈ (R.Y i).m, f ≠ 0 → 1/a ≤
        (((R.Y (i+1)).q:ℝ) - B.val (R.Y (i+1)).v)⁻¹ * (R.Y (i+1)).v f := by
  have h := R.upper i
  have h' := hgap i
  constructor
  · by_contra hn
    have he : {t | ∃ g ∈ (R.Y i).m, g ≠ 0 ∧ t = (R.Y (i+1)).v g} = (∅ : Set ℝ) :=
      Set.eq_empty_of_forall_notMem fun _ ⟨g,hg,hgn,_⟩ => hn ⟨g,hg,hgn⟩
    rw [idealOrder,he,Real.sInf_empty,mul_zero,add_zero] at h
    exact h'.not_ge h
  · intro f hf hn
    have hb : BddBelow {t | ∃ g ∈ (R.Y i).m, g ≠ 0 ∧ t = (R.Y (i+1)).v g} := by
      refine ⟨0,?_⟩
      rintro t ⟨g,hg,_,rfl⟩
      exact hreg _ g ((R.step i).1 hg.1)
    have hl : idealOrder (R.Y i).m (R.Y (i+1)).v ≤ (R.Y (i+1)).v f :=
      csInf_le hb ⟨f,hf,hn,rfl⟩
    rw [le_inv_mul_iff₀ (sub_pos.mpr h'),mul_one_div,div_le_iff₀' hp]
    exact (sub_le_iff_le_add'.mpr h).trans (mul_le_mul_of_nonneg_left hl hp.le)

include alg ch R in
theorem limit_of_fixed (hp : p.Prime) (ha : Descendant Z Y)
    (hb : Positive Z B.val Z.m 0) (hp' : 0 < a)
    (hord : ∀ {V : Variety k}, IsNormal V.S → ∀ (P : Prime V) (L : Divisor V),
      IsCanonical L → RCartier (L+0) → Discrepancy V (fun f => (ord P f:ℝ)) 1)
    (hfixed : ∀ X : Chart T, X.PrimeOrder X.v ∧ X.Q X.v X.q ∧ 0 < X.q)
    (hreg : ∀ X : Chart T, NonnegativeOn X.A X.v)
    (hpoint : ∀ {X : Chart T} {u d}, X.Q u d → NonnegativeOn X.A u) :
    ∃ (u : T.F → ℝ) (d : ℝ), Y.Q u d ∧ d - B.val u ≤ 1 ∧
      NonnegativeOn Y.C u ∧ Y.AtPoint u ∧
      ∀ f ∈ Y.m, f ≠ 0 → 1/a ≤ u f := by
  have hpos (v d) (hv : Y.PrimeOrder v) (hd : Y.Q v d) : B.val v < d := by
    simpa only [zero_mul,add_zero] using hb v ((descendant_data ha).2.2.1 v hv) d
      ((descendant_data ha).2.2.2 v d hd)
  have hq (i) : Y.Q (R.Y i).v (R.Y i).q :=
    (descendant_data (R.from_start i)).2.2.2 _ _ (hfixed _).2.1
  have hgap (i) : B.val (R.Y (i+1)).v < ((R.Y (i+1)).q:ℝ) :=
    hpos _ _ ((descendant_data (R.from_start _)).2.2.1 _ (hfixed _).1) (hq _)
  let r := fun i => (((R.Y (i+1)).q:ℝ) - B.val (R.Y (i+1)).v)⁻¹
  have hr (i) : 0 < r i := inv_pos.mpr (sub_pos.mpr (hgap i))
  let w : ℕ → T.F → ℝ := fun i f => r i * (R.Y (i+1)).v f
  have hw (i) : ∃ d, Y.Q (w i) d ∧ d - B.val (w i) ≤ 1 := by
    refine ⟨_,Chart.rescale_q (hq (i+1)) (hr i),?_⟩
    have hsm : B.val (w i) = r i * B.val (R.Y (i+1)).v := by
      unfold Graphs.Marks.val
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [hsm,← mul_sub]
    exact (inv_mul_cancel₀ (sub_pos.mpr (hgap i)).ne').le
  obtain ⟨u,⟨d,hd,hd'⟩,hu⟩ := (Graphs.Chart.compact_marked hp hord Y.base B hpos).exists_mapClusterPt
    (u := w) (f := atTop) (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hw)))
  have hbound := R.bound_at_ideal hp' hreg hgap
  have hlow (f) (hf : f ∈ Y.m) (hn : f ≠ 0) : 1/a ≤ u f := by
    apply (isClosed_le continuous_const (continuous_apply f)).mem_of_mapClusterPt hu
    exact Eventually.of_forall fun i => (hbound i).2 f ((descendant_data (R.from_start i)).2.1 hf) hn
  have hC : NonnegativeOn Y.C u := by
    intro f hf
    obtain ⟨i,hi⟩ := exists_nat_gt (-Y.v f)
    have hA := R.pole i f hf (by linarith)
    apply (isClosed_le continuous_const (continuous_apply f)).mem_of_mapClusterPt hu
    filter_upwards [eventually_ge_atTop i] with j hj
    exact mul_nonneg (hr j).le (hreg _ _ ((descendant_data (R.later (Nat.succ_le_succ hj))).1 hA))
  exact ⟨u,d,hd,hd',hC,⟨hpoint hd,fun f hf hn => (div_pos one_pos hp').trans_le
    (hlow f hf hn)⟩,hlow⟩

end Tower

include alg ch in
theorem facts (hp : p.Prime) : Tree.Facts T := by
  refine ⟨fun {_ _ _ _} h₁ h₂ h₃ h₄ => plt_subtract h₁ h₂ h₃ h₄,
    fun Z => fixedDiscrepancy hp Z.base,fun W => W.compact_Q hp,?_,?_,
    fun {_ _} ha {_} h hu => transport_center ha h hu,prime_minimum,
    persistenceBound,fun {Z Y} B I hi hz ho {_} he =>
      rational_floor (Y := Y.base) B I hi hz ho he⟩
  · intro Z X ha B hb a ha' R
    exact R.limit_of_fixed hp ha hb ha'
      (fun {_} hX E N hn hk => discrepancy_prime hp hX E N hn hk)
      (fun W => fixedDiscrepancy hp W.base)
      (fun W => chart_nonnegative (fixedDiscrepancy hp W.base).2.1)
      (fun {_ _ _} h => chart_nonnegative h)
  · intro Z Y _ B I hi hz c h w d hq hw hn
    exact strictSupportAlong hp Y.base B I hi hz c h w d hq (centered_floor Y hw) hn

end BCHM.Graphs.Generic
end
