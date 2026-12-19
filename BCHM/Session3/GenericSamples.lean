module
public import BCHM.Session3.GMainSamples
public import BCHM.Session3.WideFilter
public import BCHM.Session3.GenericLimit
public import BCHM.Session3.GenericSaturation
public import BCHM.Session3.GStepsCluster
import BCHM.Session3.GenericMarking
public import BCHM.Session3.GenericRows
public import BCHM.Session2.ResolutionProduct
import BCHM.Session3.ValPrime
import BCHM.Session3.ValShift
import BCHM.Session3.ValValue
import BCHM.Session3.ValCanonical
import BCHM.Session3.GStepsLate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Score estimates on a model displaying the cluster valuation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
variable {X T : Variety k} {Y Z : Chart T}

namespace WideTower
variable (D : WideTower Z)

lemma from_start (D : WideTower Z) (i : ℕ) (v : T.F → ℝ) (d : ℝ)
    (h : (D.P i).Q v d) : (D.Y 0).Q v d :=
  (D.later (Nat.zero_le _)).rings.2.2 _ _ ((D.selected i).1.2.2.2.2.2 _ _ h)

open DisplayedScore
/-- Any cluster at the displayed prime supplies a late divisorial sample.
Cofinality identifies a negative-valued function on each successive
complement, ruling out equality with the limiting order. -/
lemma late_sample (hp : p.Prime) (D : WideTower Z)
    (hfixed : ∀ W : Chart T, W.Q W.v W.q)
    (hrestore : ∀ W : Chart T, ∃ f ∈ W.C, W.v f = -1)
    (hY : D.Y 0 = Y) {b : Modification X Y.Y} {Θ : Divisor X} (A : DisplayedScore Y.base b Θ)
    (J : Prime X) (hj : SmoothPrime J) (ht : Θ J < 1)
    {v : T.F → ℝ} (hv : ∀ f, primeWeight J Θ (b.pull (Y.ι f)) = v f)
    (hc : MapClusterPt v atTop D.orderAt) (hC : ∀ i, NonnegativeOn (D.P i).C v)
    (n N : ℕ) :
    ∃ (i : ℕ) (w : X.F → ℝ) (l j : ℝ), n ≤ i ∧
      (∀ f, w (b.pull (Y.ι f)) = D.orderAt i f) ∧
      Divisorial X w ∧ Scores J Θ w 1 l ∧
      Value w J.divisor j ∧ 0 < l ∧ (N:ℝ)*l < j := by
  let F := comap D.orderAt (𝓝 v) ⊓ atTop
  have hF : F.NeBot := Filter.neBot_inf_comap_iff_map'.mpr hc
  have hφ : Tendsto D.orderAt F (𝓝 v) := tendsto_comap.mono_left inf_le_left
  have hφ' : Tendsto id F atTop := tendsto_id.mono_left inf_le_right
  let u := primeWeight J Θ
  let e := mapWeight (Y := Y.base) b
  have heu : e v = u := by
    funext x
    obtain ⟨f,rfl⟩ := (Y.ι.trans b.pull).surjective x
    exact (apply_mapWeight (Y := Y.base) (b := b) v f).trans (hv f).symm
  let w := e ∘ D.orderAt
  have hlim : Tendsto w F (𝓝 u) := by
    rw [← heu]
    exact ((continuous_mapWeight (Y := Y.base) b).tendsto _).comp hφ
  have hq (i) : Y.Q (D.orderAt i) 1 :=
    hY ▸ D.from_start i _ _ (Chart.normalized (hfixed _))
  choose l hl using fun i => A.scores hp J (hq i)
  have hd (i) : Divisorial X (w i) := by
    obtain ⟨f,_,hf⟩ := hrestore (D.P i)
    exact A.late_divisorial hp (W := (D.P i).base) (hY ▸ D.from_start i _ _ (hfixed _)) ⟨f,hf⟩
  have hne (i) : ¬Proportional (w i) u := by
    obtain ⟨f,hf,he⟩ := hrestore (D.P i)
    rintro ⟨r,hr,heq⟩
    have h : (D.P i).v f / (D.P i).q = r * v f :=
      (apply_mapWeight (Y := Y.base) (b := b) (D.orderAt i) f).symm.trans ((heq _).trans (congrArg (r * ·) (hv f)))
    have hp' : (0:ℝ) < (D.P i).q := by exact_mod_cast (D.P i).slope.1
    rw [he] at h
    exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr one_pos) hp').not_ge
      ((mul_nonneg hr.le (hC _ _ hf)).trans_eq h.symm)
  have h := late_along F A.regular hj ht w l hd hl (Eventually.of_forall hne) hlim N
  obtain ⟨i,⟨hpos,j,hj',hN⟩,hi⟩ := (h.and (hφ'.eventually (eventually_ge_atTop n))).exists
  exact ⟨i,w i,l i,j,hi,fun f => apply_mapWeight (Y := Y.base) (b := b) (D.orderAt i) f,hd i,hl i,hj',hpos,hN⟩

/-- Every tower sharing the finite list of weights, coordinates and
thresholds has the same cluster at the displayed prime. -/
lemma forced_cluster (hp : p.Prime) (D R : WideTower Z) {n : ℕ}
    (hY : D.Y 0 = R.Y 0)
    (hc : ∀ i ≤ n, D.c i = R.c i)
    (hf : ∀ i < n, D.f i = R.f i ∧ D.e i = R.e i)
    {b : Modification X (R.Y 0).Y} {Θ : Divisor X}
    (A : DisplayedScore (R.Y 0).base b Θ) (J : Prime X)
    {v : T.F → ℝ} (hq : (R.Y 0).Q v 1)
    (hv : ∀ f, primeWeight J Θ (b.pull ((R.Y 0).ι f)) = v f)
    (hvf : ∀ i, v (R.f i) = ((R.c i:ℝ) - R.c (i+1)) / ((R.e i:ℝ)*R.c 0))
    (hiso : ∀ w l, Scores J Θ w 1 l →
      (∀ i < n, w (b.pull ((R.Y 0).ι (R.f i))) = v (R.f i)) →
      Proportional w (primeWeight J Θ))
    {u : T.F → ℝ} (huq : (D.Y 0).Q u 1)
    (huf : ∀ i, u (D.f i) = ((D.c i:ℝ)-D.c (i+1)) / ((D.e i:ℝ)*D.c 0)) : u = v := by
  rw [hY] at huq
  obtain ⟨l,hl⟩ := A.scores hp J huq
  have hid (i) (hi : i < n) :
      mapWeight (Y := (R.Y 0).base) b u (b.pull ((R.Y 0).ι (R.f i))) = v (R.f i) := by
    rw [apply_mapWeight,hvf,← (hf i hi).1,huf,hc i hi.le,hc (i+1) hi,hc 0 (Nat.zero_le _),
      (hf i hi).2]
  obtain ⟨r,hr,he⟩ := hiso _ _ hl hid
  have huv : u = fun f => r*v f := by
    ext f
    have e := he (b.pull ((R.Y 0).ι f))
    rwa [apply_mapWeight,hv] at e
  have hs := ((R.Y 0).q_iff _ _).mp hq
  have ht := ((R.Y 0).q_iff _ _).mp huq
  rw [huv] at ht
  have h1 : 1 = r*1 := ht.2.2.unique (hs.rescale hr).2.2
  simpa [show r = 1 by linarith only [h1]] using huv

/-- The inserted coordinate measures the precise drop in threshold. -/
lemma forced_drop (D R : WideTower Z) {n : ℕ} (hc : ∀ i ≤ n, D.c i = R.c i)
    {v : T.F → ℝ}
    (huf : ∀ i, v (D.f i) = ((D.c i:ℝ)-D.c (i+1)) / ((D.e i:ℝ)*D.c 0))
    {η : ℝ} (he : (D.e n:ℝ)*v (D.f n) = η / R.c 0) :
    (D.c (n+1):ℝ) = R.c n - η := by
  have hp : 0 < (D.e n:ℝ) := by exact_mod_cast D.weight n
  have hq : 0 < (R.c 0:ℝ) := by exact_mod_cast R.pos 0
  rw [huf,hc n le_rfl,hc 0 (Nat.zero_le _),← div_div,
    ← mul_div_assoc,mul_div_cancel₀ _ hp.ne'] at he
  linarith only [(div_left_inj₀ hq.ne').mp he]

/-- A later prime tests every earlier row with an arbitrary nonzero
member of any intervening point system. -/
lemma normalized_row (D : WideTower Z) {j m i : ℕ} (hj : j ≤ i) (hm : m ≤ i)
    (hw : Weight T (D.P i).v) (hA : NonnegativeOn (D.P i).A (D.P i).v)
    {f : T.F} (hf : f ∈ spanOf T (D.I m)) (hn : f ≠ 0) :
    1 ≤ (∑ t ∈ Finset.range j, (D.e t:ℝ) * D.orderAt i (D.f t)) + (D.c j:ℝ)*D.orderAt i f := by
  obtain ⟨g,hg,hg',hle⟩ := terms hw hf hn
  have h₁ := ((D.generates i).order_le hw
    (fun x hx => hA x ((D.selected i).1.1 hx))
    ((D.later hm).rings.2.1 ((D.generates m).1 hg)) hg').trans hle
  have h₂ := (D.rows j i hj).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (D.c j:ℝ) by exact_mod_cast (D.pos j).le)))
  have hq : 0 < ((D.P i).q:ℝ) := by exact_mod_cast (D.P i).slope.1
  simp only [orderAt,← mul_div_assoc,← Finset.sum_div,← add_div]
  exact (one_le_div hq).mpr h₂

lemma row_prefix (D R : WideTower Z) {n i : ℕ} (hi : n+1 ≤ i)
    (hw : Weight T (D.P i).v) (hA : NonnegativeOn (D.P i).A (D.P i).v)
    (hI : ∀ j ≤ n, D.I j = R.I j) (hc : ∀ j ≤ n, D.c j = R.c j)
    (hf : ∀ j < n, D.f j = R.f j ∧ D.e j = R.e j)
    (e : T.F ≃+* X.F) {w : X.F → ℝ} (he : ∀ f, w (e f) = D.orderAt i f) :
    (∀ j ≤ n, ∀ g ∈ spanOf T (R.I n), g ≠ 0 → 1 ≤ evaluate (R.rowOn e j g) w) ∧
    (∀ g ∈ R.I 0,
      1 ≤ evaluate (R.rowOn e n g) w + (D.e n:ℝ)*w (e (D.f n)) +
        ((D.c (n+1):ℝ)-R.c n) * w (e g)) := by
  have hsum (j) (hj : j ≤ n) :
      (∑ t ∈ Finset.range j, (D.e t:ℝ) * D.orderAt i (D.f t)) =
        ∑ t ∈ Finset.range j, (R.e t:ℝ) * w (e (R.f t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have h := hf t ((Finset.mem_range.mp ht).trans_le hj)
    rw [h.1,h.2,he]
  constructor
  · intro j hj g hg hn
    rw [← hI n le_rfl] at hg
    have h := D.normalized_row (hj.trans (Nat.le_of_lt hi)) (Nat.le_of_lt hi) hw hA hg hn
    rw [R.evaluate_row,← hsum j hj,← hc j hj,he]
    exact h
  · intro g hg
    have hg' : g ∈ D.I 0 := (hI 0 (Nat.zero_le _)).symm ▸ hg
    have hz : g ≠ 0 := fun e => (D.generates 0).2.1 (e ▸ hg')
    have hm : g ∈ spanOf T (D.I 0) := by
      letI := T.scalars
      refine ⟨fun x => if x = g then 1 else 0,?_⟩
      rw [Finset.sum_eq_single_of_mem g hg']
      · simp [scalar]
      · intro x hx hne; simp [hne,scalar]
    have h := D.normalized_row hi (Nat.zero_le _) hw hA hm hz
    rw [Finset.sum_range_succ,hsum n le_rfl] at h
    rw [R.evaluate_row,he (D.f n),he g]
    linarith only [h]

end WideTower
end BCHM.Graphs.Generic
end
