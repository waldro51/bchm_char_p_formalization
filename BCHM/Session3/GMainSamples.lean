module
public import BCHM.Session3.WideFilter
public import BCHM.Session3.GMainLimit
public import BCHM.Session3.GMainSaturation
public import BCHM.Session3.GStepsCluster
import BCHM.Session3.GStepsMarking
public import BCHM.Session3.GStepsRows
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
namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
variable {X T : Variety k} {Y Z : Chart T}

/-- A regular model for the fixed bare discrepancy. -/
structure DisplayedScore (Y : Chart T) (b : Modification X Y.Y) (Θ : Divisor X) where
  K : Divisor X
  regular : Regular X
  canonical : IsCanonical K
  pushes : PushesTo b K Y.K
  pulls : PullsTo b (Y.K+Y.bareBoundary) (K+Θ)

namespace DisplayedScore
variable {b : Modification X Y.Y} {Θ : Divisor X} (A : DisplayedScore Y b Θ)
variable {v : T.F → ℝ} {d : ℝ}

def mapWeight (b : Modification X Y.Y) (v : T.F → ℝ) : X.F → ℝ :=
  v ∘ (Y.ι.trans b.pull).symm

@[simp] lemma apply_mapWeight (v : T.F → ℝ) (f : T.F) :
    mapWeight (Y := Y) b v (b.pull (Y.ι f)) = v f := by simp [mapWeight]

lemma continuous_mapWeight (b : Modification X Y.Y) :
    Continuous (mapWeight (Y := Y) b) :=
  continuous_pi fun _ => continuous_apply _

include A in
lemma pair (hp : p.Prime) (h : Y.Q v d) :
    PairDiscrepancy A.K Θ (mapWeight (Y := Y) b v) d := by
  have hm : SubPair A.K Θ := ⟨A.regular.normal,A.canonical,A.regular.realCartier _⟩
  exact (crepantChange hp A.regular.normal b Y.K Y.bareBoundary A.K Θ
    Y.barePair hm A.pushes A.pulls _ _).mp ((Y.q_iff _ _).mp h)

include A in
lemma scores (hp : p.Prime) (J : Prime X) (h : Y.Q v d) :
    ∃ l, Scores J Θ (mapWeight (Y := Y) b v) d l := by
  have hv := A.pair hp h
  obtain ⟨a,ha⟩ := hv.ordinary_exists A.regular
  obtain ⟨j,hj⟩ := RCartier.value_exists J.divisor (A.regular.realCartier _) hv.2.1
  obtain ⟨t,ht⟩ := RCartier.value_exists Θ (A.regular.realCartier _) hv.2.1
  have h0 : SubPair A.K 0 := ⟨A.regular.normal,A.canonical,A.regular.realCartier _⟩
  exact ⟨_,a,t,j,ha,ht,hj,hv.2.2.unique
    ((ha.pair_zero h0).subtract A.regular (by simpa using ht)).2.2,rfl⟩

include A in
lemma compact_bound (hp : p.Prime) (J : Prime X) (f : X.F) :
    ∃ C : ℝ, 0 < C ∧ ∀ v l, Y.Q v 1 →
      Scores J Θ (mapWeight (Y := Y) b v) 1 l →
      mapWeight (Y := Y) b v f + |l| ≤ C := by
  let S := {w : T.F → ℝ | ∃ d ≤ 1, Y.Q w d}
  let e := mapWeight (Y := Y) b
  have he : Continuous e := continuous_mapWeight _
  have hc : Set.MapsTo e S {v | Centered X v} := by
    rintro w ⟨d,_,h⟩
    exact (A.pair hp h).2.1
  obtain ⟨t,ht,ht'⟩ := RCartier.continuous_value A.regular.normal Θ
    (A.regular.realCartier _)
  obtain ⟨j,hj,hj'⟩ := RCartier.continuous_value A.regular.normal J.divisor
    (A.regular.realCartier _)
  have hF : ContinuousOn (fun w => e w f + |1 + t (e w) - j (e w)|) S :=
    ((continuous_apply f).comp he).continuousOn.add
      ((continuousOn_const.add (ht.comp he.continuousOn hc)).sub
        (hj.comp he.continuousOn hc)).abs
  obtain ⟨C,hC⟩ := ((Y.compact_Q hp).image_of_continuousOn hF).bddAbove
  refine ⟨max C 1,lt_max_of_lt_right one_pos,fun w l hw hs => ?_⟩
  have hws : w ∈ S := ⟨1,le_rfl,hw⟩
  have hew : Centered X (e w) := hc hws
  obtain ⟨a,z,u,_,hz,hu,heq,hl⟩ := hs
  have ht'' := Value.unique hew.1 A.regular.normal (ht' _ hew) hz
  have hj'' := Value.unique hew.1 A.regular.normal (hj' _ hew) hu
  have hlt : l = 1 + t (e w) - j (e w) := by linarith
  rw [hlt]
  exact (hC ⟨w,hws,rfl⟩).trans (le_max_left _ _)

include A in
lemma late_divisorial (hp : p.Prime) {W : Chart T} (h : Y.Q W.v W.q)
    (hne : ∃ f, W.v f = -1) :
    Divisorial X (mapWeight (Y := Y) b (fun f => W.v f / W.q)) := by
  let u := fun f => W.v f / (W.q:ℝ)
  have hq : 0 < (W.q:ℝ) := by exact_mod_cast W.slope.1
  have h' : Y.Q u 1 := by
    obtain ⟨a,s,⟨K,ha⟩,hs,h⟩ := h
    have he : u ∘ Y.ι.symm = fun f => (W.q:ℝ)⁻¹ * (W.v ∘ Y.ι.symm) f := by
      ext; simp [u,div_eq_inv_mul]
    unfold Chart.Q
    rw [he]
    refine ⟨_,_,⟨K,ha.rescale (inv_pos.mpr hq)⟩,hs.rescale (inv_pos.mpr hq),?_⟩
    calc
      (1:ℝ) = (W.q:ℝ)⁻¹ * (a - (1-(Y.q:ℝ))*s) := by rw [← h,inv_mul_cancel₀ hq.ne']
      _ = _ := by ring
  apply discretePairIsDivisorial hp _ _ _ _ (A.pair hp h')
  · obtain ⟨f,hf⟩ := hne
    refine ⟨b.pull (Y.ι f),?_⟩
    rw [apply_mapWeight]
    exact div_ne_zero (by rw [hf];norm_num) hq.ne'
  refine ⟨(W.q:ℝ)⁻¹,inv_pos.mpr hq,fun g =>
    ⟨ord W.S (W.ι ((Y.ι.trans b.pull).symm g)),?_⟩⟩
  exact div_eq_inv_mul _ _

end DisplayedScore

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
    (hY : D.Y 0 = Y) {b : Modification X Y.Y} {Θ : Divisor X} (A : DisplayedScore Y b Θ)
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
  let e := mapWeight (Y := Y) b
  have heu : e v = u := by
    funext x
    obtain ⟨f,rfl⟩ := (Y.ι.trans b.pull).surjective x
    exact (apply_mapWeight (Y := Y) (b := b) v f).trans (hv f).symm
  let w := e ∘ D.orderAt
  have hlim : Tendsto w F (𝓝 u) := by
    rw [← heu]
    exact ((continuous_mapWeight (Y := Y) b).tendsto _).comp hφ
  have hq (i) : Y.Q (D.orderAt i) 1 :=
    hY ▸ D.from_start i _ _ (Chart.normalized (hfixed _))
  choose l hl using fun i => A.scores hp J (hq i)
  have hd (i) : Divisorial X (w i) := by
    obtain ⟨f,_,hf⟩ := hrestore (D.P i)
    exact A.late_divisorial hp (W := D.P i) (hY ▸ D.from_start i _ _ (hfixed _)) ⟨f,hf⟩
  have hne (i) : ¬Proportional (w i) u := by
    obtain ⟨f,hf,he⟩ := hrestore (D.P i)
    rintro ⟨r,hr,heq⟩
    have h : (D.P i).v f / (D.P i).q = r * v f :=
      (apply_mapWeight (Y := Y) (b := b) (D.orderAt i) f).symm.trans ((heq _).trans (congrArg (r * ·) (hv f)))
    have hp' : (0:ℝ) < (D.P i).q := by exact_mod_cast (D.P i).slope.1
    rw [he] at h
    exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr one_pos) hp').not_ge
      ((mul_nonneg hr.le (hC _ _ hf)).trans_eq h.symm)
  have h := late_along F A.regular hj ht w l hd hl (Eventually.of_forall hne) hlim N
  obtain ⟨i,⟨hpos,j,hj',hN⟩,hi⟩ := (h.and (hφ'.eventually (eventually_ge_atTop n))).exists
  exact ⟨i,w i,l i,j,hi,fun f => apply_mapWeight (Y := Y) (b := b) (D.orderAt i) f,hd i,hl i,hj',hpos,hN⟩

/-- Every tower sharing the finite list of weights, coordinates and
thresholds has the same cluster at the displayed prime. -/
lemma forced_cluster (hp : p.Prime) (D R : WideTower Z) {n : ℕ}
    (hY : D.Y 0 = R.Y 0)
    (hc : ∀ i ≤ n, D.c i = R.c i)
    (hf : ∀ i < n, D.f i = R.f i ∧ D.e i = R.e i)
    {b : Modification X (R.Y 0).Y} {Θ : Divisor X}
    (A : DisplayedScore (R.Y 0) b Θ) (J : Prime X)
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
      mapWeight (Y := R.Y 0) b u (b.pull ((R.Y 0).ι (R.f i))) = v (R.f i) := by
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
end BCHM.Graphs
end
