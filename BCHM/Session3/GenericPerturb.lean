module
public import BCHM.Session3.GenericSamples
public import BCHM.Session3.GMainPerturb
public import BCHM.Session3.ValDiagonal
public import BCHM.Session3.GenericMarking
import BCHM.Session3.GMainScore
import BCHM.Session3.ValPrime
import BCHM.Session3.GStepsCluster
public import BCHM.GraphsSteps
public import BCHM.Session3.CharacterCharts
import BCHM.Session3.ValValue
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite list in the positive-order ideal supplies one rational
mark. Its size is uniform in the list after normalizing by the common
order of the powers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs.Generic

variable {k : Type u} [Field k] {T X W : Variety k} {Y Z : Chart T}

variable [IsAlgClosed k] {p : ℕ} [CharP k p]
namespace WideTower
variable {R D : WideTower Z} {live : Chart T → Prop}

private lemma reinsert (hR : Marking.Restartable R live) {n : ℕ} {δ : ℝ}
    (hδ : ∀ (g : T.F) (t : ℚ), g ∈ (R.Y 0).C → g ≠ 0 → 0 < t →
      ∀ W, Descendant (R.P n) W → W.Failed → (∃ j, R.P j = W) → g ∈ W.A →
        (∀ v d, W.PrimeOrder v → W.Q v d → (t:ℝ)*v g ≤ δ*d) →
        ∃ D : WideTower Z, (∀ i, live (D.P i)) ∧ (∀ i ≤ n, D.Y i = R.Y i ∧ D.P i = R.P i ∧
          D.I i = R.I i ∧ D.c i = R.c i) ∧
          (∀ i < n, D.f i = R.f i ∧ D.e i = R.e i) ∧ D.f n = g ∧ D.e n = t)
    (hp : p.Prime) {g : T.F} (hg : g ∈ (R.Y 0).C) (hg' : g ≠ 0)
    {t : ℚ} (ht : 0 < t)
    (hb : ∀ v d, (R.Y 0).Q v d → 0 < d → (t:ℝ)*v g ≤ δ*d) :
    ∃ D : WideTower Z, (∀ i, live (D.P i)) ∧ (∀ i ≤ n, D.Y i = R.Y i ∧ D.P i = R.P i ∧
      D.I i = R.I i ∧ D.c i = R.c i) ∧
      (∀ i < n, D.f i = R.f i ∧ D.e i = R.e i) ∧ D.f n = g ∧ D.e n = t := by
  obtain ⟨i,hi⟩ := R.cofinal g hg
  let j := max (n+1) i
  have hnj : Descendant (R.P n) (R.Y j) :=
    (R.selected n).2.trans (R.later (le_max_left ..))
  have hj := hR.1 j
  have hj' : g ∈ (R.P j).A :=
    (R.selected j).1.1 ((R.later (le_max_right ..)).rings.1 hi)
  exact hδ g t hg hg' ht (R.P j) (hnj.tail ⟨(R.selected j).1,hj⟩)
    hj ⟨j,rfl⟩ hj' (fun v d hv hq => hb v d (R.from_start j _ _ hq) (chart_positive (Y := (R.P j).base) hp hq hv))

/-- Data carried by a finite prefix on a display of the cluster. -/
structure Prefix (R : WideTower Z) (b : Modification X (R.Y 0).Y)
    (J : Prime X) (Θ : Divisor X)
    (H : Profiles J Θ (Complement (Resolution.compose (R.Y 0).a b) (R.Y 0).D)) where
  model : DisplayedScore (R.Y 0).base b Θ
  smooth : SmoothPrime J
  n : ℕ
  v : T.F → ℝ
  score : (R.Y 0).Q v 1
  values : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0)
  prime : ∀ f, primeWeight J Θ (b.pull ((R.Y 0).ι f)) = v f
  generator : ∃ z ∈ R.I 0, H.b = b.pull ((R.Y 0).ι z)
  norm : H.c = R.c 0
  isolates : ∀ w l, Scores J Θ w 1 l →
      (∀ i < n, w (b.pull ((R.Y 0).ι (R.f i))) = v (R.f i)) → Proportional w (primeWeight J Θ)
  rows : ∀ i, ∃ j ≤ n, ∃ g ∈ spanOf T (R.I n), g ≠ 0 ∧
    H.P i = R.rowOn ((R.Y 0).ι.trans b.pull) j g

/-- Bare estimates applied uniformly to the original and restarted towers. -/
structure SampleFacts (T : Variety k) : Prop where
  fixed (W : Chart T) : W.Q W.v W.q
  restore (W : Chart T) : ∃ f ∈ W.C, W.v f = -1
  weight {W : Chart T} {u : T.F → ℝ} {d : ℝ} : W.Q u d → Weight T u
  nonnegative {W : Chart T} {u : T.F → ℝ} {d : ℝ} : W.Q u d → NonnegativeOn W.A u
  cluster {Z : Chart T} (D : WideTower Z) :
    ∃ u : T.F → ℝ, MapClusterPt u atTop D.orderAt ∧ (D.Y 0).Q u 1 ∧
      NonnegativeOn (D.Y 0).C u ∧
      (∀ i, u (D.f i) = ((D.c i:ℝ)-D.c (i+1)) / ((D.e i:ℝ)*D.c 0)) ∧
      ∀ i, (D.P i).AtPoint u

namespace Prefix
variable {b : Modification X (R.Y 0).Y} {J : Prime X} {Θ : Divisor X}
  {H : Profiles J Θ (Complement (Resolution.compose (R.Y 0).a b) (R.Y 0).D)}
  (A : Prefix R b J Θ H)

def lastRow (A : Prefix R b J Θ H) : Profile X :=
  R.rowOn ((R.Y 0).ι.trans b.pull) A.n (((R.Y 0).ι.trans b.pull).symm H.b)

lemma last_value (w : X.F → ℝ) :
    evaluate A.lastRow w =
      (∑ i ∈ Finset.range A.n, (R.e i:ℝ)*w (b.pull ((R.Y 0).ι (R.f i)))) +
      (R.c A.n:ℝ)*w H.b := by
  unfold lastRow
  rw [R.evaluate_row,RingEquiv.apply_symm_apply]
  rfl

lemma normalized_last : evaluate A.lastRow (primeWeight J Θ) = 1 := by
  rw [A.last_value]
  have hv : primeWeight J Θ H.b = 1/R.c 0 := by
    rw [← A.norm,eq_div_iff H.hc.ne',mul_comm,H.scale]
  simp only [hv,A.prime]
  exact R.saturated A.values _

open DisplayedScore in
include A in
lemma prime_weight (hp : p.Prime) : Weight X (primeWeight J Θ) := by
  have h := (A.model.pair hp A.score).2.1.1
  have he : mapWeight (Y := (R.Y 0).base) b A.v = primeWeight J Θ := by
    ext x
    obtain ⟨f,rfl⟩ := ((R.Y 0).ι.trans b.pull).surjective x
    exact (apply_mapWeight (Y := (R.Y 0).base) (b := b) A.v f).trans (A.prime f).symm
  rwa [he] at h

set_option maxHeartbeats 600000 in
lemma after_restart (hp : p.Prime) (F : SampleFacts T) (D : WideTower Z)
    (P : (X.F → ℝ) → Prop)
    (htest : ∀ (D : WideTower Z) (i : ℕ), live (D.P i) → ∀ w : X.F → ℝ,
      (∀ f, w (b.pull ((R.Y 0).ι f)) = D.orderAt i f) → P w)
    (hD : ∀ i, live (D.P i))
    (h0 : ∀ i ≤ A.n, D.Y i = R.Y i ∧ D.P i = R.P i ∧ D.I i = R.I i ∧ D.c i = R.c i)
    (hf : ∀ i < A.n, D.f i = R.f i ∧ D.e i = R.e i)
    {η : ℝ} (he : (D.e A.n:ℝ)*A.v (D.f A.n) = η / H.c) (N : ℕ) :
    ∃ (w : X.F → ℝ) (l j : ℝ), P w ∧ Divisorial X w ∧ Scores J Θ w 1 l ∧
      Value w J.divisor j ∧ 0 < l ∧ (N:ℝ)*l < j ∧
      (∀ i, 1 ≤ evaluate (H.P i) w) ∧
      1 ≤ evaluate A.lastRow w + (D.e A.n:ℝ)*w (b.pull ((R.Y 0).ι (D.f A.n))) - η*w H.b := by
  have hY := (h0 0 (Nat.zero_le _)).1
  have hc (j) (hj : j ≤ A.n) := (h0 j hj).2.2.2
  obtain ⟨u,hu,hq,hC,huf,hAt⟩ := F.cluster D
  have hev := D.forced_cluster hp R hY hc hf A.model J A.score A.prime A.values A.isolates hq huf
  subst u
  rw [A.norm] at he
  have hdrop := D.forced_drop R hc huf he
  have hC' (i) : NonnegativeOn (D.P i).C A.v :=
    (D.centres (F.weight hq) (F.weight hq) hAt ⟨hC,fun _ _ => Iff.rfl⟩ i).2
  obtain ⟨i,w,l,j,hi,hw,hd,hs,hj,hl,hN⟩ :=
    D.late_sample hp F.fixed F.restore hY A.model J A.smooth (sub_pos.mp H.pos)
      A.prime hu hC' (A.n+1) N
  have hp' := F.fixed (D.P i)
  obtain ⟨hold,hnew⟩ := D.row_prefix R hi (F.weight hp') (F.nonnegative hp')
    (fun j hj => (h0 j hj).2.2.1) hc hf ((R.Y 0).ι.trans b.pull) hw
  refine ⟨w,l,j,htest D i (hD i) w hw,hd,hs,hj,hl,hN,fun r => ?_,?_⟩
  · obtain ⟨s,hns,g,hg,hg',hh⟩ := A.rows r
    rw [hh];exact hold s hns g hg hg'
  obtain ⟨z,hz,hz'⟩ := A.generator
  have h := hnew z hz
  have hrow : A.lastRow = R.rowOn ((R.Y 0).ι.trans b.pull) A.n z := by
    unfold lastRow
    rw [hz',show b.pull ((R.Y 0).ι z) = ((R.Y 0).ι.trans b.pull) z from rfl,
      RingEquiv.symm_apply_apply]
  rw [hrow,hz']
  rw [hdrop,sub_right_comm,sub_self,zero_sub,neg_mul,← sub_eq_add_neg] at h
  exact h

set_option maxHeartbeats 900000 in
/-- The constants controlling perturbations are fixed before the finite
list and precision. The last inequality tests every function in the
list at the same late prime. -/
lemma samples (hp : p.Prime) (F : SampleFacts T) (hr : Marking.Restartable R live)
    (P : (X.F → ℝ) → Prop)
    (htest : ∀ (D : WideTower Z) (i : ℕ), live (D.P i) → ∀ w : X.F → ℝ,
      (∀ f, w (b.pull ((R.Y 0).ι f)) = D.orderAt i f) → P w)
    (hLC : SubLC A.model.K J.divisor) (hd : DilutesAt J)
    (perturb : ∀ c η C L b g u m n d : ℝ, 0 < c → 0 < η →
      0 < u → 0 < m → 0 < n → n*u = m/c → d ≤ n*g →
      η*b ≤ (C+η)*L + (η/m)*d → -c*(1+C/η)*u*L ≤ g-c*u*b) :
    ∃ B : ℝ, 0 ≤ B ∧ SamplesWith P H B := by
  obtain ⟨C,hC,hbound⟩ := transverse_profile_bound hp A.model.regular A.smooth
    hLC (sub_pos.mp H.pos) A.lastRow A.normalized_last
  obtain ⟨δ,hδ,hstart⟩ := hr.2 A.n
  obtain ⟨B,hB,hB'⟩ := A.model.compact_bound hp J H.b
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (div_pos hδ hB)
  have hpη : 0 < η := by exact_mod_cast hη
  have hδ' := ((lt_div_iff₀ hB).mp hη').le
  refine ⟨H.c*(1+C/η),mul_nonneg H.hc.le (add_nonneg zero_le_one
    (div_nonneg hC hη.le)),fun U hU N => ?_⟩
  obtain ⟨x,t,m,n,hx,hx',ht,hm,hscale,hxB,hu⟩ := H.kernel_mark (A.prime_weight hp)
    (R.Y 0).data.2.2.2.2.2.2.1.2.1 (R.Y 0).affine hd η hpη U hU
  let e := (R.Y 0).ι.trans b.pull
  obtain ⟨g,rfl⟩ := e.surjective x
  have hg : g ∈ (R.Y 0).C := by
    change ((R.Y 0).ι g = 0 ∨ ∀ P : Prime (R.Y 0).W, P ≠ (R.Y 0).D →
      0 ≤ ord P ((R.Y 0).a.pull.symm ((R.Y 0).ι g)))
    change b.pull ((R.Y 0).ι g) = 0 ∨ ∀ P : Prime (R.Y 0).W, P ≠ (R.Y 0).D →
      0 ≤ ord P ((R.Y 0).a.pull.symm (b.pull.symm (b.pull ((R.Y 0).ι g)))) at hx
    simpa using hx
  have hb : ∀ v d, (R.Y 0).Q v d → 0 < d → (t:ℝ)*v g ≤ δ*d :=
    fun _ _ hq hd => A.model.mark_budget hp hB' hpη hδ' (g := g) hxB hq hd
  obtain ⟨D,hD,h0,hf,hg',he'⟩ := reinsert hr hstart hp hg ((map_ne_zero e).mp hx') ht hb
  have he : (D.e A.n:ℝ)*A.v (D.f A.n) = (η:ℝ)/H.c := by
    rw [hg',he',← A.prime]
    exact hscale
  obtain ⟨w,l,j,hP,hdiv,hs,hj,hl,hN,hrows,hlast⟩ := A.after_restart hp F D P htest hD h0 hf he N
  rw [he',hg'] at hlast
  have hh := hbound w 1 l hs hl.le
  refine ⟨w,1,l,j,hP,hdiv,hs,hj,hl,hN,hrows,fun f hf => ?_⟩
  obtain ⟨hn,hn',hle⟩ := hu f hf
  rw [← neg_mul]
  refine perturb H.c η C l (w H.b) (w f) (primeWeight J Θ f) m (n f)
    ((n f:ℝ)*w f) H.hc hη (hU _ hf).2 (Nat.cast_pos.mpr hm)
    (Nat.cast_pos.mpr hn) hn' le_rfl ?_
  have ht' : (t:ℝ)*w (b.pull ((R.Y 0).ι g)) ≤
      (η:ℝ)*l + ((η:ℝ)/m)*((n f:ℝ)*w f) := hle w 1 l hs hl.le
  linarith only [ht',hh,hlast]

end Prefix
end WideTower
end BCHM.Graphs.Generic
end
