module
public import BCHM.Session3.GMainSamples
public import BCHM.Session3.GStepsMarking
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
namespace BCHM.Graphs

variable {k : Type u} [Field k] {T X W : Variety k} {Y Z : Chart T}

/-- The simultaneous product estimate for the finite common-order
system. -/
def DilutesAt (J : Prime X) : Prop :=
  ∀ I : Finset X.F, I.Nonempty → 0 ∉ I → ∀ d : ℤ, (∀ f ∈ I, ord J f = d) →
    ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (g : Fin m → X.F), 0 < m ∧
      (∀ i, g i ∈ spanOf X I ∧ g i ≠ 0 ∧ ord J (g i) = d) ∧
      ∀ v a j, Discrepancy X v a → Value v J.divisor j →
        v (∏ i, g i) / (m:ℝ) ≤ idealOrder I v + ε*(a-j)

open Session3.Descent in
private lemma complement_subring (a : Modification X W) (hw : IsNormal W.S)
    (ha : IsAffine W.S) (D : Prime W) :
    ∃ R : Subring X.F, (R : Set X.F) = Complement a D ∧ ∀ t, scalar X t ∈ R := by
  let j := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫ X.S.germToFunctionField ⊤
  have hj (t : k) : a.pull (scalar W t) = j.hom t := a.pull_constants t
  obtain ⟨R,hR,h,-⟩ := complement_charts hw a.pull j.hom hj D
  exact ⟨R,hR,fun t => h.contains ⟨baseMap W t,hj t⟩⟩

private lemma finite_minimum {I : Finset X.F} (hi : I.Nonempty) (hz : 0 ∉ I)
    (w : X.F → ℝ) {f : X.F} (hf : f ∈ I) : idealOrder I w ≤ w f := by
  obtain ⟨g,hg,hmin⟩ := I.exists_min_image w hi
  have he : IsLeast {t | ∃ x ∈ (I : Set X.F), x ≠ 0 ∧ t = w x} (w g) := by
    refine ⟨⟨g,hg,fun h => hz (h ▸ hg),rfl⟩,?_⟩
    rintro _ ⟨x,hx,-,rfl⟩
    exact hmin x hx
  exact he.csInf_eq.trans_le (hmin _ hf)

namespace Profiles
variable {J : Prime X} {Θ : Divisor X} {a : Modification X W} {D : Prime W}

private lemma complement_pow {f : X.F} (hf : f ∈ Complement a D) (m : ℕ) :
    f^m ∈ Complement a D := by
  refine Or.inr fun P hp => ?_
  rw [map_pow,ord,Scheme.ord_pow]
  rcases hf with e|h
  · simp [e]
  exact mul_nonneg (Int.natCast_nonneg _) (h P hp)

private lemma common_order [IsAlgClosed k] (H : Profiles J Θ (Complement a D))
    (hu : Weight X (primeWeight J Θ)) {F : Finset X.F}
    (hf : ∀ f ∈ F, f ∈ Complement a D ∧ 0 < primeWeight J Θ f) :
    ∃ (m : ℕ) (n : X.F → ℕ) (I : Finset X.F), 0 < m ∧ H.b^m ∈ I ∧
      0 ∉ I ∧ (I : Set X.F) ⊆ Complement a D ∧
      (∀ g ∈ I, primeWeight J Θ g = m/H.c) ∧
      ∀ f ∈ F, f^(n f) ∈ I ∧ 0 < n f ∧ (n f:ℝ)*primeWeight J Θ f = m/H.c := by
  obtain ⟨m,n,hm,hn⟩ := equalPowers H F (fun f h => (hf f h).2)
  let I := insert (H.b^m) (F.image (fun f => f^(n f)))
  have hb : 0 < primeWeight J Θ H.b :=
    pos_of_mul_pos_right (by rw [H.scale];exact zero_lt_one) H.hc.le
  have hne (g) (h : 0 < primeWeight J Θ g) : g ≠ 0 :=
    fun e => by rw [e,hu.1] at h; exact lt_irrefl _ h
  have hh (g) (hg : g ∈ I) : primeWeight J Θ g = m/H.c := by
    rcases Finset.mem_insert.mp hg with rfl | hg
    · rw [hu.pow _ (hne _ hb),eq_div_iff H.hc.ne',mul_assoc,mul_comm _ H.c,H.scale,mul_one]
    obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hg
    rw [hu.pow _ (hne _ (hf f hf').2)]
    exact (hn _ hf').2
  refine ⟨m,n,I,hm,Finset.mem_insert_self _ _,?_,?_,hh,
    fun f h => ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h),hn _ h⟩⟩
  · intro h
    exact hne 0 ((hh 0 h).symm ▸ div_pos (Nat.cast_pos.mpr hm) H.hc) rfl
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact complement_pow H.mem _
  obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hg
  exact complement_pow (hf _ hf').1 _

/-- The additional weight has prescribed value at the prime and is
bounded simultaneously by the value of every powered generator.
The factor dividing the transverse discrepancy may be discarded. -/
lemma kernel_mark [IsAlgClosed k] (H : Profiles J Θ (Complement a D))
    (hu : Weight X (primeWeight J Θ)) (hw : IsNormal W.S) (ha : IsAffine W.S)
    (hd : DilutesAt J) (η : ℚ) (hη : 0 < η)
    (F : Finset X.F) (hf : ∀ f ∈ F, f ∈ Complement a D ∧ 0 < primeWeight J Θ f) :
    ∃ (x : X.F) (t : ℚ) (m : ℕ) (n : X.F → ℕ),
      x ∈ Complement a D ∧ x ≠ 0 ∧ 0 < t ∧ 0 < m ∧
      (t:ℝ)*primeWeight J Θ x = η/H.c ∧
      (∀ v q l, Scores J Θ v q l → (t:ℝ)*v x ≤ (η:ℝ)*(v H.b + |l|)) ∧
      ∀ f ∈ F, 0 < n f ∧ (n f:ℝ)*primeWeight J Θ f = m/H.c ∧
        ∀ v q l, Scores J Θ v q l → 0 ≤ l →
          (t:ℝ)*v x ≤ (η:ℝ)*l + ((η:ℝ)/m)*((n f:ℝ)*v f) := by
  obtain ⟨m,n,I,hm,hb,hz,hC,hI,hpow⟩ := H.common_order hu hf
  let d := ord J (H.b ^ m)
  have ho (g) (hg : g ∈ I) : ord J g = d := by
    have he := (hI _ hg).trans (hI _ hb).symm
    unfold primeWeight at he
    exact Int.cast_injective (α := ℝ) ((div_left_inj₀ H.pos.ne').mp he)
  obtain ⟨r,g,hr,hg,hupp⟩ := hd I ⟨_,hb⟩ hz d ho 1 one_pos
  let x := ∏ i, g i
  let t : ℚ := η/(r*m)
  have hx : x ∈ Complement a D := by
    obtain ⟨R,hR,hs⟩ := complement_subring a hw ha D
    rw [← hR]
    refine R.prod_mem fun i _ => ?_
    obtain ⟨c,he⟩ := (hg i).1
    rw [he]
    exact R.sum_mem fun y hy => R.mul_mem (hs _) (by change y ∈ (R : Set X.F);rw [hR];exact hC hy)
  have hn : x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (hg i).2.1)
  have ht : 0 < t := div_pos hη (mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hm))
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hη' : 0 < (η:ℝ) := Rat.cast_pos.mpr hη
  have hnorm (a : ℝ) : (t:ℝ)*a*m = (η:ℝ)*(a/r) := by
    unfold t
    push_cast
    field_simp
  have hval : (t:ℝ)*primeWeight J Θ x = η/H.c := by
    have hv (i) : primeWeight J Θ (g i) = m/H.c := by
      rw [← hI _ hb,primeWeight,primeWeight,(hg i).2.2]
    have he : primeWeight J Θ x = (r:ℝ)*((m:ℝ)/H.c) := by
      simp only [x,hu.prod _ _ (fun i _ => (hg i).2.1),hv,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [he]
    unfold t
    push_cast
    have hc := H.hc
    field_simp
  have htest {v : X.F → ℝ} {q l : ℝ} (h : Scores J Θ v q l) (f : X.F) (hfi : f ∈ I) :
      (t:ℝ)*v x*m ≤ (η:ℝ)*(v f + l) := by
    obtain ⟨a,b,j,ha,-,hj,-,rfl⟩ := h
    have h := hupp v a j ha hj
    rw [one_mul] at h
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left
      (h.trans (add_le_add (finite_minimum ⟨_,hb⟩ hz _ hfi) le_rfl)) hη'.le
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  refine ⟨x,t,m,n,hx,hn,ht,hm,hval,?_,fun f h => ⟨(hpow _ h).2.1,(hpow _ h).2.2,?_⟩⟩
  · intro v q l h
    have hw := h.choose_spec.choose_spec.choose_spec.1.choose_spec.2.1.1
    have hn' : H.b ≠ 0 := fun he => hz ((show H.b^m = 0 by rw [he,zero_pow hm.ne']) ▸ hb)
    have hh := htest h _ hb
    rw [hw.pow _ hn'] at hh
    have hle : l ≤ |l| * m :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    apply le_of_mul_le_mul_right _ hm'
    linarith only [hh,mul_le_mul_of_nonneg_left hle hη'.le]
  · intro v q l hs hl
    have hwt := hs.choose_spec.choose_spec.choose_spec.1.choose_spec.2.1.1
    have hne : f ≠ 0 := fun he => (hf f h).2.ne (by rw [he,hu.1])
    have h' := htest hs _ (hpow _ h).1
    rw [hwt.pow _ hne] at h'
    apply le_of_mul_le_mul_right _ hm'
    rw [add_mul,mul_right_comm ((η:ℝ)/m),div_mul_cancel₀ _ hm'.ne']
    linarith only [h',le_mul_of_one_le_right (mul_nonneg hη'.le hl) h1]

end Profiles

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

lemma chart_positive (hp : p.Prime) {v : T.F → ℝ} {d : ℝ}
    (h : Y.Q v d) (hv : Y.PrimeOrder v) : 0 < d := by
  obtain ⟨U,hu,c,P,r,hr,he⟩ := hv
  obtain ⟨L,hL,hl,hpos⟩ := Y.bareKlt U hu c
  obtain ⟨s,hs,hs'⟩ := hpos P
  have hh := (pair_discrepancy_prime hp c hu Y.K Y.bareBoundary Y.barePair
    L hL hl P s hs).rescale hr
  rw [← funext he] at hh
  exact (mul_pos hr (sub_pos.mpr hs')).trans_eq (hh.2.2.unique ((Y.q_iff v d).mp h).2.2)

namespace DisplayedScore
variable {b : Modification X Y.Y} {Θ : Divisor X} (A : DisplayedScore Y b Θ)

include A in
lemma mark_budget (hp : p.Prime) {J : Prime X} {C : ℝ} {B : X.F}
    (hC : ∀ v l, Y.Q v 1 → Scores J Θ (mapWeight (Y := Y) b v) 1 l →
      mapWeight (Y := Y) b v B + |l| ≤ C)
    {η t : ℚ} {δ : ℝ} (hη : 0 < η) (hδ : (η:ℝ)*C ≤ δ)
    {g : T.F} (hg : ∀ v q l, Scores J Θ v q l →
      (t:ℝ)*v (b.pull (Y.ι g)) ≤ (η:ℝ)*(v B + |l|))
    {v : T.F → ℝ} {d : ℝ} (hq : Y.Q v d) (hd : 0 < d) :
    (t:ℝ)*v g ≤ δ*d := by
  let u := fun f => d⁻¹*v f
  have hqu : Y.Q u 1 := by
    apply (Y.q_iff _ _).mpr
    have h := ((Y.q_iff _ _).mp hq).rescale (inv_pos.mpr hd)
    rwa [inv_mul_cancel₀ hd.ne'] at h
  obtain ⟨l,hl⟩ := A.scores hp J hqu
  have h := (hg _ _ _ hl).trans
    ((mul_le_mul_of_nonneg_left (hC u l hqu hl) (Rat.cast_nonneg.mpr hη.le)).trans hδ)
  rw [apply_mapWeight] at h
  change (t:ℝ)*(d⁻¹*v g) ≤ δ at h
  rw [inv_mul_eq_div,← mul_div_assoc] at h
  exact (div_le_iff₀ hd).mp h

end DisplayedScore

namespace WideTower
variable {R D : WideTower Z}

private lemma reinsert (hR : Marking.Restartable R) {n : ℕ} {δ : ℝ}
    (hδ : ∀ (g : T.F) (t : ℚ), g ∈ (R.Y 0).C → g ≠ 0 → 0 < t →
      ∀ W, Descendant (R.P n) W → W.Failed → (∃ j, R.P j = W) → g ∈ W.A →
        (∀ v d, W.PrimeOrder v → W.Q v d → (t:ℝ)*v g ≤ δ*d) →
        ∃ D : WideTower Z, (∀ i ≤ n, D.Y i = R.Y i ∧ D.P i = R.P i ∧
          D.I i = R.I i ∧ D.c i = R.c i) ∧
          (∀ i < n, D.f i = R.f i ∧ D.e i = R.e i) ∧ D.f n = g ∧ D.e n = t)
    (hp : p.Prime) {g : T.F} (hg : g ∈ (R.Y 0).C) (hg' : g ≠ 0)
    {t : ℚ} (ht : 0 < t)
    (hb : ∀ v d, (R.Y 0).Q v d → 0 < d → (t:ℝ)*v g ≤ δ*d) :
    ∃ D : WideTower Z, (∀ i ≤ n, D.Y i = R.Y i ∧ D.P i = R.P i ∧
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
    hj ⟨j,rfl⟩ hj' (fun v d hv hq => hb v d (R.from_start j _ _ hq) (chart_positive hp hq hv))

/-- Data carried by a finite prefix on a display of the cluster. -/
structure Prefix (R : WideTower Z) (b : Modification X (R.Y 0).Y)
    (J : Prime X) (Θ : Divisor X)
    (H : Profiles J Θ (Complement (Resolution.compose (R.Y 0).a b) (R.Y 0).D)) where
  model : DisplayedScore (R.Y 0) b Θ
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
  have he : mapWeight (Y := R.Y 0) b A.v = primeWeight J Θ := by
    ext x
    obtain ⟨f,rfl⟩ := ((R.Y 0).ι.trans b.pull).surjective x
    exact (apply_mapWeight (Y := R.Y 0) (b := b) A.v f).trans (A.prime f).symm
  rwa [he] at h

set_option maxHeartbeats 600000 in
lemma after_restart (hp : p.Prime) (F : SampleFacts T) (D : WideTower Z)
    (h0 : ∀ i ≤ A.n, D.Y i = R.Y i ∧ D.P i = R.P i ∧ D.I i = R.I i ∧ D.c i = R.c i)
    (hf : ∀ i < A.n, D.f i = R.f i ∧ D.e i = R.e i)
    {η : ℝ} (he : (D.e A.n:ℝ)*A.v (D.f A.n) = η / H.c) (N : ℕ) :
    ∃ (w : X.F → ℝ) (l j : ℝ), Divisorial X w ∧ Scores J Θ w 1 l ∧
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
  refine ⟨w,l,j,hd,hs,hj,hl,hN,fun r => ?_,?_⟩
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
lemma samples (hp : p.Prime) (F : SampleFacts T) (hr : Marking.Restartable R)
    (hLC : SubLC A.model.K J.divisor) (hd : DilutesAt J)
    (perturb : ∀ c η C L b g u m n d : ℝ, 0 < c → 0 < η →
      0 < u → 0 < m → 0 < n → n*u = m/c → d ≤ n*g →
      η*b ≤ (C+η)*L + (η/m)*d → -c*(1+C/η)*u*L ≤ g-c*u*b) :
    ∃ B : ℝ, 0 ≤ B ∧ Samples H B := by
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
  obtain ⟨D,h0,hf,hg',he'⟩ := reinsert hr hstart hp hg ((map_ne_zero e).mp hx') ht hb
  have he : (D.e A.n:ℝ)*A.v (D.f A.n) = (η:ℝ)/H.c := by
    rw [hg',he',← A.prime]
    exact hscale
  obtain ⟨w,l,j,hdiv,hs,hj,hl,hN,hrows,hlast⟩ := A.after_restart hp F D h0 hf he N
  rw [he',hg'] at hlast
  have hh := hbound w 1 l hs hl.le
  refine ⟨w,1,l,j,hdiv,hs,hj,hl,hN,hrows,fun f hf => ?_⟩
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
end BCHM.Graphs
end
