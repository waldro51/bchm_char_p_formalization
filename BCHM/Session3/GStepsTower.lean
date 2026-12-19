module

public import BCHM.GraphsSteps
public import BCHM.Session3.GStepsCluster
import BCHM.Session3.GStepsCenter
import BCHM.Resolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compactness for a fixed system of marks and the cofinal tower limit. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {T X : Variety k} {Z Y : Chart T}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

section
variable (hp : p.Prime)
  (hord : ∀ {V : Variety k}, IsNormal V.S → ∀ (P : Prime V) (L : Divisor V),
    IsCanonical L → RCartier (L+0) → Discrepancy V (fun f => (ord P f:ℝ)) 1)

include alg ch hp hord

lemma pair_at_prime {K B : Divisor X} (hs : SubPair K B) (P : Prime X) :
    PairDiscrepancy K B (fun f => (ord P f:ℝ)) (1-B P) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨V,a,_,hv,-⟩ := initialResolution hfrob hs.1
  have hr : Regular V := hv
  have hn := hr.normal
  obtain ⟨L,⟨hL,hK⟩,-⟩ := canonicalLift a hs.1 hn K hs.2.1
  obtain ⟨G,hG,_,hg⟩ := pullbackExists hs.1 hn a _ hs.2.2
  have hs' : SubPair L (G-L) := ⟨hn,hL,hr.realCartier _⟩
  have hG' : PullsTo a (K+B) (L+(G-L)) := by simpa using hG
  obtain ⟨E,he,-⟩ := a.primeOver hs.1 P
  have hw : ((fun f => (ord P f : ℝ)) ∘ a.pull.symm) = (fun f => (ord E f:ℝ)) := by
    funext f
    simp only [Function.comp_apply,← a.ord_pull hs.1 hn E P he,RingEquiv.apply_symm_apply]
  have hB : (G-L) E = B P := by
    rw [Finsupp.sub_apply,hg P E he,hK P E he,Finsupp.add_apply,add_sub_cancel_left]
  apply (crepantChange hp hn a K B L (G-L) hs hs' hK hG' _ _).mpr
  rw [hw]
  have h0 : SubPair L 0 := ⟨hn,hL,hr.realCartier _⟩
  have h := (hord hn E L hL h0.2.2).pair_zero h0
  obtain ⟨d,hd⟩ := RCartier.value_exists (G-L) (hr.realCartier _) h.2.1
  have eq := value_of_prime_order hn E one_pos (fun f => (one_mul _).symm) hd
  rw [one_mul,hB] at eq
  rw [eq] at hd
  exact h.subtract hr (by simpa using hd)

lemma klt_of_positive_primes {K B : Divisor X} (hs : SubPair K B)
    (h : ∀ v d, Divisorial X v → PairDiscrepancy K B v d → 0 < d) :
    Klt K B := by
  intro V hv a
  obtain ⟨L,⟨hL,hK⟩,-⟩ := canonicalLift a hs.1 hv K hs.2.1
  obtain ⟨G,hG,hc,_⟩ := pullbackExists hs.1 hv a _ hs.2.2
  have hs' : SubPair L (G-L) := ⟨hv,hL,by simpa using hc⟩
  have hG' : PullsTo a (K+B) (L+(G-L)) := by simpa using hG
  refine ⟨L,hL,hK,fun E => ⟨G E,hG E,?_⟩⟩
  let v : X.F → ℝ := fun f => ord E (a.pull f)
  have he : (v ∘ a.pull.symm) = fun f => (ord E f:ℝ) := by ext; simp [v]
  have hd : PairDiscrepancy K B v (1-(G-L) E) := by
    apply (crepantChange hp hv a K B L (G-L) hs hs' hK hG' _ _).mpr
    rw [he]
    exact pair_at_prime hp hord hs' E
  have hpos := h v _ ⟨V,hv,a,E,1,one_pos,fun f => (one_mul _).symm⟩ hd
  rw [Finsupp.sub_apply] at hpos
  linarith

/-- The marks are principal on the common function field. Thus the fixed
subboundary with the marks added has precisely the shifted discrepancy. -/
theorem Chart.marked_subpair (Y : Chart T) (B : Marks Z)
    (hpos : ∀ v d, Y.PrimeOrder v → Y.Q v d → B.val v < d) :
    ∃ H : Divisor Y.Y, SubPair Y.K H ∧ Klt Y.K H ∧ RationalDiv H ∧
      (∀ u d, Y.Q u d → PairDiscrepancy Y.K H (u ∘ Y.ι.symm) (d-B.val u)) ∧
      ∀ w d, PairDiscrepancy Y.K H w d → Y.Q (w ∘ Y.ι) (d+B.val (w ∘ Y.ι)) := by
  have hne (i) : Y.ι (B.f i) ≠ 0 := (map_ne_zero Y.ι).mpr (B.regular i).2
  choose D hD using fun i => (principalExists _ (hne i)).exists
  let M := ∑ i, (B.e i:ℝ) • D i
  let H := Y.bareBoundary + M
  have hc := realCartierOfFactorial Y.data.1
  have hs : SubPair Y.K H := ⟨Y.barePair.1,Y.barePair.2.1,hc _⟩
  have he (u : T.F → ℝ) (hu : Centered Y.Y (u ∘ Y.ι.symm)) :
      Value (u ∘ Y.ι.symm) M (B.val u) := by
    obtain ⟨x,hx⟩ := hu.2
    refine ⟨x,⊤,B.count,fun i => B.e i,fun i => Y.ι (B.f i),hx,trivial,hne,?_,?_⟩
    · intro P _
      simp only [M,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,(hD _).2]
    · simp [Marks.val]
  have forward (u : T.F → ℝ) (d : ℝ) (hq : Y.Q u d) :
      PairDiscrepancy Y.K H (u ∘ Y.ι.symm) (d-B.val u) := by
    have h := (Y.q_iff u d).mp hq
    exact h.shift_factorial Y.data.1 (by simpa [H] using he u h.2.1)
  have backward (w : Y.Y.F → ℝ) (d : ℝ) (hw : PairDiscrepancy Y.K H w d) :
      Y.Q (w ∘ Y.ι) (d+B.val (w ∘ Y.ι)) := by
    let u := w ∘ Y.ι
    have hh : u ∘ Y.ι.symm = w := by ext; simp [u]
    apply (Y.q_iff u _).mpr
    rw [hh]
    have hV : Value w M (B.val u) := by
      have h' := he u (by rw [hh]; exact hw.2.1)
      rwa [hh] at h'
    have hV' : Value w (Y.bareBoundary - H) (-B.val u) := by
      simpa [H] using hV.boundary_smul (-1)
    simpa [u] using hw.shift_factorial Y.data.1 hV'
  have hk : Klt Y.K H := by
    apply klt_of_positive_primes hp hord hs
    intro w d hw hd
    have hprime : Y.PrimeOrder (w ∘ Y.ι) := by
      rw [PrimeOrder,show (w ∘ Y.ι) ∘ Y.ι.symm = w by ext; simp]
      exact hw
    have h := hpos _ _ hprime (backward w d hd)
    linarith
  refine ⟨H,hs,hk,?_,forward,backward⟩
  intro P
  refine ⟨(1-Y.q) * (if Y.S = P then 1 else 0) +
    ∑ i, B.e i * (ord P (Y.ι (B.f i)) : ℚ),?_⟩
  by_cases e : Y.S = P <;> simp [H,M,Chart.bareBoundary,Prime.divisor,Finsupp.single_apply,e,(hD _).2]

theorem Chart.compact_marked (Y : Chart T) (B : Marks Z)
    (hpos : ∀ v d, Y.PrimeOrder v → Y.Q v d → B.val v < d) :
    IsCompact {u : T.F → ℝ | ∃ d, Y.Q u d ∧ d - B.val u ≤ 1} := by
  obtain ⟨H,hs,hk,-,forward,backward⟩ := Chart.marked_subpair hp hord Y B hpos
  let e : (Y.Y.F → ℝ) → T.F → ℝ := fun w => w ∘ Y.ι
  have he' : Continuous e := continuous_pi fun f => continuous_apply (Y.ι f)
  have h := compactPairSublevel hp Y.a Y.affine Y.K H hs hk 1
  have heq : {u : T.F → ℝ | ∃ d, Y.Q u d ∧ d-B.val u ≤ 1} =
      e '' {w | ∃ d ≤ 1, PairDiscrepancy Y.K H w d} := by
    ext u
    constructor
    · rintro ⟨d,hq,hd⟩
      exact ⟨u ∘ Y.ι.symm,⟨_,hd,forward u d hq⟩,by ext f; simp [e]⟩
    · rintro ⟨w,⟨d,hd,hw⟩,rfl⟩
      exact ⟨_,backward w d hw,by simpa [e] using hd⟩
  rw [heq]
  exact h.image he'

end

omit alg in
private lemma Descendant.transport (ha : Descendant Z Y) :
    Z.A ⊆ Y.A ∧ Z.m ⊆ Y.m ∧ (∀ v, Y.PrimeOrder v → Z.PrimeOrder v) ∧
      ∀ v d, Y.Q v d → Z.Q v d := by
  induction ha with
  | refl => exact ⟨Set.Subset.rfl,Set.Subset.rfl,fun _ h => h,fun _ _ h => h⟩
  | tail _ ht ih =>
    obtain ⟨hA,hm,_,_,hprime,hQ⟩ := ht.1
    exact ⟨ih.1.trans hA,ih.2.1.trans (hm ▸ Set.inter_subset_right),
      fun v h => ih.2.2.1 v (hprime v h),fun v d h => ih.2.2.2 v d (hQ v d h)⟩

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
    (hpoint : ∀ {X : Chart T} {u d}, X.Q u d → 0 < idealOrder X.m u → X.AtPoint u) :
    ∃ (u : T.F → ℝ) (d : ℝ), Y.Q u d ∧ d - B.val u ≤ 1 ∧
      NonnegativeOn Y.C u ∧ Y.AtPoint u ∧
      ∀ f ∈ Y.m, f ≠ 0 → 1/a ≤ u f := by
  have hpos (v d) (hv : Y.PrimeOrder v) (hd : Y.Q v d) : B.val v < d := by
    simpa only [zero_mul,add_zero] using hb v (ha.transport.2.2.1 v hv) d
      (ha.transport.2.2.2 v d hd)
  have hq (i) : Y.Q (R.Y i).v (R.Y i).q :=
    (R.from_start i).transport.2.2.2 _ _ (hfixed _).2.1
  have hgap (i) : B.val (R.Y (i+1)).v < ((R.Y (i+1)).q:ℝ) :=
    hpos _ _ ((R.from_start _).transport.2.2.1 _ (hfixed _).1) (hq _)
  let r := fun i => (((R.Y (i+1)).q:ℝ) - B.val (R.Y (i+1)).v)⁻¹
  have hr (i) : 0 < r i := inv_pos.mpr (sub_pos.mpr (hgap i))
  let w : ℕ → T.F → ℝ := fun i f => r i * (R.Y (i+1)).v f
  have hw (i) : ∃ d, Y.Q (w i) d ∧ d - B.val (w i) ≤ 1 := by
    refine ⟨_,Chart.rescale_q (hq (i+1)) (hr i),?_⟩
    have hsm : B.val (w i) = r i * B.val (R.Y (i+1)).v := by
      unfold Marks.val
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [hsm,← mul_sub]
    exact (inv_mul_cancel₀ (sub_pos.mpr (hgap i)).ne').le
  obtain ⟨u,⟨d,hd,hd'⟩,hu⟩ := (Chart.compact_marked hp hord Y B hpos).exists_mapClusterPt
    (u := w) (f := atTop) (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hw)))
  have hbound := R.bound_at_ideal hp' hreg hgap
  have hlow (f) (hf : f ∈ Y.m) (hn : f ≠ 0) : 1/a ≤ u f := by
    apply (isClosed_le continuous_const (continuous_apply f)).mem_of_mapClusterPt hu
    exact Eventually.of_forall fun i => (hbound i).2 f ((R.from_start i).transport.2.1 hf) hn
  have hC : NonnegativeOn Y.C u := by
    intro f hf
    obtain ⟨i,hi⟩ := exists_nat_gt (-Y.v f)
    have hA := R.pole i f hf (by linarith)
    apply (isClosed_le continuous_const (continuous_apply f)).mem_of_mapClusterPt hu
    filter_upwards [eventually_ge_atTop i] with j hj
    exact mul_nonneg (hr j).le (hreg _ _ ((R.later (Nat.succ_le_succ hj)).transport.1 hA))
  have hpt : 0 < idealOrder Y.m u := by
    have hne := (hbound 0).1
    rw [R.start] at hne
    obtain ⟨g,hg,hn⟩ := hne
    refine (div_pos one_pos hp').trans_le (le_csInf ⟨u g,g,hg,hn,rfl⟩ ?_)
    rintro t ⟨f,hf,hn',rfl⟩
    exact hlow f hf hn'
  exact ⟨u,d,hd,hd',hC,hpoint hd hpt,hlow⟩

end Tower
end BCHM.Graphs
end
end
