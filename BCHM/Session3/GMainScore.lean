module

public import BCHM.Valuations
public import BCHM.Types.Graphs
import BCHM.Session1.SystemsOrders
import BCHM.Session3.GStepsLate
import BCHM.Session3.ValOrder
import BCHM.Session3.ValPrime
import BCHM.Session3.ValCanonical
import BCHM.Session3.ValShift
import BCHM.Session3.GStepsCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A transverse discrepancy bound for a fixed row.
A simultaneous pencil resolution suffices, so the display of the prime
can be chosen before the row. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X Y : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

omit alg in
private lemma positive_step {G H : Divisor X} (h₀ : ∀ E, G E ≤ 1)
    (h : ∀ E, H E ≠ 0 → G E < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ E, (G + t • H) E ≤ 1 := by
  let s := H.support.filter (fun E => 0 < H E)
  have hh (E : Prime X) (hE : E ∈ s) : 0 < (1-G E)/H E := by
    obtain ⟨_,he⟩ := Finset.mem_filter.mp hE
    exact div_pos (sub_pos.mpr (h E he.ne')) he
  have ht : ∃ t : ℝ, 0 < t ∧ ∀ E ∈ s, t ≤ (1-G E)/H E := by
    rcases s.eq_empty_or_nonempty with h' | h'
    · exact ⟨1,one_pos,by simp [h']⟩
    obtain ⟨E,hE,he⟩ := s.exists_min_image (fun E => (1-G E)/H E) h'
    exact ⟨_,hh E hE,he⟩
  obtain ⟨t,ht,hle⟩ := ht
  refine ⟨t,ht,fun E => ?_⟩
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,← le_sub_iff_add_le']
  by_cases he : 0 < H E
  · exact (le_div_iff₀ he).mp (hle E
      (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr he.ne',he⟩))
  exact (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp he)).trans (sub_nonneg.mpr (h₀ E))

omit alg in
private lemma coeff_evaluation {D : Divisor X} {a : Modification Y X}
    {E : Prime Y} {w : X.F → ℝ} (hc : Center X w (a.f E.val))
    (hw : ∀ f, w f = (ord E (a.pull f):ℝ)) (hx : IsNormal X.S)
    (hD : RCartier D) {r : ℝ} (he : PullbackCoeff a D E r) : Value w D r := by
  obtain ⟨V,n,c,f,hV,hf,h⟩ := hD.localData (a.f E.val)
  refine ⟨_,V,n,c,f,hc,hV,hf,h,?_⟩
  simp only [hw]
  exact he.unique ⟨V,n,c,f,hV,hf,h,rfl⟩ hx

include alg ch in
private lemma separating_step (hp : p.Prime)
    (hx : Regular X) {J : Prime X} (hj : SmoothPrime J)
    {K D : Divisor X} (hLC : SubLC K J.divisor) (hD : D J = 0)
    (a : Modification Y X) (hy : IsNormal Y.S) (L G H : Divisor Y)
    (hL : IsCanonical L) (hl : PushesTo a L K)
    (hG : PullsTo a (K+J.divisor) (L+G)) (hH : PullsTo a D H) :
    ∃ t : ℝ, 0 < t ∧ ∀ E, (G + t • H) E ≤ 1 := by
  have hK := hLC.1.2.1
  obtain ⟨N,hN,hn,hpos⟩ := hx.klt_zero K hK Y hy a
  have h0 : SubPair K 0 := ⟨hx.normal,hK,hx.realCartier _⟩
  have h := hLC.1
  refine positive_step (fun E => ?_) ?_
  · obtain ⟨r,hD,h0⟩ := hLC.2 Y hy a E
    have hg : LogDiscrepancy a K J.divisor E (1-G E) := by
      refine ⟨L,hL,hl,?_⟩
      rw [show 1+L E-(1-G E) = (L+G) E by rw [Finsupp.add_apply];ring]
      exact hG E
    exact sub_nonneg.mp (h0.trans_eq (Bounded.discUnique h hy hD hg))
  intro E hne
  let v : X.F → ℝ := fun f => (ord E (a.pull f):ℝ)
  obtain ⟨d,hd,hd'⟩ := hpos E
  have ha : Discrepancy X v (1+N E-d) :=
    ⟨K,pair_discrepancy_prime hp a hy K 0 h0 N hN hn E d hd⟩
  have hb : PairDiscrepancy K J.divisor v (1-G E) := by
    have := pair_discrepancy_prime hp a hy K J.divisor h L hL hl E _ (hG E)
    rwa [Finsupp.add_apply,show 1+L E-(L E+G E) = 1-G E by ring] at this
  have hv := hb.2.1.1
  obtain ⟨j,hj'⟩ := RCartier.value_exists J.divisor (hx.realCartier _) hb.2.1
  have he : 1-G E = 1+N E-d-j := hb.2.2.unique
    ((ha.pair_zero h0).subtract hx (by simpa using hj')).2.2
  by_cases hj0 : 0 < j
  · by_cases hprop : Proportional v (primeWeight J (0 : Divisor X))
    · obtain ⟨r,hr,hr'⟩ := hprop
      have hval (f) : v f = r * (ord J f:ℝ) := by
        simpa [primeWeight] using hr' f
      have hc : Center X v (a.f E.val) :=
        center_modified_prime a hy E one_pos (fun _ => (one_mul _).symm)
      have hh := value_of_prime_order hx.normal J hr hval
        (coeff_evaluation hc (fun _ => rfl) hx.normal (hx.realCartier _) (hH E))
      rw [hD,mul_zero] at hh
      exact (hne hh).elim
    have hlt := strict_smooth_score hx hj (Θ := 0) zero_lt_one ha hj' hj0 hprop
    linarith only [he,hlt]
  linarith only [he,hd',hj0]

include alg ch in
private lemma transverse_bound (hp : p.Prime)
    (hx : Regular X) {J : Prime X} (hj : SmoothPrime J)
    {K D : Divisor X} (hLC : SubLC K J.divisor) (hD : D J = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ v a j d, Discrepancy X v a → Value v J.divisor j →
      Value v D d → t*d ≤ a-j := by
  obtain ⟨Y,b,L,G,H,hy,hL,hl,hG,hH,hs⟩ :=
    Session3.resolvePencil hp hLC.1 D (hx.realCartier _)
  obtain ⟨t,ht,hle⟩ := separating_step hp hx hj hLC hD b hy L G H hL hl hG hH
  have hr : Regular Y := fun x => (hs 0 x).1
  refine ⟨t,ht,fun v a j d ha hj' hd => ?_⟩
  have h0 : SubPair K 0 := ⟨hx.normal,hLC.1.2.1,hx.realCartier _⟩
  have h : PairDiscrepancy K J.divisor v (a-j) :=
    (ha.pair_zero h0).subtract hx (by simpa using hj')
  obtain ⟨hu,x,hx'⟩ := h.2.1.pull b
  obtain ⟨n,f,z,hdim,hspan,hval,hbound⟩ := snc_value_le (hs t x) hle hu hx'
  have hv : Value (v ∘ b.pull.symm) (L-(L+G)) (t*d-z) := by
    rw [show L-(L+G) = t • H - (G + t • H) by abel]
    exact ((hd.pull h.2.1.1 hx.normal b hH).boundary_smul t).sub hu hval
  have htest : Test K J.divisor v (t*d-z + ∑ i, (v ∘ b.pull.symm) (germ Y x (f i))) :=
    ⟨Y,hr,b,L,L+G,hL,hl,hG,x,n,f,t*d-z,hx',hdim,hspan,hv,rfl⟩
  linarith only [hbound,h.2.2.1 htest]

omit alg in
private lemma zero_value {v : X.F → ℝ} (hc : Centered X v) :
    Value v (0 : Divisor X) 0 := by
  obtain ⟨_,x,hx⟩ := hc
  exact ⟨x,⊤,0,Fin.elim0,Fin.elim0,hx,trivial,fun i => Fin.elim0 i,by simp,by simp⟩

omit alg in
private lemma profile_divisor (F : Profile X) :
    ∃ D : Divisor X,
      (∀ E, D E = evaluate F (fun f => (ord E f:ℝ))) ∧
      ∀ v, Centered X v → Value v D (evaluate F v) := by
  have hterm (f : X.F) :
      ∃ D : Divisor X, (∀ E, D E = (ord E f:ℝ)) ∧ ∀ v, Centered X v → Value v D (v f) := by
    by_cases h : f = 0
    · subst f
      exact ⟨0,by simp [ord],fun v hv => by rw [hv.1.1]; exact zero_value hv⟩
    obtain ⟨D,hD,-⟩ := principalExists f h
    refine ⟨D,hD.2,fun v hv => ?_⟩
    obtain ⟨_,x,hx⟩ := hv
    exact ⟨x,⊤,1,fun _ => 1,fun _ => f,hx,trivial,fun _ => h,
      fun P _ => by simp [hD.2 P],by simp⟩
  choose D hD hval using hterm
  refine ⟨∑ f ∈ F.support, F f • D f,fun E => ?_,fun v hv => ?_⟩
  · simp only [evaluate,Finsupp.sum,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,hD]
  unfold evaluate Finsupp.sum
  generalize F.support = s
  induction s using Finset.induction_on with
  | empty => simpa using zero_value hv
  | @insert f s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact ((hval f v hv).boundary_smul _).add hv.1 ih

include alg ch in
/-- A fixed row incurs at most a constant times the transverse
discrepancy in excess of the score. Only this one-sided bound is needed
in the perturbation argument. -/
theorem transverse_profile_bound (hp : p.Prime)
    (hx : Regular X) {J : Prime X} (hj : SmoothPrime J)
    {K Θ : Divisor X} (hLC : SubLC K J.divisor) (ht : Θ J < 1)
    (F : Profile X) (hF : evaluate F (primeWeight J Θ) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v q l, Scores J Θ v q l → 0 ≤ l →
      evaluate F v ≤ q + C*l := by
  obtain ⟨D,hD,hval⟩ := profile_divisor F
  have he : (D + Θ - J.divisor) J = 0 := by
    unfold primeWeight evaluate Finsupp.sum at hF
    simp only [← mul_div_assoc,← Finset.sum_div] at hF
    have he : D J = 1-Θ J := by
      rw [hD]
      simpa only [evaluate,Finsupp.sum,one_mul] using (div_eq_iff (sub_pos.mpr ht).ne').mp hF
    simp only [Finsupp.sub_apply,Finsupp.add_apply,he]
    rw [show J.divisor J = 1 by simp [Prime.divisor]]
    ring
  obtain ⟨t,ht',hb⟩ := transverse_bound hp hx hj hLC he
  refine ⟨t⁻¹,(inv_pos.mpr ht').le,fun v q l h h0 => ?_⟩
  obtain ⟨a,b,j,ha,hΘ,hj',hqa,hl⟩ := h
  have hv := ha.choose_spec.2.1
  have h' := hb v a j _ ha hj' (((hval v hv).add hv.1 hΘ).sub hv.1 hj')
  have hh : evaluate F v + b - j ≤ t⁻¹*l := by
    rw [inv_mul_eq_div,le_div_iff₀ ht',mul_comm,hl]
    exact h'
  linarith only [hh,hqa,hl,h0]

end BCHM.Graphs
end
