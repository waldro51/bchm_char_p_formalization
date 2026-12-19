module

public import BCHM.Types.Directed
import BCHM.Session5.MovNef
import BCHM.Session1.Linear
import Mathlib.Tactic.Abel

/-! Numerical comparison on the common graph of a scaling step. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session1

variable {k : Type u} [Field k] {U X Y : Variety k}
variable {s t : Stage U} {v : ℝ} (w : Wall s t v)

private theorem equal_push {A : Divisor s.X} {B : Divisor t.X}
    {L G : Divisor w.W} (ha : PullsTo w.a A L) (hb : PullsTo w.b B G)
    (he : SameTransform w.a w.b A B) : PushesTo w.b (L-G) 0 := by
  intro Q E hq
  have hz : w.f.f (w.a.f E.val) = w.g.f Q.val := by
    rw [← Scheme.Hom.comp_apply, w.comm, Scheme.Hom.comp_apply, hq]
  let P : Prime s.X := ⟨_, Resolution.coheight_one w.f w.cf.2.1 (w.a.f E.val)
    (by rw [hz]; exact w.small Q)⟩
  rw [Finsupp.sub_apply, NV.pullPush _ s.pair.1.2.1.1 ha P E rfl,
    NV.pullPush _ t.pair.1.2.1.1 hb Q E hq, he E P Q rfl hq, sub_self, Finsupp.zero_apply]

private theorem same_adj (x : ℝ) :
    SameTransform w.a w.b (s.D+x • s.C) (t.D+x • t.C) := by
  obtain ⟨K, _, h, g⟩ := w.canonical
  intro E P Q hp hq
  simp only [Stage.D, Finsupp.add_apply, Finsupp.smul_apply, w.scaling E P Q hp hq,
    w.boundary E P Q hp hq, ← h P E hp, ← g Q E hq]

variable [IsAlgClosed k]

theorem contract_degree (f : X.S ⟶ Y.S) (hf : ProjectiveOver f)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) {A : Divisor Y} {B : Divisor X}
    (h : Restricts f A B) (C : Curve X) (hv : C.Vertical f) : degree C B = 0 := by
  rcases NV.restrictDegree hy hx f hf.2 h C with h0|⟨D,hr,_⟩
  · exact h0
  obtain ⟨x,y,hxy⟩ := D.nonconstant
  obtain ⟨u,hu⟩ := hr ▸ Set.mem_range_self (f := D.f) x
  obtain ⟨z,hz⟩ := hr ▸ Set.mem_range_self (f := D.f) y
  exact (hxy (hu.symm.trans ((hv u z).trans hz))).elim

private theorem degree_diff {A : Divisor s.X} {B : Divisor t.X} {L G : Divisor w.W}
    (ha : PullsTo w.a A L) (hb : PullsTo w.b B G)
    (C : Curve w.W) (hv : C.Vertical w.b.f) :
    degree C (L-G) = 0 ∨ ∃ C' : Curve s.X, C'.Vertical w.f.f ∧
      degree C (L-G) = degree C' A := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have hc := realCartierOfFactorial s.fac A
  have hd := realCartierOfFactorial t.fac B
  obtain ⟨M,hm,hM,_⟩ := pullbackExists hx w.normal w.a A hc
  obtain ⟨N,hn,hN,_⟩ := pullbackExists hy w.normal w.b B hd
  obtain rfl := NV.equalPulls hx w.normal hc ha hm
  obtain rfl := NV.equalPulls hy w.normal hd hb hn
  have hg : degree C G = 0 := by
    simpa using (degreeRestriction C G hN w.normal).2 0
      (NV.pullRestricts hy w.normal hb C.f (NV.restrictsConstant (g := C.f ≫ w.b.f) hv hd))
  have he : degree C (L-G) = degree C L := by
    simpa [hg, sub_eq_add_neg] using linearDegree w.normal C L G (-1) hM hN
  rw [he]
  exact NV.degreeAlong w.a hx w.normal w.b.f w.f.f w.g.f w.comm.symm hc ha C hv

private theorem compare_wall {L G : Divisor w.W}
    (ha : PullsTo w.a (s.D+v • s.C) L) (hb : PullsTo w.b (t.D+v • t.C) G) : L = G := by
  obtain ⟨H,hs,_⟩ := w.descent
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have hc := realCartierOfFactorial s.fac (s.D+v • s.C)
  have hd := realCartierOfFactorial t.fac (t.D+v • t.C)
  obtain ⟨M,hm,hM,_⟩ := pullbackExists hx w.normal w.a _ hc
  obtain ⟨N,hn,hN,_⟩ := pullbackExists hy w.normal w.b _ hd
  obtain rfl := NV.equalPulls hx w.normal hc ha hm
  obtain rfl := NV.equalPulls hy w.normal hd hb hn
  have hdg (C : Curve w.W) (hv : C.Vertical w.b.f) : degree C (L-G) = 0 := by
    rcases degree_diff w ha hb C hv with h|⟨C',hC',he⟩
    · exact h
    · exact he.trans (contract_degree _ w.f.projective hx w.cf.2.1 hs C' hC')
  have hp := equal_push w ha hb (same_adj w v)
  apply le_antisymm
  · apply sub_nonneg.mp
    refine negativity w.b hy w.normal (G-L) 0 ?_ ?_ le_rfl
    · rw [neg_sub]
      exact (nefCurveCriterion _ w.b.projective w.normal _ (realSub hM hN)).mpr
        fun C hv => (hdg C hv).ge
    · intro Q E he
      simpa [neg_sub] using congrArg Neg.neg (hp Q E he)
  · apply sub_nonneg.mp
    refine negativity w.b hy w.normal (L-G) 0 ?_ hp le_rfl
    rw [← neg_one_smul ℝ]
    apply (nefCurveCriterion _ w.b.projective w.normal _ (realSmul (realSub hM hN) (-1))).mpr
    intro C hv
    simpa [hdg C hv] using (degree_smul w.normal C (realSub hM hN) (-1)).ge

private theorem compare_zero {L G : Divisor w.W}
    (ha : PullsTo w.a s.D L) (hb : PullsTo w.b t.D G) : G ≤ L := by
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  have hc := realCartierOfFactorial s.fac s.D
  have hd := realCartierOfFactorial t.fac t.D
  obtain ⟨M,hm,hM,_⟩ := pullbackExists hx w.normal w.a _ hc
  obtain ⟨N,hn,hN,_⟩ := pullbackExists hy w.normal w.b _ hd
  obtain rfl := NV.equalPulls hx w.normal hc ha hm
  obtain rfl := NV.equalPulls hy w.normal hd hb hn
  apply sub_nonneg.mp
  refine negativity w.b hy w.normal (L-G) 0 ?_ (equal_push w ha hb ?_) le_rfl
  · rw [← neg_one_smul ℝ]
    apply (nefCurveCriterion _ w.b.projective w.normal _ (realSmul (realSub hM hN) (-1))).mpr
    intro C hv
    rw [degree_smul w.normal C (realSub hM hN)]
    rcases degree_diff w ha hb C hv with h|⟨C',hC',he⟩
    · simp [h]
    · rw [he, ← degree_smul hx C' hc, neg_one_smul]
      have hn := realCartierOfFactorial s.fac (-s.D)
      have hne : 0 ≤ C'.cls (-s.D) := by
        by_cases h0 : C'.cls = 0
        · simp [h0]
        · exact ((ampleConeCriterion w.f.f w.f.projective hx _ hn).mp w.neg
            C'.cls (curve_mem hC') h0).le
      simpa only [Curve.cls, ite_eq_left hn] using hne
  · simpa using same_adj w 0

/-- The difference of the two pullbacks on the graph is a nonnegative
multiple of the fixed effective divisor at zero, vanishing at the wall. -/
theorem wall_difference (x : ℝ) (hv : 0 < v) :
    ∃ D G L M, PullsTo w.a (s.D+x • s.C) D ∧ PullsTo w.b (t.D+x • t.C) G ∧
      PullsTo w.a s.D L ∧ PullsTo w.b t.D M ∧ M ≤ L ∧ D-G = (1-x/v) • (L-M) := by
  obtain ⟨L,hl,_⟩ := pullbackExists s.pair.1.2.1.1 w.normal w.a _
    (realCartierOfFactorial s.fac s.D)
  obtain ⟨M,hm,_⟩ := pullbackExists t.pair.1.2.1.1 w.normal w.b _
    (realCartierOfFactorial t.fac t.D)
  obtain ⟨A,ha,_⟩ := pullbackExists s.pair.1.2.1.1 w.normal w.a _
    (realCartierOfFactorial s.fac s.C)
  obtain ⟨B,hb,_⟩ := pullbackExists t.pair.1.2.1.1 w.normal w.b _
    (realCartierOfFactorial t.fac t.C)
  have he := compare_wall w (pullbackLinear _ _ _ _ _ hl ha v)
    (pullbackLinear _ _ _ _ _ hm hb v)
  refine ⟨_, _, L, M, pullbackLinear _ _ _ _ _ hl ha x,
    pullbackLinear _ _ _ _ _ hm hb x, hl, hm, compare_zero w hl hm, ?_⟩
  have he' : L-M = v • (B-A) := by
    rw [smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  rw [sub_smul, one_smul, show (x / v) • (L-M) = x • (B-A) by
    rw [he', smul_smul, div_mul_cancel₀ _ hv.ne'], smul_sub]
  abel

/-- Effectivity for all parameters up to the wall, without a claim on
strictness over its changing locus. -/
theorem wall_effective (x : ℝ) (hx : x ≤ v) (hv : 0 < v) :
    ∃ D G, PullsTo w.a (s.D+x • s.C) D ∧ PullsTo w.b (t.D+x • t.C) G ∧ G ≤ D := by
  obtain ⟨D,G,L,M,hd,hg,_,_,hle,he⟩ := wall_difference w x hv
  refine ⟨D,G,hd,hg,sub_nonneg.mp ?_⟩
  rw [he]
  exact smul_nonneg (sub_nonneg.mpr ((div_le_one hv).mpr hx)) (sub_nonneg.mpr hle)

end BCHM.Directed
end
