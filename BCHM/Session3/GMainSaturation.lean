module
public import BCHM.Session3.GMainLimit
import BCHM.Session3.ValPrime
import BCHM.Session3.ValValue
import BCHM.Resolution
public import BCHM.Session2.ResolutionProduct
import BCHM.Session3.ValOperators
import BCHM.Session3.ValCanonical
import BCHM.Session3.ValShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finiteness of discrepancy under arbitrary identifications of the
function field. A bounded loss for the Frobenius coordinates on one
smooth model bounds every trace test on a second model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [CharP k p]
  {M X Y T : Variety k} {Z : Chart T}

/-- A trace attaining one has at least one low-valued term in its
expansion in any Frobenius basis. -/
private lemma trace_bound (hp : p.Prime) (hx : Regular X) (e : Y.F ≃+* X.F)
    (v : X.F → ℝ) {d : ℝ} (hd : Discrepancy X v d)
    (A : Y.F →+ Y.F) (hA : ∀ s t, A (s^p*t) = s*A t) :
    ∃ C : ℝ, ∀ f, A f = 1 → v (e f) ≤ C := by
  obtain ⟨n,hn,_⟩ := hd.choose_spec.1.2.1
  obtain ⟨b⟩ := fullFrobeniusBasis hp n hn
  obtain ⟨B,hB⟩ := projectionBound hp hx n b v d hd
  let g := fun i => e (A (e.symm (b.basis i)))
  obtain ⟨L,hL⟩ := (Set.finite_range (v ∘ g)).bddBelow
  have hw := hd.choose_spec.2.1.1
  refine ⟨(B-L)*(p:ℝ),fun f hf => ?_⟩
  have hfn : f ≠ 0 := fun h => zero_ne_one (by rwa [h,map_zero] at hf)
  have hsum : ∑ i, b.coord i (e f) * g i = 1 := by
    have he := congrArg (fun x => e (A (e.symm x))) (b.expansion (e f))
    simp only [RingEquiv.symm_apply_apply,hf,map_one,map_sum,map_mul,map_pow] at he
    apply Eq.trans _ he.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (e.symm (b.basis i)),hA,map_mul,e.apply_symm_apply]
  obtain ⟨i,_,hi,hle⟩ := hw.term_of_sum Finset.univ (fun i => b.coord i (e f) * g i)
    (hsum.trans_ne one_ne_zero)
  rw [hsum,hw.one,hw.2.2.1 _ _ (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi)] at hle
  have hli : L ≤ v (g i) := hL (Set.mem_range_self i)
  have hbd := hB (e f) i ((map_ne_zero_iff e e.injective).mpr hfn) (left_ne_zero_of_mul hi)
  exact (div_le_iff₀ (show 0 < (p : ℝ) by exact_mod_cast hp.pos)).mp (by linarith)

lemma transport_discrepancy (hp : p.Prime) (hx : Regular X) (hy : Regular Y)
    (e : Y.F ≃+* X.F) (v : X.F → ℝ) {d : ℝ} (hd : Discrepancy X v d)
    (hv : Centered Y (v ∘ e)) : ∃ r, Discrepancy Y (v ∘ e) r := by
  obtain ⟨K,n,hn,_⟩ := canonicalExists Y hy.normal
  obtain ⟨A⟩ := Operator.exists_of_regular hp hy hn
  obtain ⟨b,hb⟩ := RCartier.value_exists A.K.K (hy.realCartier _) hv
  obtain ⟨C,hC⟩ := trace_bound hp hx e v hd A.T A.extracts.1
  have hp' : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  obtain ⟨r,_,hr⟩ := discrepancy_of_trace (d := C/((p:ℝ)-1)-b) hp hy hv
    A.K A.T A.extracts hb (by
      rw [sub_add_cancel,mul_div_cancel₀ _ hp'.ne']
      exact hC)
  exact ⟨r,hr⟩

lemma transport_pair (hp : p.Prime) (hx : Regular X) (e : Y.F ≃+* X.F)
    (v : X.F → ℝ) {d : ℝ} (hd : Discrepancy X v d)
    (hv : Centered Y (v ∘ e)) {K B : Divisor Y} (hq : SubPair K B) :
    ∃ r, PairDiscrepancy K B (v ∘ e) r := by
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨W,a,_,hw,-⟩ := initialResolution hfrob hq.1
  change Regular W at hw
  obtain ⟨L,⟨hL,hpush⟩,-⟩ := canonicalLift a hq.1 hw.normal K hq.2.1
  obtain ⟨G,hG,_,_⟩ := pullbackExists hq.1 hw.normal a _ hq.2.2
  have hS : SubPair L (G-L) := ⟨hw.normal,hL,hw.realCartier _⟩
  have he : PullsTo a (K+B) (L+(G-L)) := by rwa [add_comm L,sub_add_cancel]
  have hw' := hv.pull a
  obtain ⟨r,hr⟩ := transport_discrepancy hp hx hw (a.pull.symm.trans e) v hd hw'
  have h0 : SubPair L 0 := ⟨hw.normal,hL,hw.realCartier _⟩
  obtain ⟨b,hb⟩ := RCartier.value_exists ((G-L)-0) (hw.realCartier _) hw'
  refine ⟨r-b,(crepantChange hp hw.normal a K B L (G-L) hq hS hpush he _ _).mpr ?_⟩
  exact (hr.pair_zero h0).subtract hw hb

private lemma pull_chart_weight {v : X.F → ℝ} (e : Y.F ≃+* X.F)
    (he : ∀ c, e (scalar Y c) = scalar X c)
    (hw : Weight X v) : Weight Y (v ∘ e) := by
  refine ⟨by simp [hw.1],fun c => ?_,fun a b ha hb => ?_,fun a b ha hb hab => ?_⟩
  · change v (e (scalar Y c)) = 0
    rw [he]
    exact hw.2.1 c
  · rw [Function.comp_apply,map_mul]
    exact hw.2.2.1 _ _ (by simpa) (by simpa)
  · rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,map_add]
    exact hw.2.2.2 _ _ (by simpa) (by simpa) (by simpa [← map_add])

lemma Chart.discrepancy_exists (hp : p.Prime) (hx : Regular X)
    (Y : Chart T) (e : T.F ≃+* X.F) (he : ∀ c, e (scalar T c) = scalar X c)
    (v : X.F → ℝ) {d : ℝ} (hd : Discrepancy X v d)
    (hA : NonnegativeOn Y.A (v ∘ e)) :
    ∃ r, Y.Q (v ∘ e) r := by
  have hw := pull_chart_weight e he hd.choose_spec.2.1.1
  have hw' : Weight Y.Y ((v ∘ e) ∘ Y.ι.symm) :=
    pull_chart_weight Y.ι.symm (fun c => by rw [← Y.const,Y.ι.symm_apply_apply]) hw
  have hcent : Centered Y.Y ((v ∘ e) ∘ Y.ι.symm) := by
    apply centered_of_affine_base Y.a Y.affine hw'
    intro s
    apply hA
    change IsSection (0 : Divisor Y.W) ⊤ 1
      (Y.a.pull.symm (Y.ι (Y.ι.symm (Y.a.pull _))))
    rw [Y.ι.apply_symm_apply,Y.a.pull.symm_apply_apply]
    by_cases h : s = 0
    · exact .inl (by simp [h])
    refine .inr (fun P _ => ?_)
    simpa [ord] using Scheme.ord_algebraMap_section_nonneg (U := ⊤) ⟨P.val,trivial⟩ h
  obtain ⟨r,hr⟩ := transport_pair hp hx (Y.ι.symm.trans e) v hd hcent Y.barePair
  exact ⟨r,(Y.q_iff _ r).mpr hr⟩

theorem WideTower.discrepancy (hp : p.Prime) (hx : Regular X) (R : WideTower Z)
    (e : T.F ≃+* X.F) (he : ∀ c, e (scalar T c) = scalar X c)
    (v : X.F → ℝ) {d : ℝ} (hd : Discrepancy X v d) {r : ℝ}
    (hr : (R.Y 0).Q (v ∘ e) r) (hA : ∀ i, (R.P i).AtPoint (v ∘ e)) (i : ℕ) :
    (R.P i).Q (v ∘ e) r := by
  obtain ⟨s,hs⟩ := (R.P i).discrepancy_exists hp hx e he v hd (hA i).1
  have h := (R.later (Nat.zero_le i)).rings.2.2 _ _ ((R.selected i).1.2.2.2.2.2 _ _ hs)
  have heq : s = r := (((R.Y 0).q_iff _ _).mp h).2.2.unique (((R.Y 0).q_iff _ _).mp hr).2.2
  exact heq ▸ hs

/-- Resolving the locus of the chosen prime gives a smooth representative
of the same order, without any factoriality condition on its current model. -/
lemma smooth_display (hp : p.Prime) {v : X.F → ℝ} (h : Divisorial X v) :
    ∃ (Y : Variety k) (a : Modification Y X) (J : Prime Y) (r : ℝ), Regular Y ∧
      SmoothPrime J ∧ 0 < r ∧ ∀ f, v f = r*(ord J (a.pull f):ℝ) := by
  obtain ⟨W,hw,a,P,r,hr,he⟩ := h
  let Z : Closeds W.S := ⟨support P.divisor,Session3.supportClosed _⟩
  have hz : Z ≠ ⊤ := by
    intro e
    exact Session3.genericOutside P.divisor (show genericPoint W.S ∈ Z by rw [e];trivial)
  let M : Markings W := ⟨{Z},fun z h => (Finset.mem_singleton.mp h).symm ▸ hz,
     ∅,by simp,∅,∅,by simp⟩
  have hM : M.closedUnion = Z := by simp [M,Markings.closedUnion]
  have hg : M.GoodOn ⊥ := by simp [M,Markings.GoodOn]
  have : Fact p.Prime := ⟨hp⟩
  have hfrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨Y,b,_,hy,_,_,_,⟨D,hD,_,hs⟩,_⟩ := simultaneousResolution hfrob hw M ⊥ hg
  obtain ⟨J,hJ⟩ := (b.primeOver hw P).exists
  have hmem : J.val ∈ D := by
    apply hD
    change b.f J.val ∈ M.closedUnion
    rw [hM,hJ]
    exact Set.mem_iUnion₂.mpr ⟨P,by simp [Prime.divisor],subset_closure rfl⟩
  refine ⟨Y,Resolution.compose a b,J,r,fun y => (hs y).1,?_,hr,fun f => ?_⟩
  · intro y _
    apply Session3.sncAtOfStrictAt finiteOrderSupport hy D _ _ y (hs y)
    simp only [support,Set.iUnion_subset_iff]
    intro Q hQ
    have eq : J = Q := by
      by_contra hne
      simp [Prime.divisor] at hQ
      exact hne hQ.symm
    rw [← eq]
    exact closure_minimal (Set.singleton_subset_iff.mpr hmem) D.isClosed
  · change v f = r * (ord J (b.pull (a.pull f)):ℝ)
    rw [b.ord_pull hw hy _ _ hJ,he]

/-- Normalize at the discrepancy of the bare pair. The crepant divisor
on the display model subsequently measures the score of all test weights. -/
lemma Chart.display (hp : p.Prime) (Z : Chart T) {v : T.F → ℝ}
    (hv : Z.PrimeOrder v) (hq : Z.Q v 1) :
    ∃ (X : Variety k) (a : Modification X Z.Y) (J : Prime X) (L Θ : Divisor X),
      Regular X ∧ SmoothPrime J ∧ IsCanonical L ∧ PushesTo a L Z.K ∧
      PullsTo a (Z.K+Z.bareBoundary) (L+Θ) ∧ Θ J < 1 ∧
      ∀ f, primeWeight J Θ (a.pull (Z.ι f)) = v f := by
  obtain ⟨X,a,J,r,hx,hj,hr,he⟩ := smooth_display hp hv
  obtain ⟨L,⟨hl,hpush⟩,_⟩ := canonicalLift a Z.barePair.1 hx.normal Z.K Z.barePair.2.1
  obtain ⟨G,hG,_,_⟩ := pullbackExists Z.barePair.1 hx.normal a _ Z.barePair.2.2
  have hh := (pair_discrepancy_prime hp a hx.normal Z.K Z.bareBoundary Z.barePair
    L hl hpush J _ (hG J)).rescale hr
  rw [← funext he] at hh
  have h := hh.2.2.unique ((Z.q_iff _ _).mp hq).2.2
  have eq : r*(1-(G-L) J) = 1 := by rw [Finsupp.sub_apply,show 1-(G J-L J) = 1+L J-G J by ring]; exact h
  have ht : (G-L) J < 1 := sub_pos.mp (pos_of_mul_pos_right (eq.symm ▸ one_pos) hr.le)
  refine ⟨X,a,J,L,G-L,hx,hj,hl,hpush,by rwa [add_comm L,sub_add_cancel],ht,fun f => ?_⟩
  have ho := he (Z.ι f)
  rw [Function.comp_apply,Z.ι.symm_apply_apply] at ho
  rw [primeWeight,ho,div_eq_iff (sub_pos.mpr ht).ne',mul_right_comm,eq,one_mul]

/-- Store the isolated profiles on a smooth model, keeping the prefix
and all of its test functions available for the later perturbation. -/
theorem WideTower.profile_data (hp : p.Prime) (R : WideTower Z) {v : T.F → ℝ}
    (hv : (R.Y 0).PrimeOrder v) (hq : (R.Y 0).Q v 1)
    (hC : NonnegativeOn (R.Y 0).C v)
    (hi : ∀ i, idealOrder (R.I i) v = 1/(R.c 0:ℝ))
    (hf : ∀ i, v (R.f i) = ((R.c i:ℝ)-R.c (i+1)) / ((R.e i:ℝ)*R.c 0))
    (hc : ∀ i, (R.P i).AtPoint v) (hrec : R.Recorded v) :
    ∃ (X : Variety k) (b : Modification X (R.Y 0).Y)
      (J : Prime X) (L Θ : Divisor X)
      (H : Profiles J Θ (Complement (Resolution.compose (R.Y 0).a b) (R.Y 0).D))
      (n : ℕ) (G : Finset T.F), Regular X ∧ SmoothPrime J ∧ IsCanonical L ∧
      PushesTo b L (R.Y 0).K ∧
      PullsTo b ((R.Y 0).K+(R.Y 0).bareBoundary) (L+Θ) ∧
      (∀ f, primeWeight J Θ (b.pull ((R.Y 0).ι f)) = v f) ∧
      (∀ f ∈ Complement (Resolution.compose (R.Y 0).a b) (R.Y 0).D, ∃ t : k,
        f = scalar X t ∨ 0 < primeWeight J Θ (f-scalar X t)) ∧
      (∃ z ∈ R.I 0, H.b = b.pull ((R.Y 0).ι z)) ∧
      (∀ w l, Scores J Θ w 1 l → (∀ i < n, w (b.pull ((R.Y 0).ι (R.f i))) = v (R.f i)) →
        Proportional w (primeWeight J Θ)) ∧
      Isolates H ∧ H.c = R.c 0 ∧ G.Nonempty ∧ 0 ∉ G ∧
      (∀ g ∈ G, v g = 1/(R.c 0:ℝ) ∧ g ∈ spanOf T (R.I n)) ∧
      ∀ i, ∃ j ≤ n, ∃ g ∈ G, H.P i = R.rowOn ((R.Y 0).ι.trans b.pull) j g := by
  let Y := R.Y 0
  obtain ⟨X,b,J,L,Θ,hx,hj,hl,hpush,hθ,ht,hv'⟩ := Y.display hp hv hq
  let a := Resolution.compose Y.a b
  let e := Y.ι.trans b.pull
  have he (c) : e (scalar T c) = scalar X c := by
    change b.pull (Y.ι (scalar T c)) = _
    rw [Y.const,pull_scalar]
  have hmem (f) : e f ∈ Complement a Y.D ↔ f ∈ Y.C := by
    change (b.pull (Y.ι f) = 0 ∨ ∀ P : Prime Y.W, P ≠ Y.D →
      0 ≤ ord P (Y.a.pull.symm (b.pull.symm (b.pull (Y.ι f))))) ↔
      (Y.ι f = 0 ∨ ∀ P : Prime Y.W, P ≠ Y.D → 0 ≤ ord P (Y.a.pull.symm (Y.ι f)))
    simp
  have hW : Weight T v := by
    have hw := ((Y.q_iff _ _).mp hq).2.1.1
    have hw' := pull_chart_weight Y.ι Y.const hw
    simpa only [Function.comp_def,Y.ι.symm_apply_apply] using hw'
  have hbase := Y.data.2.2.2.2.2.2.1.2.1
  have hq' (w l) (hr : SameResidue (Complement a Y.D) (primeWeight J Θ) w)
      (hs : Scores J Θ w 1 l) : Weight T (w ∘ e) ∧ ∀ i, (R.P i).Q (w ∘ e) 1 := by
    obtain ⟨d,t,j,hd,hvΘ,_,hrt,_⟩ := hs
    have hu := pull_chart_weight e he hd.choose_spec.2.1.1
    have hr' : SameResidue Y.C v (w ∘ e) :=
      ⟨fun f h => hr.1 _ ((hmem _).mpr h),fun f h => by
        rw [← hv' f];exact hr.2 _ ((hmem _).mpr h)⟩
    refine ⟨hu,R.discrepancy hp hx e he w hd ?_ (fun i => (R.centres hW hu hc hr' i).1)⟩
    have h0 : SubPair L 0 := ⟨hx.normal,hl,hx.realCartier _⟩
    have h' : PairDiscrepancy L Θ w 1 := by
      rw [hrt]
      exact (hd.pair_zero h0).subtract hx (by simpa using hvΘ)
    apply (Y.q_iff _ _).mpr
    apply (crepantChange hp hx.normal b Y.K Y.bareBoundary L Θ Y.barePair h'.1 hpush hθ _ _).mpr
    have hh : ((w ∘ e) ∘ Y.ι.symm) ∘ b.pull.symm = w := by
      ext f
      simp [e]
    rwa [hh]
  have hscores (w : X.F → ℝ) : Y.Q (w ∘ e) 1 ↔ ∃ l, Scores J Θ w 1 l := by
    have hh : ((w ∘ e) ∘ Y.ι.symm) ∘ b.pull.symm = w := by
      ext f
      simp [e]
    have hpair : SubPair L Θ := ⟨hx.normal,hl,hx.realCartier _⟩
    have h0 : SubPair L 0 := ⟨hx.normal,hl,hx.realCartier _⟩
    rw [Y.q_iff,crepantChange hp hx.normal b Y.K Y.bareBoundary L Θ Y.barePair
      hpair hpush hθ _ _,hh]
    constructor
    · intro hp'
      obtain ⟨d,hd⟩ := hp'.ordinary_exists hx
      obtain ⟨j,hj'⟩ := RCartier.value_exists J.divisor (hx.realCartier _) hp'.2.1
      obtain ⟨t,ht'⟩ := RCartier.value_exists Θ (hx.realCartier _) hp'.2.1
      exact ⟨_,d,t,j,hd,ht',hj',hp'.2.2.unique
        ((hd.pair_zero h0).subtract hx (by simpa using ht')).2.2,rfl⟩
    rintro ⟨l,d,t,j,hd,hvΘ,_,hrt,_⟩
    rw [hrt]
    exact (hd.pair_zero h0).subtract hx (by simpa using hvΘ)
  obtain ⟨H,n,G,h⟩ := R.isolate hp hW hi hf hc hC a Y.D hx hbase Y.affine J hj Θ ht
    e hmem hv' hrec hscores hq'
  refine ⟨X,b,J,L,Θ,H,n,G,hx,hj,hl,hpush,hθ,hv',?_,h⟩
  intro f h
  obtain ⟨g,rfl⟩ := e.surjective f
  obtain ⟨t,ht⟩ := R.residue hc g ((hmem g).mp h)
  refine ⟨t,?_⟩
  rw [← he,← map_sub,show primeWeight J Θ (e _) = _ from hv' _]
  exact ht.imp_left (congrArg e)

end BCHM.Graphs
end
