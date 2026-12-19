module

public import BCHM.Session4.InductionBound
public import BCHM.Types.Strata
import BCHM.Session4.DirShift
import BCHM.Session4.DirDimension
import BCHM.Session4.DirRestart
import BCHM.Session4.DirAmple
import BCHM.Dilution
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter Strata
open scoped Topology

namespace Directed

private lemma different_contains {I : Set ℝ} (hi : I ⊆ Set.Icc 0 1) :
    I ⊆ differences I := by
  intro t ht
  exact Or.inr ⟨1, 1, fun _ => t, Nat.one_pos, fun _ => ht, by simpa using (hi ht).2,
    by simp⟩

private lemma different_mono {I J : Set ℝ} (h : I ⊆ J) : differences I ⊆ differences J := by
  rintro t (ht | ⟨m, n, b, hm, hb, hs, he⟩)
  · exact Or.inl ht
  · exact Or.inr ⟨m, n, b, hm, fun i => h (hb i), hs, he⟩

private lemma iterates_mono {I : Set ℝ} (hi : I ⊆ Set.Icc 0 1) :
    Monotone (fun i : ℕ => (differences^[i]) I) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact different_contains hi
  | succ i ih =>
    rw [Function.iterate_succ_apply' differences (i+1), Function.iterate_succ_apply' differences i]
    rw [Function.iterate_succ_apply'] at ih
    exact different_mono ih

-- @supports dir:adjunction
-- @proof dir:coefficient | 857 | standard
/-- One more different moves a bounded chain of coefficient sets forward
by one level, including the coefficient one. -/
theorem nextDifferent (I : Set ℝ) (d : ℕ) (h : 0 ∈ I) (hi : I ⊆ Set.Icc 0 1) :
    differences (⋃ i ≤ d, (differences^[i]) I) ⊆
      ⋃ i ≤ d+1, (differences^[i]) I := by
  have hsub : (⋃ i ≤ d, (differences^[i]) I) ⊆ (differences^[d]) I :=
    Set.iUnion_subset fun _ => Set.iUnion_subset fun hle => iterates_mono hi hle
  intro t ht
  refine Set.mem_iUnion₂.mpr ⟨d+1, le_rfl, ?_⟩
  rw [Function.iterate_succ_apply']
  exact different_mono hsub ht

-- @supports dir:representative
-- @proof dir:incidences | 884 | standard
/-- In a descending-chain coefficient set, strict improvement at successive
occurrences of one fixed place allows only finitely many occurrences. -/
theorem finiteIncidences (I : Set ℝ) (hi : DCC I) (J : Set ℕ) (c : ℕ → ℝ)
    (h : ∀ j ∈ J, c j ∈ I) (hs : ∀ i ∈ J, ∀ j ∈ J, i < j → 1-c i < 1-c j) :
    J.Finite := by
  by_contra hinf
  have hunb : ∀ n, ∃ j > n, j ∈ J := by
    intro n
    by_contra! hn
    exact hinf ((Set.finite_Iic n).subset fun j hj => le_of_not_gt fun hgt => hn j hgt hj)
  obtain ⟨φ, hφ, hm⟩ := Nat.exists_strictMono_subsequence hunb
  apply hi.2 (c ∘ φ) (fun i => h _ (hm i))
  intro i j hij
  exact (sub_lt_sub_iff_left (1 : ℝ)).mp (hs _ (hm i) _ (hm j) (hφ hij))

-- @supports dir:representative close:scaling
-- @proof dir:finiteChanges | 913 | standard
/-- A comparison which improves some coordinate at every change cannot
keep changing if all the coordinate vectors belong to a finite set. -/
theorem finiteChanges {ι : Type u} (d : ℕ → ι → ℝ) (h : Monotone d)
    (hf : (Set.range d).Finite) (change : ℕ → Prop)
    (hc : ∀ i, change i → ∃ e, d i e < d (i+1) e) :
    ∀ᶠ i in atTop, ¬ change i := by
  obtain ⟨_, ⟨n, rfl⟩, hmax⟩ := hf.exists_maximal (Set.range_nonempty d)
  refine eventually_atTop.2 ⟨n, fun i hi hchange => ?_⟩
  obtain ⟨e, he⟩ := hc i hchange
  exact (not_lt_of_ge ((hmax (Set.mem_range_self (i+1)) (h (by omega))) e))
    (lt_of_le_of_lt (h hi e) he)

def Clear (s : Stage U) {Z : Variety k} (a : Modification s.X Z) (d : ℕ) : Prop :=
  ∀ T : Set s.X.S, Stratum s.B T → topologicalKrullDim T ≤ d →
    ∀ x ∈ T, IsoAt a.f (a.f x)

def AvoidThrough (r : Run U) (d : ℕ) : Prop :=
  ∀ᶠ i in atTop, Clear (r.s i) (r.w i).f d ∧ Clear (r.s (i+1)) (r.w i).g d

def LimitRepresentative (s : Stage U) (u : ℝ) : Prop :=
  ∃ B, Dlt s.K B ∧ RelLinEq s.π B (s.B+u • s.C) ∧
    (∀ P, s.B P = 1 → B P = 1) ∧ AmpleFraction s.π B

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime)
    (r : Run U) (hr : InRange p (r.s 0).X)
include alg ch hp hr

-- @supports close:scaling
-- @proof dir:limit | 12263 | standard
/-- The nonincreasing positive scaling parameters converge to a
nonnegative number bounded above by every wall parameter. -/
theorem limitExists : ∃ u : ℝ, 0 ≤ u ∧ (∀ i, u ≤ r.u i) ∧ Tendsto r.u atTop (𝓝 u) := by
  have hb : BddBelow (Set.range r.u) := ⟨0, by rintro _ ⟨i, rfl⟩; exact (r.pos i).le⟩
  exact ⟨⨅ i, r.u i, le_ciInf fun i => (r.pos i).le,
    ciInf_le hb, tendsto_atTop_ciInf r.mono hb⟩

omit hr in
-- @supports dir:representative
-- @proof dir:successor | 866 | research
/-- With smaller strata already disjoint, apply finite marked geography
on the normalized strata of the next dimension. -/
theorem clearNext [InductionBound.{u} p] (hr : InScope p (r.s 0).X) (hc : r.Controlled) (u : ℝ) (hu : Tendsto r.u atTop (𝓝 u))
    (h : LimitRepresentative (r.s 0) u) (d : ℕ) (hprev : AvoidThrough r d) :
    AvoidThrough r (d+1) := by
  obtain ⟨v,hv,hle,ht⟩ := limitExists hp r hr.inRange
  have hev := tendsto_nhds_unique ht hu
  subst v
  obtain ⟨F,hF,he,hret,ha⟩ := h
  filter_upwards [avoid_represented hp r hr hc hv hle hu hF he hret ha] with i hi
  constructor
  · intro Z hZ _ x hx
    obtain ⟨J,⟨P,hP⟩,hunit,_,hsub,_⟩ := hZ
    exact hi.1 x (Set.mem_iUnion₂.mpr ⟨P,hunit P hP,hsub P hP hx⟩)
  · intro Z hZ _ x hx
    obtain ⟨J,⟨P,hP⟩,hunit,_,hsub,_⟩ := hZ
    exact hi.2 x (Set.mem_iUnion₂.mpr ⟨P,hunit P hP,hsub P hP hx⟩)

omit alg ch hp hr in
private theorem stage_dim (s : Stage U) : ∃ n : ℕ, topologicalKrullDim s.X.S = n := by
  obtain ⟨n, hn, _⟩ := s.pair.1.2.1.2.1
  exact ⟨n, hn⟩

omit hr in
theorem stage_range [InductionBound.{u} p] (hr : InScope p (r.s 0).X) (i : ℕ) : InScope p (r.s i).X := by
  induction i with
  | zero => exact hr
  | succ i ih =>
    have he := dimension_eq_of_field_equiv hp
      ((r.w i).b.pull.trans (r.w i).a.pull.symm) (stage_dim (r.s (i+1))) (stage_dim (r.s i))
    exact ⟨hr.1, he.trans_lt ih.2⟩

omit alg ch hp hr in
private theorem clear_locus (s : Stage U) (a : Modification s.X X)
    (hd : InRange p s.X) (h : Clear s a p) :
    ∀ x ∈ FloorLocus s.B, IsoAt a.f (a.f x) := by
  intro x hx
  obtain ⟨P, hp, hx⟩ := Set.mem_iUnion₂.mp hx
  have hs : Stratum s.B P.locus := by
    refine ⟨{P}, Finset.singleton_nonempty P, ?_, isIrreducible_singleton.closure, ?_, ?_⟩
    · simpa using hp
    · simp
    · exact fun _ _ hs _ => hs P (Finset.mem_singleton_self P)
  exact h _ hs ((topologicalKrullDim_subspace_le _ _).trans hd.2.le) x hx

omit hr in
-- @supports dir:main dir:representative
-- @proof dir:all | 913 | standard
/-- The characteristic bound exceeds the dimension of every floor
component on either side, so this stage of the induction suffices. -/
theorem clearFloor [InductionBound.{u} p] (hr : InScope p (r.s 0).X) (h : AvoidThrough r p) : ∀ᶠ i in atTop, (r.w i).Avoids := by
  filter_upwards [h] with i hi
  exact ⟨clear_locus _ _ (stage_range hp r hr i).inRange hi.1,
    clear_locus _ _ (stage_range hp r hr (i+1)).inRange hi.2⟩

omit alg ch hp hr in
private theorem misses_iso_fibres {π : X.S ⟶ Y.S} (C : Curve X) (hv : C.Vertical π)
    (x : C.T.S) : ¬ IsoAt π (π (C.f x)) := by
  rintro ⟨V, hx, hΓ⟩
  obtain ⟨y, z, hyz⟩ := C.nonconstant
  have hmem (t : C.T.S) : C.f t ∈ π ⁻¹ᵁ V := by
    change π (C.f t) ∈ V
    rwa [hv t x]
  let a : π ⁻¹ᵁ V := ⟨C.f y, hmem y⟩
  let b : π ⁻¹ᵁ V := ⟨C.f z, hmem z⟩
  have hab : (π ∣_ V) a = (π ∣_ V) b := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe π V a).trans ((hv y z).trans
      (morphismRestrict_base_coe π V b).symm)
  exact hyz (congrArg Subtype.val ((π ∣_ V).homeomorph.injective hab))

omit alg ch hp hr in
private theorem trivial_off_prime (C : Curve X) (P : Prime X)
    (hq : QCartier P.divisor) (hdis : ∀ x : C.T.S, C.f x ∉ P.locus) :
    Restricts C.f (-P.divisor) 0 := by
  obtain ⟨m, hm, hcart⟩ := hq
  have he (x : C.T.S) : LocalEquation (m • P.divisor) (C.f x) 1 := by
    refine ⟨⟨P.locusᶜ, isClosed_closure.isOpen_compl⟩, hdis x, one_ne_zero, ?_⟩
    intro Q hQ
    have hn : Q ≠ P := by
      rintro rfl
      exact hQ (subset_closure (Set.mem_singleton _))
    simp [Prime.divisor, Finsupp.single_eq_of_ne hn, ord, Scheme.ord_one]
  have hzero : Cartier (0 : Divisor C.T) := by
    intro x
    exact ⟨⊤, 1, trivial, one_ne_zero, by simp [ord, Scheme.ord_one]⟩
  have hr : RestrictsCartier C.f (m • P.divisor) 0 := by
    refine ⟨hcart, hzero, 1, 1, he _, one_ne_zero, fun Q =>
      ⟨1, 1, he _, ?_, one_ne_zero, by simp [ord, Scheme.ord_one]⟩⟩
    exact ⟨1, by simp, by simp⟩
  refine ⟨1, fun _ => -(m : ℝ)⁻¹, fun _ => m • P.divisor, fun _ => 0,
    fun _ => hr, ?_, by simp⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, hm']

omit ch hp hr in
private theorem ample_neg_prime_meets {π : X.S ⟶ Y.S} (hπ : ProjectiveOver π)
    (hn : IsNormal X.S) (hrk : RankOne π) (P : Prime X) (hq : QCartier P.divisor)
    (ha : Ample π (-P.divisor)) (hi : ∀ x ∈ P.locus, IsoAt π (π x)) : False := by
  obtain ⟨H, hH, hne, _⟩ := hrk
  apply hne
  rw [NumEq, sub_zero]
  refine ⟨hH, fun C hv => ?_⟩
  by_contra hneg
  have hc : C.cls ≠ 0 := by
    intro hz
    exact hneg (by simpa [Curve.cls, hH] using congrFun hz H)
  have hcone : C.cls ∈ Cone π := by
    apply subset_closure
    exact ⟨1, fun _ => C, fun _ => 1, fun _ => ⟨hv, Set.subset_univ _, zero_le_one⟩, by simp⟩
  have hc' : RCartier (-P.divisor) := by
    obtain ⟨n, c, D, hd, he⟩ := ha
    exact ⟨n+1, c, D, fun i => (hd i).2.1, he⟩
  have hpos := (ampleConeCriterion π hπ hn _ hc').mp ha C.cls hcone hc
  have hres := trivial_off_prime C P hq (fun x hx => misses_iso_fibres C hv x (hi _ hx))
  have hz := (degreeRestriction C _ hc' hn).2 0 hres
  simp [Curve.cls, hc', hz] at hpos

-- @supports dir:main
-- @proof dir:negative | 846 | hard
/-- A contracted curve on which a unit prime has negative degree lies
in that prime and witnesses failure of avoidance. -/
theorem negativeMeets (i : ℕ) (h : (r.w i).FloorNegative) : ¬ (r.w i).Avoids := by
  rintro havoid
  obtain ⟨P, hp, ha⟩ := h
  have hq : QCartier P.divisor := by
    apply (r.s i).fac
    intro Q
    by_cases he : P = Q
    · exact ⟨1, by simp [Prime.divisor, he]⟩
    · exact ⟨0, by simp [Prime.divisor, he]⟩
  exact ample_neg_prime_meets (r.w i).f.projective (r.s i).pair.1.2.1.1 (r.w i).rank
    P hq ha fun x hx => havoid.1 x (Set.mem_iUnion₂.mpr ⟨P, hp, hx⟩)

-- @supports dir:main
-- @proof dir:oldFloor | 846 | standard
/-- A nonnegative limiting perturbation of a boundary which remains
dlt retains every original unit coefficient. -/
theorem retainedFloor (hc : r.Controlled) (u : ℝ) (hu : Tendsto r.u atTop (𝓝 u))
    (hd : Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C)) :
    ∀ P, (r.s 0).B P = 1 → ((r.s 0).B+u • (r.s 0).C) P = 1 := by
  intro P hp
  obtain ⟨hn, δ, hδ, hle⟩ := hc
  have hle' := Finsupp.le_def.mp hle P
  have hn' := Finsupp.le_def.mp hn P
  simp [Fraction, hp] at hle'
  have he : (r.s 0).C P = 0 := le_antisymm
    (le_of_not_gt fun hpos => (not_lt_of_ge hle') (mul_pos hδ hpos)) hn'
  simp [he, hp]

-- @supports dir:restart
-- @proof dir:zeroRestart | 932 | research
/-- At limit zero dilute a small part of the ample summand on the
earlier model to restore ampleness on the starting model. -/
theorem restartZero (hc : r.Controlled) (v : ℝ) (hv : r.u 0 ≤ v)
    (h : Restart (r.s 0) v) : LimitRepresentative (r.s 0) 0 := by
  exact restart_before hp (r.s 0) hc.1 le_rfl ((r.pos 0).trans_le hv) h

omit ch hp hr in
private theorem klt_after_dilution {K B G : Divisor X} (h : KltPair K B)
    (hd : Dlt K (B+G)) (hno : Dilution.NoNewPlaces K B G) : KltPair K (B+G) := by
  refine ⟨hd.1.2.1, hd.1.1, fun T hn a => ?_⟩
  obtain ⟨L, hl, hp, hpos⟩ := h.2.2 T hn a
  have huniq := canonicalLift a h.1.1 hn K h.1.2.1
  refine ⟨L, hl, hp, fun E => ?_⟩
  obtain ⟨d, hd, hle⟩ := hd.1.2.2 T hn a E
  have hlt : 0 < d := by
    refine hle.lt_of_ne ?_
    intro hz
    obtain ⟨L', hl', hp', hc⟩ := hno T hn a E (hz.symm ▸ hd)
    rw [huniq.unique ⟨hl', hp'⟩ ⟨hl, hp⟩, sub_zero] at hc
    obtain ⟨v, hv, hlt⟩ := hpos E
    exact hlt.ne ((pullbackCoeffUnique h.1.1 hn a E _ h.1.2.2).unique hv hc)
  obtain ⟨L', hl', hp', he⟩ := hd
  rw [huniq.unique ⟨hl', hp'⟩ ⟨hl, hp⟩] at he
  exact ⟨_, he, sub_lt_self _ hlt⟩

omit alg ch hp hr in
private theorem ample_scale {π : X.S ⟶ U.S} {A : Divisor X} (ha : Ample π A)
    {u : ℝ} (hu : 0 < u) : Ample π (u • A) := by
  obtain ⟨n, c, L, hl, rfl⟩ := ha
  exact ⟨n, fun i => u * c i, L, fun i => ⟨mul_pos hu (hl i).1, (hl i).2⟩,
    by simp only [Finset.smul_sum, mul_smul]⟩

omit hr in
theorem positive_representative (s : Stage U) (hk : KltPair s.K s.B)
    (ha : Ample s.π s.C) (u : ℝ) (hu : 0 < u) :
    ∃ G, KltPair s.K G ∧ Big s.π G ∧ RelLinEq s.π (s.K+G) (s.D+u • s.C) := by
  have hamp := ample_scale ha hu
  have hs := semiample_of_ample hk.1.1 _ hamp
  obtain ⟨F, _, he, _, _, hpert⟩ :=
    Dilution.dltPerturbation hp s.π s.proj s.K s.B _ s.pair hs 1 one_pos
  obtain ⟨hd, hno, _⟩ := hpert 1 zero_le_one (by simp)
  rw [one_smul] at hd hno
  refine ⟨s.B+F, klt_after_dilution hk hd hno, ?_, ?_⟩
  · have hs' : RelLinEq s.π (u • s.C) F := by
      obtain ⟨n, c, D, hb, he⟩ := he
      exact ⟨n, fun i => -c i, D, hb, by rw [← neg_sub, he]; simp [Finset.sum_neg_distrib]⟩
    have hbig := bigOfNumerical _ s.proj hk.1.1 _ _
      (numericalOfLinear _ s.proj hk.1.1 _ _ hs') ⟨_, hamp, le_rfl⟩
    obtain ⟨A, ha, hle⟩ := hbig
    exact ⟨A, ha, hle.trans (le_add_of_nonneg_left hk.2.1)⟩
  · obtain ⟨n, c, D, hb, he⟩ := he
    exact ⟨n, c, D, hb, by rw [← add_assoc, Stage.D, add_sub_add_left_eq_sub, he]⟩

-- @supports close:scaling
-- @proof dir:bigLimit | 12266 | hard
/-- A positive limit gives a big perturbation by the ample scaling class.
At zero use the original big boundary or rescale a big adjoint. -/
theorem bigLimit (hk : KltPair (r.s 0).K (r.s 0).B) (ha : Ample (r.s 0).π (r.s 0).C)
    (u : ℝ) (hu : 0 ≤ u)
    (hb : 0 < u ∨ Big (r.s 0).π (r.s 0).B ∨ Big (r.s 0).π (r.s 0).D) :
    ∃ (t : ℝ) (G : Divisor (r.s 0).X), 0 < t ∧ KltPair (r.s 0).K G ∧
      Big (r.s 0).π G ∧ RelLinEq (r.s 0).π ((r.s 0).K+G) (t • ((r.s 0).D+u • (r.s 0).C)) := by
  rcases hu.eq_or_lt with hzero | hpos
  · subst u
    rw [zero_smul, add_zero]
    rcases hb with hfalse | hb | hb
    · exact (lt_irrefl _ hfalse).elim
    · exact ⟨1, _, one_pos, hk, hb, 0, 0, 0, fun i => Fin.elim0 i, by simp [Stage.D]⟩
    · obtain ⟨G, t, _, ht, hg, hb, he, _⟩ :=
        bigPerturbation hp hr (r.s 0).proj (r.s 0).fac _ _ hk hb
      exact ⟨1+t, G, add_pos one_pos ht, hg, hb, he⟩
  · obtain ⟨G, hg, hb, he⟩ := positive_representative hp (r.s 0) hk ha u hpos
    exact ⟨1, G, one_pos, hg, hb, by rwa [one_smul]⟩

end Directed

end BCHM
end
end

