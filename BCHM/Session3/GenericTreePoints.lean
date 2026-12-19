module

public import BCHM.Session3.GenericTreeOrder
public import BCHM.Graphs
import BCHM.Session3.GStepsTower
import BCHM.Session2.ResolutionStalk
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith

/-!
# Thresholds at generic centres

Use all valuations with positive order on the centre ideal. They are
allowed to have centre above a proper specialization of the marked
point. The saturated floor provides the strict positivity used when the
denominator in the threshold quotient is positive.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.Generic
variable {k : Type u} [Field k] {T : Variety k}

theorem point_image (Y : Chart T) :
    ∃ J : Finset Y.Y.F, J.Nonempty ∧ 0 ∉ J ∧
      (∀ t ∈ J, IsSection (0 : Divisor Y.Y) ⊤ 1 t) ∧
      (∃ x : Y.Y.S, ∀ t ∈ J, ∃ r : Y.Y.S.presheaf.stalk x, ¬ IsUnit r ∧ germ Y.Y x r = t) ∧
      ∀ v d, Y.Q v d → idealOrder Y.m v = idealOrder J (v ∘ Y.ι.symm) := by
  obtain ⟨I,hi,hI⟩ := point_generators Y
  refine ⟨I.image Y.ι, hi.image _, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨g,hg,he⟩ := Finset.mem_image.mp h
    exact hI.2.1 ((map_eq_zero Y.ι).mp he ▸ hg)
  · intro t ht
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    refine Or.inr fun P _ => ?_
    have := primeStalkDVR Y.data.2.1.1.2.1.1 P
    have hn : 0 ≤ Scheme.ord (Y.ι g) P.val :=
      (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp (regular_on_chart Y.base (hI.1 hg).1 _)
    simpa [ord] using hn
  · obtain ⟨x,hx⟩ := Resolution.surjective Y.a Y.x
    refine ⟨x,fun t ht => ?_⟩
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
    have hh : ∃ r : Y.W.S.presheaf.stalk (Y.a.f x), ¬ IsUnit r ∧
        germ Y.W (Y.a.f x) r = Y.a.pull.symm (Y.ι g) := by
      rw [hx]
      exact (hI.1 hg).2
    obtain ⟨r,hr,he⟩ := hh
    refine ⟨Y.a.f.stalkMap x r,fun h => hr ((isUnit_map_iff (Y.a.f.stalkMap x).hom _).mp h),?_⟩
    rw [germ,Y.a.pull_stalk,show algebraMap _ _ r = _ from he,RingEquiv.apply_symm_apply]
  intro v d hq
  have hw := chart_weight hq
  have hn := chart_nonnegative hq
  rw [order_generated hI hi hw hn,idealOrder,idealOrder]
  congr 1
  ext s
  constructor
  · rintro ⟨f,hf,hf0,rfl⟩
    exact ⟨_,Finset.mem_image_of_mem Y.ι hf,(map_ne_zero _).mpr hf0,by simp⟩
  · rintro ⟨g,hg,hg0,rfl⟩
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨f,hf,(map_ne_zero _).mp hg0,by simp⟩

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p]

include alg ch in
theorem computesThreshold (hp : p.Prime) (Z : Chart T) (B : Marks Z)
    (hb : Positive Z B.val Z.m 0) :
    ∃ r : ℚ, 0 < r ∧ IsLeast (Ratios Z B.val) (r : ℝ) := by
  have hpos : ∀ v d, Z.PrimeOrder v → Z.Q v d → B.val v < d :=
    fun v d hv hd => by simpa using hb v hv d hd
  obtain ⟨H,hH,hk,hr,hfor,hback⟩ :=
    Graphs.Chart.marked_subpair hp (fun {_} hX E N hn hk => discrepancy_prime hp hX E N hn hk) Z.base B hpos
  obtain ⟨I,hi,hz,ha,hc,he⟩ := point_image Z
  obtain ⟨s,hs,⟨w,hw,horder,hd⟩,hmin⟩ := pair_minimum hp Z.K H hH hk hr I hi hz ha hc
  refine ⟨s,hs,?_,?_⟩
  · have hq := hback w _ hd
    have heq : (w ∘ Z.ι) ∘ Z.ι.symm = w := by ext f; simp
    have he' := he _ _ hq
    rw [heq] at he'
    refine ⟨w ∘ Z.ι,_,by change Divisorial Z.Y ((w ∘ Z.ι) ∘ Z.ι.symm); rwa [heq],hq,he'.symm ▸ horder,?_⟩
    rw [add_sub_cancel_right,he',mul_div_cancel_right₀ _ horder.ne']
  · rintro t ⟨v,d,hv,hq,hi,rfl⟩
    apply (le_div_iff₀ hi).mpr
    rw [he v d hq]
    exact hmin _ _ hv (hfor v d hq)

omit alg in
theorem descendant_data {Z Y : Chart T} (ha : Descendant Z Y) :
    Z.A ⊆ Y.A ∧ Z.m ⊆ Y.m ∧ (∀ v, Y.PrimeOrder v → Z.PrimeOrder v) ∧
      (∀ v d, Y.Q v d → Z.Q v d) := by
  induction ha with
  | refl => exact ⟨Set.Subset.rfl, Set.Subset.rfl, fun _ h => h, fun _ _ h => h⟩
  | tail _ h ih =>
    obtain ⟨hA, hm, _, _, hprime, hQ⟩ := h.1
    exact ⟨ih.1.trans hA, ih.2.1.trans (hm ▸ Set.inter_subset_right),
      fun v h => ih.2.2.1 v (hprime v h), fun v d h => ih.2.2.2 v d (hQ v d h)⟩

include alg ch in
theorem thresholdMonotone (hp : p.Prime) (Z Y : Chart T) (ha : Descendant Z Y)
    (B : Marks Z) (hb : Positive Z B.val Z.m 0) :
    threshold Z B.val ≤ threshold Y B.val := by
  obtain ⟨hA, hm, hprime, hQ⟩ := descendant_data ha
  let B' : Marks Y :=
    ⟨B.count, B.f, fun i => ⟨hA (B.regular i).1, (B.regular i).2⟩, B.e, B.effective⟩
  have hb' : Positive Y B'.val Y.m 0 := by
    intro v hv d hd
    change B.val v + 0 * idealOrder Y.m v < d
    simpa only [zero_mul, add_zero] using hb v (hprime v hv) d (hQ v d hd)
  obtain ⟨r, hr, hr'⟩ := computesThreshold hp Z B hb
  obtain ⟨s, hs, hs'⟩ := computesThreshold hp Y B' hb'
  change sInf (Ratios Z B.val) ≤ sInf (Ratios Y B'.val)
  rw [hr'.csInf_eq, hs'.csInf_eq]
  obtain ⟨v, d, hv, hvd, hpY, he⟩ := hs'.1
  have hne : ∃ f ∈ Z.m, f ≠ 0 := by
    obtain ⟨w, a, _, _, hw, _⟩ := hr'.1
    by_contra hn
    have hempty : {t | ∃ f ∈ Z.m, f ≠ 0 ∧ t = w f} = (∅ : Set ℝ) :=
      Set.eq_empty_of_forall_notMem fun _ ⟨f, hf, hf', _⟩ => hn ⟨f, hf, hf'⟩
    rw [idealOrder, hempty, Real.sInf_empty] at hw
    exact lt_irrefl _ hw
  have hle : idealOrder Y.m v ≤ idealOrder Z.m v := by
    obtain ⟨f, hf, hf'⟩ := hne
    have hbd : BddBelow {t | ∃ g ∈ Y.m, g ≠ 0 ∧ t = v g} := by
      by_contra hn
      rw [idealOrder, Real.sInf_of_not_bddBelow hn] at hpY
      exact lt_irrefl _ hpY
    exact csInf_le_csInf hbd ⟨v f, f, hf, hf', rfl⟩
      fun _ ⟨g, hg, hg', e⟩ => ⟨g, hm hg, hg', e⟩
  have hpos : 0 < d - B.val v := sub_pos.mpr (by
    simpa only [zero_mul, add_zero] using hb v (hprime _ hv) d (hQ _ _ hvd))
  rw [he]
  exact (hr'.2 ⟨v, d, hprime _ hv, hQ _ _ hvd, hpY.trans_le hle, rfl⟩).trans
    (div_le_div_of_nonneg_left hpos.le hpY hle)

include alg ch in
theorem below_threshold (hp : p.Prime) (X : Chart T) (B : Marks X)
    (hb : Positive X B.val X.m 0) (I : Finset T.F) (hi : I.Nonempty)
    (hI : GeneratesIdeal X I) (t : ℚ) (ht : 0 < t) (hle : (t:ℝ) < threshold X B.val) :
    Positive X B.val I t := by
  intro v hv d hd
  rw [← order_generated hI hi (chart_weight hd) (chart_nonnegative hd)]
  rcases lt_or_ge 0 (idealOrder X.m v) with hpos|hn
  · obtain ⟨r,-,hr⟩ := computesThreshold hp X B hb
    rw [threshold,hr.csInf_eq] at hle
    have h := (lt_div_iff₀ hpos).mp (hle.trans_le (hr.2 ⟨v,d,hv,hd,hpos,rfl⟩))
    linarith
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have h := hb v hv d hd
  rw [zero_mul,add_zero] at h
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht'.le hn)).trans_lt h

include alg ch in
theorem roundOrder (hp : p.Prime)
    (Z Y : Chart T) (ha : Transition Z Y) (B : Marks Z)
    (hb : Positive Z B.val Z.m 0) (c : ℝ) (hc : 0 < c)
    (h : Inverted Y B.val Z.m c) (ht : threshold Y B.val ≤ c) :
    (Y.q:ℝ) ≤ B.val Y.v + c * idealOrder Z.m Y.v := by
  obtain ⟨hA,hm,_,_,hpri,hQ⟩ := ha
  let BY : Marks Y :=
    ⟨B.count, B.f, fun i => ⟨hA (B.regular i).1, (B.regular i).2⟩, B.e, B.effective⟩
  have hby : Positive Y BY.val Y.m 0 := by
    intro v hv d hd'
    change B.val v + 0 * idealOrder Y.m v < d
    simpa only [zero_mul, add_zero] using hb v (hpri v hv) d (hQ v d hd')
  obtain ⟨r,_,hr⟩ := computesThreshold hp Y BY hby
  change sInf (Ratios Y BY.val) ≤ c at ht
  rw [hr.csInf_eq] at ht
  obtain ⟨v,d,_,hq,hpos,heq⟩ := hr.1
  have hv' : Y.AtPoint v := by
    refine ⟨chart_nonnegative hq,fun f hf hne => ?_⟩
    have hbd : BddBelow {t | ∃ g ∈ Y.m, g ≠ 0 ∧ t = v g} :=
      ⟨0,fun t ⟨g,hg,_,e⟩ => e.symm ▸ chart_nonnegative hq g hg.1⟩
    exact hpos.trans_le (csInf_le hbd ⟨f,hf,hne,rfl⟩)
  have hvalue := hq
  obtain ⟨_,_,_,⟨x,_,_,_,_,hv,_⟩,_⟩ := hvalue
  obtain ⟨s,hs,hsv⟩ := positive_floor_value Y hv hv'
  have hne : ∃ f ∈ Z.m, f ≠ 0 := by
    obtain ⟨_,_,⟨w,_,_,_,hw,_⟩,-⟩ := computesThreshold hp Z B hb
    by_contra hn
    have hempty : {t | ∃ f ∈ Z.m, f ≠ 0 ∧ t = w f} = (∅ : Set ℝ) :=
      Set.eq_empty_of_forall_notMem fun _ ⟨f,hf,hf',_⟩ => hn ⟨f,hf,hf'⟩
    rw [idealOrder, hempty, Real.sInf_empty] at hw
    exact lt_irrefl _ hw
  have hle : idealOrder Y.m v ≤ idealOrder Z.m v := by
    obtain ⟨f,hf,hf'⟩ := hne
    have hbd : BddBelow {t | ∃ g ∈ Y.m, g ≠ 0 ∧ t = v g} :=
      ⟨0, fun t ⟨g,hg,_,e⟩ => e.symm ▸ hv'.1 g hg.1⟩
    exact csInf_le_csInf hbd ⟨v f,f,hf,hf',rfl⟩
      fun _ ⟨g,hg,hg',e⟩ => ⟨g,(show Z.m ⊆ Y.m from hm ▸ Set.inter_subset_right) hg,hg',e⟩
  rw [heq] at ht
  have hdiff : d - B.val v ≤ c * idealOrder Z.m v :=
    ((div_le_iff₀ hpos).mp ht).trans (mul_le_mul_of_nonneg_left hle hc.le)
  have hbound := h v d s hq hv' hsv
  exact le_of_sub_nonpos (by
    rw [← sub_sub]
    exact nonpos_of_mul_nonpos_left (hbound.trans (sub_nonpos.mpr hdiff)) hs)

include alg ch in
theorem systemInversion (hp : p.Prime) (nearby : LcNearInput k p (topologicalKrullDim T.S))
    (hd : InRange p T) (Z Y : Chart T) (B : Marks Z) (I : Finset T.F)
    (c : ℝ) (hc : 0 < c) (h : FloorTest Y B I c) :
    Inverted Y B.val I c := by
  intro w d s hq hw hs
  exact system_bound_near hp nearby hd B I hc h hq
    (fun x hx => ⟨x,centered_floor Y hw x hx,specializes_iff_mem_closure.mpr (subset_closure rfl)⟩) hs

/-- The marked transition is required to preserve compatibility with
the chosen prime while adjoining a prescribed finite set. -/
def Step (L : Chart T → Prop) : Prop :=
  ∀ (Z : Chart T) (hf : Tree.Live L Z)
      (F : Finset T.F) (hF : (F : Set T.F) ⊆ Z.C) (B : Marks Z)
      (I : Finset T.F) (hi : I.Nonempty) (hz : 0 ∉ I) (hm : (I : Set T.F) ⊆ Z.m)
      (t : ℚ) (ht : 0 < t) (h : Positive Z B.val I t),
      ∃ Y : Chart T, Tree.Live L Y ∧ Transition Z Y ∧ MarkedPair Y B I t ∧
        (F : Set T.F) ⊆ Y.A ∧
        0 < idealOrder I Y.v ∧ B.val Y.v + (t:ℝ) * idealOrder I Y.v < Y.q

include alg ch in
theorem inputs (hp : p.Prime) (hd : InRange p T) {n : ℕ} (hn : topologicalKrullDim T.S = n)
    (len : ∀ Y : Graphs.Chart T, LengthOn Y.Y)
    (nearby : LcNearInput k p (topologicalKrullDim T.S))
    {L : Chart T → Prop} (step : Step L) : Tree.Inputs T n L := by
  exact ⟨fun Z => restoreDVR Z.base,
    computesThreshold hp,thresholdMonotone hp,point_generators,below_threshold hp,step,
    (fun Z Y h B I hi => budget_from_length hp hd n len hn Z.base Y.base h.1 B I
      (fun _ hf => (hi hf).1)),
    (fun Z Y _ B I _ _ _ => systemInversion hp nearby hd Z Y B I),roundOrder hp,
    fun {_ _} hI hi {_} hw hv => order_generated hI hi hw hv,
    fun Y => (fixedDiscrepancy hp Y.base).2.1,
    fun {_ _ _} h => chart_weight h,fun {_ _ _} h => chart_nonnegative h⟩

end BCHM.Graphs.Generic
end
