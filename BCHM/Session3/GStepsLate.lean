module

public import BCHM.Session3.GStepsCenter
public import BCHM.Session3.ValRegular
public import BCHM.Session3.ValValue
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict discrepancy away from a smooth prime and convergence of the two scores. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Graphs
variable {k : Type u} [Field k] {X W : Variety k} {J : Prime X} {Θ : Divisor X}

theorem centered_proportional (hx : IsNormal X.S) (ht : Θ J < 1)
    {v : X.F → ℝ} (hw : Weight X v) (hc : Center X v J.val) :
    Proportional v (primeWeight J Θ) := by
  have := primeStalkDVR hx J
  obtain ⟨t,ht'⟩ := IsDiscreteValuationRing.exists_irreducible (X.S.presheaf.stalk J.val)
  let z := germ X J.val t
  have hz : z ≠ 0 := Scheme.algebraMap_functionField_ne_zero ht'.ne_zero
  have hp : 0 < v z := (hc t ht'.ne_zero).2.mpr ht'.not_isUnit
  refine ⟨v z * (1 - Θ J), mul_pos hp (sub_pos.mpr ht), fun f => ?_⟩
  by_cases hf : f = 0
  · simp [hf, hw.1, primeWeight, ord]
  let g := f / z ^ (ord J f)
  have hg : g ≠ 0 := div_ne_zero hf (zpow_ne_zero _ hz)
  have h0 : ord J g = 0 := by
    unfold g z germ ord
    rw [Scheme.ord_div _ hf (zpow_ne_zero _ hz), Scheme.ord_zpow_algebraMap_irreducible ht',
      sub_self]
  obtain ⟨u,hu⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := J.val) g).mpr h0.ge
  have hu0 : u ≠ 0 := by intro h; apply hg; rw [← hu,h,map_zero]
  have hzero : v g = 0 := by
    have hh := hc u hu0
    unfold germ at hh
    rw [hu] at hh
    refine le_antisymm (le_of_not_gt ?_) hh.1
    intro h
    have hm : u ∈ IsLocalRing.maximalIdeal _ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hh.2.mp h
    have hle := (Scheme.mem_maximalIdeal_iff_one_le_ord hu0).mp hm
    rw [hu] at hle
    exact (not_le.mpr (by rw [h0]; exact zero_lt_one : ord J g < 1)) hle
  rw [primeWeight, mul_assoc, mul_div_cancel₀ _ (sub_pos.mpr ht).ne']
  have he := hw.2.2.1 g _ hg (zpow_ne_zero (ord J f) hz)
  rw [show g * z ^ (ord J f) = f from div_mul_cancel₀ _ (zpow_ne_zero _ hz),
    hzero, zero_add, hw.zpow z hz, mul_comm] at he
  exact he

private theorem second_parameter {x : X.S} (hj : J.val ⤳ x) (hne : x ≠ J.val)
    {n : ℕ} {t : Fin n → X.S.presheaf.stalk x}
    (ht : Ideal.span (Set.range t) = IsLocalRing.maximalIdeal _) (i : Fin n) :
    ∃ j, j ≠ i ∧ t j ≠ 0 := by
  by_contra! hz
  have hm : IsLocalRing.maximalIdeal (X.S.presheaf.stalk x) = Ideal.span {t i} := by
    rw [← ht]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.singleton_subset_iff.mpr
      (Set.mem_range_self i)))
    rintro _ ⟨j,rfl⟩
    by_cases h : j = i
    · subst j
      exact Ideal.subset_span rfl
    rw [hz j h]
    exact Ideal.zero_mem _
  have h1 : (IsLocalRing.maximalIdeal (X.S.presheaf.stalk x)).spanFinrank ≤ 1 := by
    rw [hm]
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite
      (R := X.S.presheaf.stalk x) (Set.finite_singleton (t i))
  have he : Order.coheight x ≤ 1 := by
    have hr := ringKrullDim_le_spanFinrank_maximalIdeal (X.S.presheaf.stalk x)
    have hh : ringKrullDim (X.S.presheaf.stalk x) ≤ 1 := hr.trans (by exact_mod_cast h1)
    rw [ringKrullDim_stalk_eq_coheight] at hh
    exact_mod_cast hh
  have hlt : x < J.val := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hj) fun h =>
    hne (((Scheme.le_iff_specializes.mp h).antisymm hj).eq)
  have hu := Order.coheight_add_one_le hlt
  rw [J.property] at hu
  have := hu.trans he
  norm_num at this

/-- At a smooth prime an order having positive value on the prime either
has a second positive parameter in the identity discrepancy test or is
already proportional to the prime order. -/
theorem strict_smooth_score (hx : Regular X) (hj : SmoothPrime J)
    (ht : Θ J < 1) {v : X.F → ℝ}
    {a j : ℝ} (ha : Discrepancy X v a) (hjv : Value v J.divisor j)
    (hp : 0 < j) (hm : ¬ Proportional v (primeWeight J Θ)) :
    j < a := by
  have hweight := ha.choose_spec.2.1.1
  obtain ⟨x,hc⟩ := ha.choose_spec.2.1.2
  have hne : x ≠ J.val := by
    rintro rfl
    exact hm (centered_proportional hx.normal ht hweight hc)
  have hJ : x ∈ J.locus := by
    by_contra h
    have hz : Value v J.divisor 0 := by
      let V : X.S.Opens := ⟨J.locusᶜ, isClosed_closure.isOpen_compl⟩
      refine ⟨x,V,0,Fin.elim0,Fin.elim0,hc,h,fun i => Fin.elim0 i,?_,by simp⟩
      intro P hP
      have hn : J ≠ P := by rintro rfl; exact hP (subset_closure (Set.mem_singleton _))
      simp [Prime.divisor,hn]
    exact hp.ne (Value.unique hweight hx.normal hz hjv)
  obtain ⟨_,n,t,hdim,hspan,m,_,htm⟩ := hj x hJ
  let I : {Q : Prime X // J.divisor Q ≠ 0 ∧ x ∈ Q.locus} :=
    ⟨J, by simp [Prime.divisor], hJ⟩
  let i := m I
  obtain ⟨U,hu,hue⟩ := htm I
  have heq : EquationOn J.divisor U (germ X x (t i)) := hue
  have hval : j = v (germ X x (t i)) := by
    exact Value.unique hweight hx.normal hjv ⟨x,U,1,fun _ => 1,
      fun _ => germ X x (t i),hc,hu, fun _ => heq.1, fun Q hQ => by simp [heq.2 Q hQ], by simp⟩
  have hs (l) (hl : t l ≠ 0) : 0 < v (germ X x (t l)) := by
    apply (hc _ hl).2.mpr
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← hspan]
    exact Ideal.subset_span (Set.mem_range_self l)
  obtain ⟨K, ⟨hn,hK,hcart⟩, _, hlub⟩ := ha
  have hnn (l) : 0 ≤ v (germ X x (t l)) := by
    by_cases h : t l = 0
    · simp [h, hweight.1]
    exact (hs l h).le
  have hpush : PushesTo (Modification.identity X) K K := by
    intro Q E h
    rw [show E = Q from Subtype.ext h]
  have hpull : PullsTo (Modification.identity X) (K+0) (K+0) := by
    intro Q
    obtain ⟨c, hc', _⟩ := pullbackCoeffUnique hn hn (.identity X) Q (K+0) hcart
    rwa [← identityCoeff _ _ hc']
  have hzero : Value v (K - (K+0)) 0 := by
    rw [add_zero, sub_self]
    exact ⟨x, ⊤, 0, Fin.elim0, Fin.elim0, hc, trivial, fun i => Fin.elim0 i, by simp, by simp⟩
  have hsum : ∑ l, v (germ X x (t l)) ≤ a := by
    apply hlub.1
    refine ⟨X,hx,.identity X,K,K+0,hK,hpush,hpull,x,n,t,0,hc,hdim,hspan,hzero,?_⟩
    exact (zero_add _).symm
  obtain ⟨l, hli, hl⟩ := second_parameter (specializes_iff_mem_closure.mpr hJ) hne hspan i
  refine lt_of_lt_of_le ?_ hsum
  rw [hval, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact lt_add_of_pos_right _ (Finset.sum_pos' (fun l _ => hnn l)
    ⟨l, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ _⟩, hs l hl⟩)

theorem weight_limit {v : ℕ → X.F → ℝ} {u : X.F → ℝ}
    (hv : ∀ n, Weight X (v n)) (hc : Tendsto v atTop (𝓝 u)) : Weight X u := by
  have ht := tendsto_pi_nhds.mp hc
  refine ⟨tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr (fun n => (hv n).1.symm)),
    fun c => tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr
      (fun n => ((hv n).2.1 c).symm)), ?_, ?_⟩
  · intro f g hf hg
    exact tendsto_nhds_unique (ht (f*g))
      (((ht f).add (ht g)).congr (fun n => ((hv n).2.2.1 f g hf hg).symm))
  · intro f g hf hg hfg
    exact le_of_tendsto_of_tendsto ((ht f).min (ht g)) (ht (f+g))
      (Eventually.of_forall fun n => (hv n).2.2.2 _ _ hf hg hfg)

end BCHM.Graphs
end
end
