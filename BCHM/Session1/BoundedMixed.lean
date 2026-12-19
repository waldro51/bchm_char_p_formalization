module

public import BCHM.Session1.BoundedVolumeOrder
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.FrameRelations
import BCHM.Session1.RealDegree
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero

/-! Extend mixed monotonicity to real Cartier directions by simultaneous
approximation. At integral approximants an error less than one in the
coefficient of a prime preserves the inequality defining a section. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Stacks.HProjective
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Comparison
open BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {H J : Divisor X} {n r : ℕ}

private lemma cartier_integer {A : Divisor X} (ha : Cartier A) (z : ℤ) :
    Cartier ((z : ℝ) • A) := by
  have hc (j : ℕ) : Cartier (j • A) := by
    induction j with
    | zero =>
      rw [zero_smul]
      exact fun _ => ⟨⊤,1,trivial,one_ne_zero,fun P _ => by simp [ord]⟩
    | succ j ih => rw [succ_nsmul]; exact cartier_add ih ha
  obtain ⟨m,rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa [Nat.cast_smul_eq_nsmul] using hc m
  · simpa [Nat.cast_smul_eq_nsmul] using cartier_neg (hc m)

private lemma linear_sum (g : Divisor X → ℝ)
    (hl : ∀ D H t, RCartier D → RCartier H → g (D+t • H) = g D + t * g H)
    (A : Fin r → Divisor X) (ha : ∀ i, Cartier (A i)) (c : Fin r → ℝ)
    (s : Finset (Fin r)) :
    g (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i * g (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : g 0 = 0 := by simpa using (hl 0 0 1 realZero realZero).symm
    simp [hz]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm,
      hl _ _ _ (realSum _ _ (fun i => realSmul (realCartier (ha i)) _)) (realCartier (ha i)),
      ih,add_comm]

set_option maxHeartbeats 900000 in
private lemma real_nonnegative (g : Divisor X → ℝ)
    (hl : ∀ D H t, RCartier D → RCartier H → g (D+t • H) = g D + t * g H)
    (h : ∀ D, Cartier D → ∀ z : X.F, z ≠ 0 → IsSection D ⊤ 1 z → 0 ≤ g D)
    (J : Divisor X) (hj : RCartier J) {t : X.F} (ht : t ≠ 0)
    (hp : ∀ P : Prime X, 0 ≤ (ord P t : ℝ) + J P) : 0 ≤ g J := by
  obtain ⟨r,c,A,ha,rfl⟩ := hj
  let B := ∑ i, c i • A i
  choose z l hl' _ hz using
    fun m : ℕ => Real.exists_pi_nat_abs_mul_sub_lt c (Nat.succ_pos m)
  let E (m : ℕ) := ∑ i, (z m i : ℝ) • A i
  have hc (m : ℕ) : Cartier (E m) := by
    suffices h' : ∀ s : Finset (Fin r), Cartier (∑ i ∈ s, (z m i : ℝ) • A i) from h' _
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact fun _ => ⟨⊤,1,trivial,one_ne_zero,fun P _ => by simp [ord]⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact cartier_add (cartier_integer (ha i) _) ih
  have err (i : Fin r) : Tendsto (fun m => (l m : ℝ) * c i - z m i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro m
    simpa only [Function.comp_apply,Nat.cast_succ] using (hz m i).le
  have lim (v : Fin r → ℝ) : Tendsto
      (fun m => (l m : ℝ) * (∑ i, c i * v i) - ∑ i, (z m i : ℝ) * v i)
      atTop (𝓝 0) := by
    have hh := tendsto_finsetSum Finset.univ fun i _ => (err i).mul_const (v i)
    simpa only [sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum,zero_mul,
      Finset.sum_const_zero] using hh
  have good (P : Prime X) :
      ∀ᶠ m in atTop, 0 ≤ (ord P (t ^ l m) : ℝ) + E m P := by
    have hh : Tendsto (fun m => (l m : ℝ) * B P - E m P) atTop (𝓝 0) := by
      simpa only [B,E,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul] using lim (fun i => A i P)
    filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with m hm
    have he : -1 < (ord P (t ^ l m) : ℝ) + E m P := by
      rw [ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast]
      have hp' : 0 ≤ (ord P t : ℝ) + B P := hp P
      unfold ord at hp'
      change (l m : ℝ) * B P - E m P < 1 at hm
      linarith only [hm,mul_nonneg (Nat.cast_nonneg (l m)) hp']
    obtain ⟨a,ha'⟩ := coeff_integer (hc m) P
    rw [ha'] at he ⊢
    have hi : (-1 : ℤ) < ord P (t ^ l m) + a := by exact_mod_cast he
    exact_mod_cast (show 0 ≤ ord P (t ^ l m) + a from by omega)
  let s := Finset.univ.biUnion (fun i => (A i).support)
  have hg : ∀ᶠ m in atTop, 0 ≤ g (E m) := by
    filter_upwards [s.eventually_all.mpr (fun P _ => good P)] with m hm
    refine h _ (hc m) _ (pow_ne_zero (l m) ht)
      ((unroundedSectionTest _ _ _ _ (pow_ne_zero (l m) ht)).mpr ?_)
    intro P _
    rw [Nat.cast_one,one_mul]
    by_cases hP : P ∈ s
    · exact hm P hP
    have he (i) : A i P = 0 := Finsupp.notMem_support_iff.mp (fun hi =>
      hP (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))
    have hh := hp P
    simp only [E,Finset.sum_apply',Finsupp.smul_apply,he,smul_zero,Finset.sum_const_zero,
      add_zero,ord,Scheme.ord_pow,Int.cast_mul,Int.cast_natCast] at hh ⊢
    exact mul_nonneg (Nat.cast_nonneg _) hh
  have hh : Tendsto (fun m => (l m : ℝ) * g B - g (E m)) atTop (𝓝 0) := by
    simp only [B,E,linear_sum g hl A ha]
    exact lim (fun i => g (A i))
  by_contra! hn
  obtain ⟨m,hm,he⟩ := (hg.and (hh.eventually (lt_mem_nhds hn))).exists
  have h1 : (1 : ℝ) ≤ l m := by exact_mod_cast hl' m
  change g B < (l m : ℝ) * g B - g (E m) at he
  have h2 := mul_le_mul_of_nonpos_right h1 hn.le
  rw [one_mul] at h2
  exact he.not_ge ((sub_le_self _ hm).trans h2)

private lemma perturbation (hx : IsNormal X.S) (hu : IsIso U.toSpec) (hπ : ProjectiveOver π)
    (g : Divisor X → ℝ) (hl : ∀ D H t, RCartier D → RCartier H → g (D+t • H) = g D + t * g H)
    (h : ∀ D, IntegralAmple π D → 0 ≤ g D) (B : Divisor X) (hb : NefByPerturbation B) :
    0 ≤ g B := by
  obtain ⟨A,ha,_⟩ := effectiveAmple hx hπ
  have hg := h A ⟨ha.1,ampleOfCartier ha⟩
  by_contra! hn
  let t := -g B / (g A + 1)
  have ht : 0 < t := div_pos (neg_pos.mpr hn) (by positivity)
  have hle := nonnegative_on_ample g hl h _ (ample_at_point _ hu
    (hb.2 A ⟨U,π,hu,hπ,ampleOfCartier ha⟩ t ht))
  rw [hl B A t hb.1 (realCartier ha.1)] at hle
  have he : t * (g A + 1) = -g B := div_mul_cancel₀ _ (by positivity)
  linarith

private lemma nef_nonnegative (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (hu : IsIso U.toSpec) (hπ : ProjectiveOver π) (I : IntersectionForm X (r+1))
    (J : Divisor X) (hj : RCartier J) {t : X.F} (ht : t ≠ 0)
    (hs : ∀ P : Prime X, 0 ≤ (ord P t : ℝ) + J P)
    (E : Fin r → Divisor X) (he : ∀ i, NefByPerturbation (E i)) :
    0 ≤ I.value (Fin.cons J E) := by
  have aux (T : Finset (Fin r)) (A : Fin r → Divisor X)
      (ha : ∀ i ∈ T, NefByPerturbation (A i)) (hb : ∀ i, i ∉ T → IntegralAmple π (A i)) :
      0 ≤ I.value (Fin.cons J A) := by
    have hr (j : Fin (r+1)) : RCartier (Fin.cons (α := fun _ => Divisor X) J A j) := by
      cases j using Fin.cases with
      | zero => exact hj
      | succ i =>
        by_cases hi : i ∈ T
        · exact (ha i hi).1
        exact realCartier (hb i hi).1
    induction T using Finset.induction_on generalizing A with
    | empty =>
      refine real_nonnegative (fun D => I.value (Fin.cons D A)) ?_ ?_ J hj ht hs
      · intro D H c hd hh
        simpa only [Fin.update_cons_zero] using I.linear _ 0 D H c hr hd hh
      · intro D hd z hz hz'
        exact integral_nonnegative hx hp hu hπ I A (fun i => hb i (by simp)) D hd hz hz'
    | @insert i T hi ih =>
      let g := fun B => I.value (Fin.cons J (Function.update A i B))
      have hg (B) (hB : IntegralAmple π B) : 0 ≤ g B := by
        have h1 (j) (hj : j ∈ T) : NefByPerturbation (Function.update A i B j) := by
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hji]
          exact ha j (Finset.mem_insert_of_mem hj)
        have h2 (j) (hj : j ∉ T) : IntegralAmple π (Function.update A i B j) := by
          by_cases h : j = i
          · subst j; simpa
          rw [Function.update_of_ne h]
          exact hb _ (by simp [h,hj])
        apply ih _ h1 h2
        intro j
        rw [Fin.cons_update]
        by_cases h : j = i.succ
        · subst j
          rw [Function.update_self]
          exact realCartier hB.1
        rw [Function.update_of_ne h]
        exact hr j
      have hl (D H : Divisor X) (c : ℝ) (hd : RCartier D) (hh : RCartier H) :
          g (D + c • H) = g D + c * g H := by
        unfold g
        rw [Fin.cons_update,Fin.cons_update,Fin.cons_update]
        exact I.linear _ _ _ _ _ hr hd hh
      simpa only [g,Function.update_eq_self] using perturbation hx hu hπ g hl hg _
        (ha i (Finset.mem_insert_self ..))
  exact aux Finset.univ E (fun i _ => he i) (by simp)

private def basePoint (k : Type u) [Field k] : Variety k where
  S := Spec (.of k)
  toSpec := 𝟙 _
  quasiProjective := IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩

theorem mixed_nonnegative (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
    (I : IntersectionForm X (r+1)) (A : Fin (r+1) → Divisor X)
    (ha : ∀ i, NefByPerturbation (A i)) (j : Fin (r+1))
    (J D : Divisor X) (hj : RCartier J) (hd : 0 ≤ D) (he : LinEq J D) :
    0 ≤ I.value (Function.update A j J) := by
  have hπ : ProjectiveOver (X := X) (U := basePoint k) X.toSpec := ⟨hp,Category.comp_id _⟩
  have hu : IsIso (basePoint k).toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨z,hz,hz'⟩ := he
  have hs (P : Prime X) : 0 ≤ (ord P z⁻¹ : ℝ) + J P := by
    rw [ord,Scheme.ord_inv,Int.cast_neg]
    have he' := hz' P
    rw [ord,Finsupp.sub_apply] at he'
    linarith only [he',show (0 : ℝ) ≤ D P from hd P]
  let σ := Equiv.swap 0 j
  let E (i : Fin r) := A (σ i.succ)
  have h : Function.update A j J ∘ σ = Fin.cons J E := by
    funext i
    cases i using Fin.cases with
    | zero => simp [σ]
    | succ i =>
      have h0 : σ i.succ ≠ j := by
        rw [← show σ 0 = j from Equiv.swap_apply_left _ _]
        exact σ.injective.ne (Fin.succ_ne_zero _)
      simp only [Function.comp_apply,Function.update_of_ne h0,Fin.cons_succ,E]
  rw [← I.symmetric _ σ,h]
  exact nef_nonnegative hx hp hu hπ I J hj (inv_ne_zero hz) hs E (fun i => ha _)

end BCHM.Bounded.Comparison
end
