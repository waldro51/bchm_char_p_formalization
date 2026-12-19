module

public import BCHM.Session1.Linear
public import BCHM.Session5.MovAsymptotic
public import BCHM.Session5.MovVolume
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero

/-! On a nef class the section volume agrees with the top intersection.
We use the ample normalization, extending along finite-dimensional
coefficient spaces and then along the ample ray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.NV.MovingTop
open Session1
variable {k : Type u} [Field k] {X U : Variety k}
variable {n : ℕ} {I : IntersectionForm X n} {v : Divisor X → ℝ}

theorem expand (I : IntersectionForm X n) (F : Fin n → Divisor X)
    (hF : ∀ i, RCartier (F i)) (j : Fin n)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → Divisor X) (ha : ∀ i, RCartier (A i)) :
    I.value (Function.update F j (∑ i ∈ s, c i • A i)) =
      ∑ i ∈ s, c i * I.value (Function.update F j (A i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := I.linear F j 0 0 1 hF realZero realZero
    simp only [smul_zero,add_zero,one_mul] at h
    simp only [Finset.sum_empty]
    linarith
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (c i • A i),
      I.linear F j _ _ _ hF (realSum s _ (fun l => realSmul (ha l) _)) (ha i),
      ih,add_comm]

theorem scale (I : IntersectionForm X n) {D : Divisor X} (hd : RCartier D) (t : ℝ) :
    I.value (fun _ => t • D) = t^n * I.value (fun _ => D) := by
  let F (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then t • D else D
  have he (s : Finset (Fin n)) : I.value (F s) = t^s.card * I.value (fun _ => D) := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have hF (j) : RCartier (F s j) := by
        unfold F
        split
        · exact realSmul hd _
        exact hd
      have h₁ : Function.update (F s) i D = F s := by
        rw [show D = F s i from by simp [F,hi],Function.update_eq_self]
      have h₂ : Function.update (F s) i (t • D) = F (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [F]
        simp [F,hj]
      have h := expand I (F s) hF i ({()} : Finset Unit) (fun _ => t) (fun _ => D) (fun _ => hd)
      rw [Finset.sum_singleton,Finset.sum_singleton,h₁,h₂] at h
      rw [h,ih,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
  simpa [F] using he Finset.univ

theorem continuousTop (I : IntersectionForm X n)
    {r : ℕ} (A : Fin r → Divisor X) (ha : ∀ i, Cartier (A i)) :
    Continuous fun z : Fin r → ℝ => I.value (fun _ => ∑ i, z i • A i) := by
  let D (z : Fin r → ℝ) := ∑ i, z i • A i
  let F (s : Finset (Fin n)) (B : Fin n → Divisor X) (z : Fin r → ℝ) (i : Fin n) :=
    if i ∈ s then D z else B i
  have hh (s : Finset (Fin n)) (B : Fin n → Divisor X) (hB : ∀ i, RCartier (B i)) :
      Continuous fun z => I.value (F s B z) := by
    induction s using Finset.induction_on generalizing B with
    | empty => simpa [F] using (continuous_const (X := Fin r → ℝ) (y := I.value B))
    | @insert i s hi ih =>
      have hF (z j) : RCartier (F s B z j) := by
        unfold F
        split
        · exact ⟨r,z,A,ha,rfl⟩
        exact hB _
      have h₁ (z) : Function.update (F s B z) i (D z) = F (insert i s) B z := by
        funext j
        by_cases hj : j = i
        · subst j; simp [F]
        simp [F,hj]
      have h₂ (z l) : Function.update (F s B z) i (A l) =
          F s (Function.update B i (A l)) z := by
        funext j
        by_cases hj : j = i
        · subst j; simp [F,hi]
        simp [F,hj]
      have h (z) : I.value (F (insert i s) B z) =
          ∑ l, z l * I.value (F s (Function.update B i (A l)) z) := by
        rw [← h₁]
        simp_rw [← h₂]
        exact expand I _ (hF z) i Finset.univ z A (fun l => realCartier (ha l))
      simp_rw [h]
      refine continuous_finsetSum _ fun l _ => (continuous_apply l).mul (ih _ ?_)
      intro j
      by_cases hj : j = i
      · subst j; simpa using realCartier (ha l)
      rw [Function.update_of_ne hj]
      exact hB _
  simpa [F,D] using hh Finset.univ (fun _ => 0) (fun _ => realZero)

theorem ampleTop (I : IntersectionForm X n) (hv : IsVolume X n v)
    {D : Divisor X} (h : AbsAmple D) : v D = I.value (fun _ => D) := by
  obtain ⟨U,π,hi,hp,r,c,A,ha,rfl⟩ := h
  let F := fun z : Fin (r+1) → ℝ => ∑ i, z i • A i
  have hc (i) : Cartier (A i) := (ha i).2.1
  have h₁ := hv.2.2 _ A hc
  have h₂ := continuousTop I A hc
  by_contra hn
  have he : ∀ᶠ z in 𝓝 c, v (F z) ≠ I.value (fun _ => F z) :=
    (isOpen_ne_fun h₁ h₂).mem_nhds hn
  have hp' : ∀ᶠ z in 𝓝 c, ∀ i, 0 < z i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (ha i).1)
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (he.and hp')
  choose q hq hq' using fun i => exists_rat_btwn (show c i < c i + ε by linarith)
  let z := fun i => (q i : ℝ)
  have hz : z ∈ Metric.ball c ε := by
    rw [Metric.mem_ball,dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq,abs_lt]
    unfold z
    constructor <;> linarith [hq i,hq' i]
  obtain ⟨hne,hpos⟩ := hh hz
  obtain ⟨N,l,hN,hl⟩ := rationalRealMultiple z (fun i => ⟨q i,rfl⟩)
  have hmult : Cartier (N • F z) := by
    have e : N • F z = ∑ i, l i • A i := by
      unfold F
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hl,Int.cast_smul_eq_zsmul]
    rw [e]
    exact Comparison.cartierSum _ _ fun i => Comparison.cartierInt (hc i) _
  have ham : AbsAmple (N • F z) := by
    refine ⟨U,π,hi,hp,r,fun i => N*z i,A,fun i => ⟨mul_pos (Nat.cast_pos.mpr hN)
      (hpos i),(ha i).2⟩,?_⟩
    simp only [F,← Nat.cast_smul_eq_nsmul ℝ,Finset.smul_sum,smul_smul]
  have eq := tendsto_nhds_unique (hv.1 _ hmult) (I.normalized _ hmult ham)
  have hF : RCartier (F z) := ⟨_,z,A,hc,rfl⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ,hv.2.1 _ hF _ (Nat.cast_nonneg _),scale I hF] at eq
  exact hne (mul_left_cancel₀ (by positivity : (N : ℝ)^n ≠ 0) eq)


theorem topAlong (I : IntersectionForm X n) {M A : Divisor X}
    (hm : RCartier M) (ha : RCartier A) :
    Continuous fun t : ℝ => I.value (fun _ => M + t • A) := by
  obtain ⟨m,c,D,hD,rfl⟩ := hm
  obtain ⟨l,d,E,hE,rfl⟩ := ha
  let F := Fin.append D E
  have hf (i) : Cartier (F i) := by cases i using Fin.addCases <;> simp [F,hD,hE]
  let e (t : ℝ) := Fin.append c (fun i => t*d i)
  have he : Continuous e := by
    apply continuous_pi
    intro i
    cases i using Fin.addCases with
    | left i => simpa [e] using (continuous_const (X := ℝ) (y := c i))
    | right i => simpa [e] using (continuous_id.mul_const (d i))
  apply ((continuousTop I F hf).comp he).congr
  intro t
  simp only [Function.comp_apply,F,e,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Finset.smul_sum,smul_smul]

theorem nefTop [IsAlgClosed k] (hx : IsNormal X.S)
    (I : IntersectionForm X n) (hv : IsVolume X n v)
    {D H : Divisor X} (h : AbsNef D) (ha : AbsAmple H) :
    v D = I.value (fun _ => D) := by
  obtain ⟨U,π,hi,hp,hH⟩ := ha
  have hn := (nefCurveCriterion π hp hx _ h.1).mpr fun C _ => h.2 C
  have h₁ := volumeAlong hv h.1 (ampleReal hH)
  have h₂ := topAlong I h.1 (ampleReal hH)
  by_contra hh
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), v (D+t • H) ≠ I.value (fun _ => D+t • H) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun h₁ h₂).mem_nhds (by simpa using hh))
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hne,ht⟩ := (he.and ht).exists
  exact hne (ampleTop I hv ⟨U,π,hi,hp,hn.2 H hH t ht⟩)

end BCHM.NV.MovingTop
end

/-! Comparing top self-intersections using effectivity in a numerical class. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingTop
open Session1
variable {k : Type u} [Field k] {X : Variety k} {n : ℕ}
variable [alg : IsAlgClosed k] (hx : IsNormal X.S) (hp : IsHProjective X.toSpec)
include alg hx hp

theorem monoTop (I : IntersectionForm X n) (A B : Fin n → Divisor X)
    (ha : ∀ i, AbsNef (A i)) (hb : ∀ i, AbsNef (B i)) (hd : ∀ i, AbsNef (B i-A i)) :
    I.value A ≤ I.value B := by
  let F (s : Finset (Fin n)) i := if i ∈ s then B i else A i
  have hn (s : Finset (Fin n)) (i) : AbsNef (F s i) := by
    unfold F
    split
    · exact hb _
    exact ha _
  have h (s : Finset (Fin n)) : I.value A ≤ I.value (F s) := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have h₁ : Function.update (F s) i (A i) = F s := by
        rw [show A i = F s i from by simp [F,hi], Function.update_eq_self]
      have h₂ : Function.update (F s) i (A i + (1:ℝ) • (B i - A i)) = F (insert i s) := by
        funext j
        by_cases e : j = i
        · subst j
          simp [F]
        simp [F,e]
      have h₃ : 0 ≤ I.value (Function.update (F s) i (B i - A i)) := by
        apply mixedNef hx hp
        intro j
        by_cases e : j = i
        · simpa [e] using hd i
        simpa only [Function.update_of_ne e] using hn s j
      have hlin := I.linear (F s) i (A i) (B i - A i) 1
        (fun j => (hn s j).1) (ha i).1 (hd i).1
      rw [h₁,h₂,one_mul] at hlin
      rw [hlin]
      exact ih.trans (le_add_of_nonneg_right h₃)
  simpa [F] using h Finset.univ

omit alg in
theorem ampleWitness : ∃ H : Divisor X, AbsAmple H := by
  let U : Variety k := ⟨Spec (.of k),𝟙 _,IsHProjective.isHQuasiProjective
    ⟨0,(projectiveSpaceOver.zeroIsoBase _).inv,inferInstance,
      projectiveSpaceOver.zeroIsoBase_inv_comp_over _⟩⟩
  let π : X.S ⟶ U.S := X.toSpec
  have hi : IsIso U.toSpec := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))
  have hπ : ProjectiveOver π := ⟨hp,Category.comp_id _⟩
  obtain ⟨A,ha,-⟩ := effectiveAmple hx hπ
  exact ⟨A,U,π,hi,hπ,ampleOfCartier ha⟩

theorem effectiveTop (I : IntersectionForm X (n+1))
    {D E F : Divisor X} (hd : AbsNef D) (he : AbsNef E)
    (hf : 0 ≤ F) (hr : RCartier F)
    (h : ∀ C : Curve X, degree C D + degree C F = degree C E) :
    I.value (fun _ => D) ≤ I.value (fun _ => E) := by
  have h₁ (C : Curve X) : degree C (D + F) = degree C E := by
    simpa only [one_smul,one_mul,h C] using linearDegree hx C D F 1 hd.1 hr
  have hm : AbsNef (D + F) := ⟨realAdd hd.1 hr,fun C => (he.2 C).trans_eq (h₁ C).symm⟩
  have h₂ : AbsNef (E - (D + F)) := by
    refine ⟨realSub he.1 hm.1,fun C => ?_⟩
    rw [sub_eq_add_neg,← neg_one_smul ℝ (D+F),linearDegree hx C _ _ _ he.1 hm.1,h₁]
    linarith
  obtain ⟨H,hH⟩ := ampleWitness hx hp
  have hv := Growth.volumeSpec (Nat.succ_pos n) hx hp I.dimension
  refine le_trans ?_ (monoTop hx hp I _ _ (fun _ => hm) (fun _ => he) (fun _ => h₂))
  rw [← nefTop hx I hv hd hH,← nefTop hx I hv hm hH]
  exact mul_le_mul_of_nonneg_left (Growth.mono hx hp I.dimension
    (le_add_of_nonneg_right hf)) (Nat.cast_nonneg _)

omit alg hx hp in
theorem mixedScale (I : IntersectionForm X (n+1)) {D H : Divisor X}
    (hd : RCartier D) (hh : RCartier H) (δ : ℝ) :
    I.value (Fin.cons D (fun _ => δ • H)) =
      δ^n * I.value (Fin.cons D (fun _ => H)) := by
  let A : Fin (n+1) → Divisor X := Fin.cons D (fun _ => H)
  let F (s : Finset (Fin (n+1))) (i) := if i ∈ s then δ • A i else A i
  have ha (i) : RCartier (A i) := by
    cases i using Fin.cases with
    | zero => exact hd
    | succ i => exact hh
  have he (s : Finset (Fin (n+1))) : I.value (F s) = δ^s.card * I.value A := by
    induction s using Finset.induction_on with
    | empty => simp [F]
    | @insert i s hi ih =>
      have hF (j) : RCartier (F s j) := by
        unfold F
        split
        · exact realSmul (ha _) _
        exact ha _
      have h₁ : Function.update (F s) i (A i) = F s := by
        rw [show A i = F s i from by simp [F,hi],Function.update_eq_self]
      have h₂ : Function.update (F s) i (δ • A i) = F (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [F]
        simp [F,hj]
      have h := expand I (F s) hF i ({()} : Finset Unit) (fun _ => δ) (fun _ => A i) (fun _ => ha i)
      rw [Finset.sum_singleton,Finset.sum_singleton,h₁,h₂] at h
      rw [h,ih,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
  let s := (Finset.univ : Finset (Fin (n+1))).erase 0
  have hcard : s.card = n := by simp [s]
  have hf : F s = Fin.cons D (fun _ => δ • H) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [F,s,A]
    | succ i => simp [F,s,A]
  rw [← hf,he,hcard]

theorem mixedLower (I : IntersectionForm X (n+1))
    {D E F H : Divisor X} {δ : ℝ} (hδ : 0 < δ)
    (hd : AbsNef D) (he : AbsNef E) (hh : AbsNef H)
    (hf : 0 ≤ F) (hr : RCartier F)
    (h : ∀ C : Curve X, degree C (D + δ • H) + degree C F = degree C E) :
    δ^n * I.value (Fin.cons D (fun _ => H)) ≤ I.value (fun _ => E) := by
  have hδH : AbsNef (δ • H) := by
    refine ⟨realSmul hh.1 δ,fun C => ?_⟩
    rw [degree_smul hx C hh.1]
    exact mul_nonneg hδ.le (hh.2 C)
  have hm : AbsNef (D + δ • H) := by
    refine ⟨realAdd hd.1 hδH.1,fun C => ?_⟩
    rw [linearDegree hx C D H _ hd.1 hh.1]
    exact add_nonneg (hd.2 C) (mul_nonneg hδ.le (hh.2 C))
  rw [← mixedScale I hd.1 hh.1 δ]
  refine le_trans ?_ (effectiveTop hx hp I hm he hf hr h)
  refine monoTop hx hp I _ _ ?_ (fun _ => hm) ?_
  · intro i
    cases i using Fin.cases with
    | zero => exact hd
    | succ i => exact hδH
  intro i
  cases i using Fin.cases with
  | zero => simpa using hδH
  | succ i => simpa using hd

end BCHM.NV.MovingTop
end
