module

public import BCHM.Session4.ConeSlice
public import BCHM.Session4.RealLength
import BCHM.Session2.Sections
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Rational support with two strict inequalities on the normalized cone.
The approximation and convexity arguments below adapt the private lemmas
of BCHM.Session4.Support. The ray is isolated by hypothesis and its curve
generator need not be rational. A common multiple works for both divisors.
The elementary linearity and denominator arguments from Session 4's
Support and ExRationalLC are localized here to keep this stage independent
of later log canonical approximations.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {D H M : Divisor X} {α β : CurveClass X}

theorem coneCombination [IsAlgClosed k] (hx : IsNormal X.S) {ι : Type*} (s : Finset ι)
    {A : ι → Divisor X} (hA : ∀ i, RCartier (A i)) (c : ι → ℝ) (hα : α ∈ Cone π) :
    α (∑ i ∈ s, c i • A i) = ∑ i ∈ s, c i * α (A i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz := coneSmul hx realZero 0 hα
    simpa using hz
  | @insert i s hi ih =>
    have ht := cone_linear hx (realSum s (fun j => c j • A j)
      (fun j => realSmul (hA j) _)) (hA i) (c i) hα
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm, ht, ih, add_comm]

private theorem rationalCartierSum {r : ℕ} (q : Fin r → ℚ)
    (A : Fin r → Divisor X) (hA : ∀ i, Cartier (A i)) :
    QCartier (∑ i, (q i : ℝ) • A i) := by
  let N := ∏ i, (q i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
  have hdiv (i : Fin r) : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hM (i : Fin r) : ∃ m : ℤ, (N : ℝ) * q i = m := by
    obtain ⟨n, hn⟩ := hdiv i
    have hnz : (((q i).den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    refine ⟨(n : ℤ) * (q i).num, ?_⟩
    rw [hn, Rat.cast_def]
    push_cast
    field_simp
  choose m hm using hM
  refine ⟨N, hN, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
  simp only [smul_smul, hm, Int.cast_smul_eq_zsmul]
  exact Comparison.cartierSum _ _ fun i => Comparison.cartierInt (hA i) (m i)

private theorem positiveCoeffs {r : ℕ} (A : Fin r → Divisor X)
    (T : Set (CurveClass X)) (ht : IsCompact T) (c : Fin r → ℝ)
    (hc : ∀ γ ∈ T, 0 < ∑ i, c i * γ (A i)) :
    ∃ q : Fin r → ℚ, ∀ γ ∈ T, 0 < ∑ i, (q i : ℝ) * γ (A i) := by
  let W := {p : (Fin r → ℝ) × CurveClass X | 0 < ∑ i, p.1 i * p.2 (A i)}
  have hw : IsOpen W := isOpen_lt continuous_const (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply (A i)).comp continuous_snd))
  obtain ⟨S, V, ho, _, hs, hv, hsub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := c)) ht hw (by
      rintro ⟨x, γ⟩ ⟨hx, hγ⟩
      change x = c at hx
      subst x
      exact hc γ hγ)
  have hd : DenseRange (Pi.map (fun _ : Fin r => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open ho ⟨c, hs rfl⟩
  exact ⟨q, fun γ hγ => hsub (a := (_, γ)) ⟨hq, hv hγ⟩⟩

private theorem rationalOn [IsAlgClosed k] (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hα : α ∈ slice π H)
    (hM : SupportsRay π M α) (C : Curve X) (hr : OnRay α C.cls) (hne : C.cls ≠ 0)
    (T : Set (CurveClass X)) (ht : IsCompact T) (hs : T ⊆ slice π H) (hn : α ∉ T) :
    ∃ L, QCartier L ∧ RCartier L ∧ α L = 0 ∧ ∀ γ ∈ T, 0 < γ L := by
  obtain ⟨r, c, A, hA, hD⟩ := hM.1.1
  obtain ⟨t, ht', he⟩ := hr
  have ht0 : 0 < t := lt_of_le_of_ne ht' fun hz => hne (by rw [he, ← hz, zero_smul])
  have coeff (B : Divisor X) (hb : Cartier B) : degree C B = t * α B := by
    simpa only [Curve.cls, ite_eq_left (realCartier hb), Pi.smul_apply, smul_eq_mul]
      using congrFun he B
  obtain ⟨m, hm⟩ := integralDegree hx C H ha.1
  have hm' : (m : ℝ) = t := by rw [← hm, coeff H ha.1, hα.2, mul_one]
  choose z hz using fun i => integralDegree hx C (A i) (hA i)
  let W (i : Fin r) := m • A i + (-z i) • H
  have hw (i) : Cartier (W i) :=
    Comparison.cartierAdd (Comparison.cartierInt (hA i) _) (Comparison.cartierInt ha.1 _)
  have formula (γ : CurveClass X) (hγ : γ ∈ slice π H) (i : Fin r) :
      γ (W i) = t * γ (A i) - t * α (A i) := by
    dsimp only [W]
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
      cone_linear hx (realSmul (realCartier (hA i)) _) (realCartier ha.1) _ hγ.1,
      coneSmul hx (realCartier (hA i)) _ hγ.1, hm', Int.cast_neg, ← hz i, coeff _ (hA i),
      hγ.2, mul_one, sub_eq_add_neg]
  have hz' := (hM.2 α hα.1).mpr ⟨1, zero_le_one, (one_smul _ _).symm⟩
  have hc (γ : CurveClass X) (hγ : γ ∈ T) : 0 < ∑ i, c i * γ (W i) := by
    have hγ' := hs hγ
    have hpos : 0 < γ M := by
      have nn := cone_nonneg hM.1.1 ((nefCurveCriterion π
        hπ hx _ hM.1.1).mp hM.1) hγ'.1
      refine lt_of_le_of_ne nn (fun h => ?_)
      obtain ⟨s, _, heq⟩ := (hM.2 _ hγ'.1).mp h.symm
      have hh := hγ'.2
      rw [heq, Pi.smul_apply, smul_eq_mul, hα.2, mul_one] at hh
      exact hn (by rwa [heq, hh, one_smul] at hγ)
    have hsum (β : CurveClass X) (hb : β ∈ Cone π) :
        β M = ∑ i, c i * β (A i) := by
      rw [hD, coneCombination hx _ (fun i => realCartier (hA i)) c hb]
    have eq : ∑ i, c i * γ (W i) = t * (γ M - α M) := by
      rw [hsum γ hγ'.1, hsum α hα.1, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [formula γ hγ' i]
      ring
    rw [eq, hz', sub_zero]
    exact mul_pos ht0 hpos
  obtain ⟨q, hq⟩ := positiveCoeffs W T ht c hc
  have hw' (i) := realCartier (hw i)
  refine ⟨_, rationalCartierSum q W hw, realSum _ _ (fun i => realSmul (hw' i) _), ?_, ?_⟩
  · rw [coneCombination hx _ hw' _ hα.1]
    simp [formula α hα]
  · intro γ hγ
    rw [coneCombination hx _ hw' _ (hs hγ).1]
    exact hq γ hγ

/-- Positivity on a compact set permits a common multiple beating a fixed
continuous linear functional. -/
private theorem raiseMultiple {L : Divisor X} (T : Set (CurveClass X)) (ht : IsCompact T)
    (hp : ∀ γ ∈ T, 0 < γ L) (D : Divisor X) :
    ∃ m : ℕ, 0 < m ∧ ∀ γ ∈ T, γ D < m * γ L := by
  have hc : ContinuousOn (fun γ : CurveClass X => γ D / γ L) T :=
    (continuous_apply D).continuousOn.div (continuous_apply L).continuousOn
      (fun γ hγ => (hp γ hγ).ne')
  obtain ⟨b, hb⟩ := (ht.image_of_continuousOn hc).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 b)
  refine ⟨m, Nat.cast_pos.mp ((le_max_left _ _).trans_lt hm), fun γ hγ => ?_⟩
  exact (div_lt_iff₀ (hp γ hγ)).mp ((hb ⟨γ, hγ, rfl⟩).trans_lt
    ((le_max_right _ _).trans_lt hm))

private theorem convexSupport (α : CurveClass X) (L A : Divisor X) :
    Convex ℝ {γ : CurveClass X | 0 < γ A ∧ 0 ≤ γ L ∧ (γ L = 0 → OnRay α γ)} := by
  have aux (a : ℝ) (ha : 0 ≤ a) (γ : CurveClass X) (h : γ L = 0 → OnRay α γ)
      (hz : a * γ L = 0) : OnRay α (a • γ) := by
    rcases mul_eq_zero.mp hz with rfl | he
    · exact ⟨0, le_rfl, by simp⟩
    exact onRayTrans (h he) ⟨a, ha, rfl⟩
  rintro x ⟨hx, hx', hxz⟩ y ⟨hy, hy', hyz⟩ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy'), fun hz => ?_⟩
  · rcases ha.eq_or_lt with h0 | hpos
    · rw [← h0, zero_add] at hab
      simpa [← h0, hab]
    exact add_pos_of_pos_of_nonneg (mul_pos hpos hx) (mul_nonneg hb hy.le)
  · obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')).mp hz
    obtain ⟨u, hu, he⟩ := aux a ha x hxz h₁
    obtain ⟨v, hv, hf⟩ := aux b hb y hyz h₂
    exact ⟨u+v, add_nonneg hu hv, by rw [he, hf, add_smul]⟩

private theorem supportOfSlice [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hd : RCartier D)
    {L : Divisor X} (hl : RCartier L) (hz : α L = 0)
    (h : ∀ γ ∈ closure ((slice π H).extremePoints ℝ), 0 < γ (L-D) ∧
      0 ≤ γ L ∧ (γ L = 0 → OnRay α γ)) :
    SupportsRay π L α ∧ Ample π (L-D) := by
  have aux (γ : CurveClass X) (hg : γ ∈ Cone π) (hne : γ ≠ 0) :
      0 < γ (L-D) ∧ 0 ≤ γ L ∧ (γ L = 0 → OnRay α γ) := by
    have hpos := (compactBase hx π hp H ha).2 γ hg hne
    have hnorm : (γ H)⁻¹ • γ ∈ slice π H :=
      ⟨cone_scale hg (inv_pos.mpr hpos).le, by simp [hpos.ne']⟩
    have hs := convexHull_min (t := {δ : CurveClass X | 0 < δ (L-D) ∧ 0 ≤ δ L ∧
      (δ L = 0 → OnRay α δ)}) (fun γ hg => h γ hg) (convexSupport α L (L-D))
      (sliceHull hp hx ha hnorm)
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hs
    exact ⟨pos_of_mul_pos_right hs.1 (inv_pos.mpr hpos).le,
      nonneg_of_mul_nonneg_right hs.2.1 (inv_pos.mpr hpos), fun he =>
        onRayTrans (hs.2.2 (by rw [he, mul_zero])) ⟨γ H, hpos.le,
          (smul_inv_smul₀ hpos.ne' γ).symm⟩⟩
  refine ⟨⟨(nefCurveCriterion π hp hx _ hl).mpr ?_, ?_⟩,
    (ampleConeCriterion π hp hx _ (realSub hl hd)).mpr fun γ hg hne => (aux _ hg hne).1⟩
  · intro C hv
    have hc : 0 ≤ C.cls L := by
      by_cases he : C.cls = 0
      · simp [he]
      exact (aux _ (curve_mem hv) he).2.1
    simpa [Curve.cls, hl] using hc
  · intro γ hg
    constructor
    · intro he
      by_cases hne : γ = 0
      · exact ⟨0, le_rfl, by rw [hne, zero_smul]⟩
      exact (aux _ hg hne).2.2 he
    · rintro ⟨u, _, rfl⟩
      simp [hz]


private theorem twoSupports [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hα : α ∈ slice π H) (hM : SupportsRay π M α)
    (C : Curve X) (hr : OnRay α C.cls) (hc : C.cls ≠ 0)
    (hiso : α ∉ closure ((slice π H).extremePoints ℝ \ {α}))
    {S : Divisor X} (hd : RCartier D) (hne : α D < 0) (hs : RCartier S) (hsn : α S < 0) :
    ∃ L, QCartier L ∧ SupportsRay π L α ∧ Ample π (L-D) ∧ Ample π (L-S) := by
  let T := closure ((slice π H).extremePoints ℝ \ {α})
  have hsub : T ⊆ slice π H := closure_minimal
    (Set.sdiff_subset.trans extremePoints_subset) (compactBase hx π hp H ha).1.isClosed
  have ht : IsCompact T := (compactBase hx π hp H ha).1.of_isClosed_subset isClosed_closure hsub
  obtain ⟨L, ⟨l, hl, hcart⟩, hL, hzero, hpos⟩ := rationalOn hp hx ha hα hM C hr hc T ht hsub hiso
  obtain ⟨a, hapos, hda⟩ := raiseMultiple T ht hpos D
  obtain ⟨b, _, hsb⟩ := raiseMultiple T ht hpos S
  let m := max a b
  have hm : 0 < m := hapos.trans_le (le_max_left _ _)
  have hr' : RCartier (m • L) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realSmul hL _
  have hl' : α (m • L) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, coneSmul hx hL _ hα.1, hzero, mul_zero]
  have aux (G : Divisor X) (hG : RCartier G) (hg : α G < 0) (i : ℕ) (hi : i ≤ m)
      (hb : ∀ γ ∈ T, γ G < i * γ L) :
      SupportsRay π (m • L) α ∧ Ample π (m • L - G) := by
    apply supportOfSlice hp hx ha hG hr' hl'
    intro γ hγ'
    have hγ : γ ∈ slice π H :=
      closure_minimal extremePoints_subset (compactBase hx π hp H ha).1.isClosed hγ'
    have hdiff : γ (m • L - G) = γ (m • L) - γ G := by
      simpa [sub_eq_add_neg] using cone_linear hx hr' hG (-1) hγ.1
    rw [hdiff, sub_pos]
    by_cases he : γ = α
    · subst γ
      rw [hl']
      exact ⟨hg, le_rfl, fun _ => ⟨1, zero_le_one, (one_smul _ _).symm⟩⟩
    have hT : γ ∈ T := by
      have hh : (slice π H).extremePoints ℝ ⊆ ((slice π H).extremePoints ℝ \ {α}) ∪ {α} :=
        fun x hx => if h : x = α then Or.inr h else Or.inl ⟨hx, h⟩
      exact (closure_minimal (hh.trans (Set.union_subset_union_left _ subset_closure))
        (isClosed_closure.union isClosed_singleton) hγ').resolve_right he
    rw [← Nat.cast_smul_eq_nsmul ℝ, coneSmul hx hL _ hγ.1]
    have hpos' := mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) (hpos γ hT)
    exact ⟨(hb γ hT).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (hpos γ hT).le),
      hpos'.le, fun he => (hpos'.ne' he).elim⟩
  obtain ⟨hn, haD⟩ := aux D hd hne a (le_max_left _ _) hda
  exact ⟨m • L, ⟨l, hl, by rw [smul_comm]; exact Comparison.cartierNat hcart _⟩, hn, haD,
    (aux S hs hsn b (le_max_right _ _) hsb).2⟩

/-- Rationalize a support at an isolated point of an ample slice, arranging two
ample differences simultaneously. -/
theorem supportsIsolated [IsAlgClosed k] (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hd : RCartier D) (hh : Ample π H) (C : Curve X) (hr : Ray π C)
    (hneg : degree C D < 0) {S : Divisor X}
    (hs : QCartier S) (hn : degree C S < 0)
    (hi : ∃ V : Set (CurveClass X), IsOpen V ∧ (degree C H)⁻¹ • C.cls ∈ V ∧
      ∀ β ∈ V, Extremal π β → β H = 1 → OnRay C.cls β) :
    ∃ L, QCartier L ∧ SupportsRay π L C.cls ∧ Ample π (L-D) ∧ Ample π (L-S) := by
  have hs' : RCartier S := by
    obtain ⟨m, hm, hmc⟩ := hs
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hmc
    simpa [inv_smul_smul₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'] using
      realSmul (realCartier hmc) (m : ℝ)⁻¹
  have hd' : C.cls D < 0 := by simpa [Curve.cls, hd] using hneg
  have hn' : C.cls S < 0 := by simpa [Curve.cls, hs'] using hn
  obtain ⟨A, ha⟩ := ampleForNegative hπ hx hd hr.2.1 hd'
  have hpos := (compactBase hx π hπ A ha).2 _ hr.2.1 hr.2.2.1
  have hH := (ampleConeCriterion π hπ hx H (ampleReal hh)).mp hh _ hr.2.1 hr.2.2.1
  let α := (C.cls A)⁻¹ • C.cls
  have he : Extremal π α := scaleExtremal hr.2 (inv_pos.mpr hpos)
  have hα : α ∈ slice π A := ⟨he.1, by simp [α, hpos.ne']⟩
  have hαD : α D < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hd'
  have hαS : α S < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hn'
  have hαH : 0 < α H := mul_pos (inv_pos.mpr hpos) hH
  obtain ⟨V, ho, hv, hu⟩ := hi
  let norm := fun γ : CurveClass X => (γ H)⁻¹ • γ
  have hf : ContinuousAt norm α :=
    ((continuous_apply H).continuousAt.inv₀ hαH.ne').smul continuousAt_id
  have hnorm : norm α ∈ V := by
    have heq : C.cls H = degree C H := by simp [Curve.cls, ampleReal hh]
    change (α H)⁻¹ • α ∈ V
    simp only [α, Pi.smul_apply, smul_eq_mul, mul_inv_rev, inv_inv, smul_smul,
      mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one, heq]
    exact hv
  obtain ⟨W, hw, hwo, hwa⟩ := mem_nhds_iff.mp (hf (ho.mem_nhds hnorm))
  have unique (γ : CurveClass X) (hwγ : γ ∈ W) (hg : Extremal π γ) (hgA : γ A = 1) :
      γ = α := by
    have hgH := (ampleConeCriterion π hπ hx H (ampleReal hh)).mp hh _ hg.1 hg.2.1
    obtain ⟨t, ht, ht'⟩ := hu (norm γ) (hw hwγ) (scaleExtremal hg (inv_pos.mpr hgH))
      (by simp [norm, hgH.ne'])
    have heq : γ = (γ H * t) • C.cls := by
      rw [mul_smul, ← ht', show norm γ = (γ H)⁻¹ • γ from rfl, smul_inv_smul₀ hgH.ne']
    have hv' : γ H * t = (C.cls A)⁻¹ := by
      have eq := congrFun heq A
      rw [hgA, Pi.smul_apply, smul_eq_mul] at eq
      calc
        γ H * t = (γ H * t) * C.cls A * (C.cls A)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        _ = (C.cls A)⁻¹ := by rw [← eq, one_mul]
    exact heq.trans (congrArg (· • C.cls) hv')
  have hcl := exposedApproximation π hπ hx A D ha hd α he hα.2 hαD
  obtain ⟨γ, hwγ, hg, hgA, _, M, hM⟩ := mem_closure_iff.mp hcl W hwo hwa
  have hM' : SupportsRay π M α := (unique γ hwγ hg hgA) ▸ hM
  have hiso : α ∉ closure ((slice π A).extremePoints ℝ \ {α}) := by
    intro h
    obtain ⟨β, hwb, hb, hne⟩ := mem_closure_iff.mp h W hwo hwa
    exact hne (unique _ hwb (extremeSlice hπ hx ha hb) hb.1.2)
  have hray : OnRay α C.cls := ⟨_, hpos.le, (smul_inv_smul₀ hpos.ne' _).symm⟩
  obtain ⟨L, hL, ⟨hnef, hz⟩, hD, hS⟩ :=
    twoSupports hπ hx ha hα hM' C hray hr.2.2.1 hiso hd hαD hs' hαS
  refine ⟨L, hL, ⟨hnef, fun γ hg => ?_⟩, hD, hS⟩
  rw [hz γ hg]
  exact ⟨onRayTrans ⟨_, (inv_pos.mpr hpos).le, rfl⟩, onRayTrans hray⟩

end BCHM.Graphs
end
end
