module

public import BCHM.Session4.ConeSlice
public import BCHM.Session4.RealLength
public import BCHM.Session4.ExRationalLC
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U : Variety k}
  {π : X.S ⟶ U.S} {D H M : Divisor X} {α β : CurveClass X}

theorem coneSum [IsAlgClosed k] (hx : IsNormal X.S) {ι : Type*} (s : Finset ι)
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
      rw [hD, coneSum hx _ (fun i => realCartier (hA i)) c hb]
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
  · rw [coneSum hx _ hw' _ hα.1]
    simp [formula α hα]
  · intro γ hγ
    rw [coneSum hx _ hw' _ (hs hγ).1]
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

/-- For a nef exposing form one only needs a uniform bound on the compact
part of a slice where the adjoint is nonnegative. -/
theorem scaleExposing [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (he : Extremal π α) (hn : α D < 0)
    (hs : SupportsRay π M α) :
    ∃ L, SupportsRay π L α ∧ Ample π (L-D) := by
  obtain ⟨H, ha⟩ := ampleForNegative hp hx hd he.1 hn
  have hcomp := (compactBase hx π hp H ha).1
  let T := slice π H ∩ {γ : CurveClass X | 0 ≤ γ D}
  have ht : IsCompact T := hcomp.inter_right (isClosed_le continuous_const (continuous_apply D))
  have hnon {γ} (hγ : γ ∈ Cone π) :=
    cone_nonneg hs.1.1 ((nefCurveCriterion π hp hx M hs.1.1).mp hs.1) hγ
  have hpos (γ : CurveClass X) (hg : γ ∈ T) : 0 < γ M := by
    refine lt_of_le_of_ne (hnon hg.1.1) (fun h0 => ?_)
    obtain ⟨r, hr, rfl⟩ := (hs.2 γ hg.1.1).mp h0.symm
    have hr' : 0 < r := by
      refine lt_of_le_of_ne hr fun h => ?_
      have hH := hg.1.2
      simp [← h] at hH
    exact (mul_neg_of_pos_of_neg hr' hn).not_ge hg.2
  obtain ⟨m, hm, hb⟩ := raiseMultiple T ht hpos D
  have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hz : α M = 0 := (hs.2 _ he.1).mpr ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
  refine ⟨(m : ℝ) • M, supportOfSlice hp hx ha hd (realSmul hs.1.1 _)
    (by rw [coneSmul hx hs.1.1 _ he.1, hz, mul_zero]) ?_⟩
  intro γ hg
  have hc : γ ∈ slice π H := closure_minimal extremePoints_subset hcomp.isClosed hg
  have heq : γ ((m : ℝ) • M - D) = γ ((m : ℝ) • M) - γ D := by
    simpa [sub_eq_add_neg] using cone_linear hx (realSmul hs.1.1 (m : ℝ)) hd (-1) hc.1
  rw [heq, coneSmul hx hs.1.1 _ hc.1, sub_pos]
  have hge := mul_nonneg hmp.le (hnon hc.1)
  refine ⟨?_, hge, fun he => (hs.2 γ hc.1).mp ((mul_eq_zero.mp he).resolve_left hmp.ne')⟩
  rcases lt_or_ge (γ D) 0 with h | h
  · exact h.trans_le hge
  exact hb γ ⟨hc, h⟩

private theorem supportNormalized [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (ha : AmpleCartier π H) (hd : RCartier D) (hα : α ∈ slice π H)
    (hne : α D < 0) (hM : SupportsRay π M α) (C : Curve X) (hr : OnRay α C.cls)
    (hc : C.cls ≠ 0) (hiso : α ∉ closure ((slice π H).extremePoints ℝ \ {α})) :
    ∃ L, QCartier L ∧ SupportsRay π L α ∧ Ample π (L-D) := by
  let T := closure ((slice π H).extremePoints ℝ \ {α})
  have hs : T ⊆ slice π H := closure_minimal
    (Set.sdiff_subset.trans extremePoints_subset) (compactBase hx π hp H ha).1.isClosed
  have ht : IsCompact T := (compactBase hx π hp H ha).1.of_isClosed_subset isClosed_closure hs
  obtain ⟨L, ⟨l, hl, hcart⟩, hL, hzero, hpos⟩ := rationalOn hp hx ha hα hM C hr hc T ht hs hiso
  obtain ⟨m, hm, hb⟩ := raiseMultiple T ht hpos D
  have hr' : RCartier (m • L) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact realSmul hL _
  have hl' : α (m • L) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, coneSmul hx hL _ hα.1, hzero, mul_zero]
  refine ⟨m • L, ⟨l, hl, by rw [smul_comm]; exact Comparison.cartierNat hcart _⟩,
    supportOfSlice hp hx ha hd hr' hl' ?_⟩
  intro γ hg
  have hγ : γ ∈ slice π H :=
    closure_minimal extremePoints_subset (compactBase hx π hp H ha).1.isClosed hg
  have hsub : γ (m • L - D) = γ (m • L) - γ D := by
    simpa [sub_eq_add_neg] using cone_linear hx hr' hd (-1) hγ.1
  rw [hsub, sub_pos]
  by_cases he : γ = α
  · subst γ
    rw [hl']
    exact ⟨hne, le_rfl, fun _ => ⟨1, zero_le_one, (one_smul _ _).symm⟩⟩
  have hT : γ ∈ T := by
    have hh : (slice π H).extremePoints ℝ ⊆ ((slice π H).extremePoints ℝ \ {α}) ∪ {α} :=
      fun x hx => if h : x = α then Or.inr h else Or.inl ⟨hx, h⟩
    exact (closure_minimal (hh.trans (Set.union_subset_union_left _ subset_closure))
      (isClosed_closure.union isClosed_singleton) hg).resolve_right he
  rw [← Nat.cast_smul_eq_nsmul ℝ, coneSmul hx hL _ hγ.1]
  have hpos' := mul_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) (hpos γ hT)
  exact ⟨hb γ hT, hpos'.le, fun he => (hpos'.ne' he).elim⟩

/-- Exposed approximation and discreteness isolate the given negative ray.
Correcting a Cartier frame by integral multiples of the polarization keeps
the rational approximation in the hyperplane perpendicular to that ray. -/
theorem supportFromLength [IsAlgClosed k] (hp : ProjectiveOver π) (hx : IsNormal X.S)
    (hd : RCartier D) (he : Extremal π α) (hn : α D < 0) (n : ℕ)
    (gen : ∀ β, Extremal π β → β D < 0 → RationalGenerator π D n β) :
    ∃ L, QCartier L ∧ SupportsRay π L α ∧ Ample π (L-D) := by
  obtain ⟨H, ha⟩ := ampleForNegative hp hx hd he.1 hn
  have hpos := (compactBase hx π hp H ha).2 α he.1 he.2.1
  let β := (α H)⁻¹ • α
  have he' : Extremal π β := scaleExtremal he (inv_pos.mpr hpos)
  have hβ : β ∈ slice π H := ⟨he'.1, by simp [β, hpos.ne']⟩
  have hn' : β D < 0 := mul_neg_of_pos_of_neg (inv_pos.mpr hpos) hn
  have hcl := exposedApproximation π hp hx H D ha hd _ he' hβ.2 hn'
  obtain ⟨_, _, _, M, hM⟩ := negativeLimit hp hx hd n H ha hcl hn'
    (fun γ hg hneg => ⟨hg.2.1, gen _ hg.1 hneg⟩)
  have hiso : β ∉ closure ((slice π H).extremePoints ℝ \ {β}) := by
    intro h
    have hh := negativeLimit hp hx hd n H ha h hn' (fun γ hg hneg =>
      ⟨hg.1.1.2, gen _ (extremeSlice hp hx ha hg.1) hneg⟩)
    exact hh.2 rfl
  obtain ⟨C, _, _, hr, hneg, _⟩ := gen _ he' hn'
  have hne : C.cls ≠ 0 := by
    intro h
    have hh := congrFun h D
    simp [Curve.cls, hd] at hh
    simp [hh] at hneg
  obtain ⟨L, hL, ⟨hnef, hz⟩, hA⟩ := supportNormalized hp hx ha hd hβ hn' hM C hr hne hiso
  refine ⟨L, hL, ⟨hnef, fun γ hg => ?_⟩, hA⟩
  rw [hz γ hg]
  exact ⟨onRayTrans ⟨_, (inv_pos.mpr hpos).le, rfl⟩,
    onRayTrans ⟨α H, hpos.le, (smul_inv_smul₀ hpos.ne' α).symm⟩⟩

end BCHM.Session4
end
end
