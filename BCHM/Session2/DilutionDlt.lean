module

public import BCHM.Divisors
public import BCHM.Session1.Linear
import BCHM.Session3.GStepsSupport
import BCHM.Session5.Relative
import BCHM.Session5.Principal
import BCHM.Session5.GlobalFrames
import BCHM.Session5.DesGenerated
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import BCHM.Session1.FrameRelations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dlt interpolation and avoidance
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Dilution
variable {k : Type u} [Field k] {X W : Variety k}

/-- All strata are among components of finitely many intersections. -/
theorem stratumPoints (B : Divisor X) :
    ∃ S : Finset X.S, ∀ Z, Stratum B Z → ∃ x ∈ S, x ∈ Z := by
  have := X.compact
  have : AlgebraicGeometry.IsNoetherian X.S := ⟨⟩
  let I (J : Finset (Prime X)) : Set X.S := ⋂ P ∈ J, P.locus
  have hcl (J) : IsClosed (I J) := isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_closure
  have sob (J) : QuasiSober (I J) := (hcl J).isClosedEmbedding_subtypeVal.quasiSober
  let F (J : Finset (Prime X)) :=
    Set.range (fun C : irreducibleComponents (I J) => (genericPoints.ofComponent C).val.val)
  have hf (J) : (F J).Finite := by
    have : Finite (irreducibleComponents (I J)) :=
      NoetherianSpace.finite_irreducibleComponents.to_subtype
    exact Set.finite_range _
  let S := B.support.powerset.finite_toSet.biUnion (fun J _ => hf J)
  refine ⟨S.toFinset, ?_⟩
  rintro Z ⟨J, _, hu, hz, hc, hmax⟩
  have hJ : J ⊆ B.support := fun P hp => Finsupp.mem_support_iff.mpr
    ((hu P hp).trans_ne one_ne_zero)
  have hZI : Z ⊆ I J := fun z h => Set.mem_iInter₂.mpr fun P hp => hc P hp h
  let w : I J := ⟨hz.genericPoint, closure_minimal hZI (hcl J)
    hz.isGenericPoint_genericPoint_closure.mem⟩
  let C : irreducibleComponents (I J) :=
    ⟨irreducibleComponent w, irreducibleComponent_mem_irreducibleComponents w⟩
  let t := (genericPoints.ofComponent C).val
  have ht : t ⤳ w := (genericPoints.isGenericPoint_ofComponent C).specializes
    mem_irreducibleComponent
  have hsub : Z ⊆ closure ({t.val} : Set X.S) := by
    refine subset_closure.trans ?_
    rw [← hz.genericPoint_closure_eq]
    exact closure_minimal (Set.singleton_subset_iff.mpr
      ((ht.map continuous_subtypeVal).mem_closure)) isClosed_closure
  refine ⟨t.val, S.mem_toFinset.mpr (Set.mem_iUnion₂.mpr
    ⟨J, Finset.mem_powerset.mpr hJ, C, rfl⟩), ?_⟩
  exact hmax _ isIrreducible_singleton.closure
    (fun P hp => closure_minimal (Set.singleton_subset_iff.mpr
      (Set.mem_iInter₂.mp t.property P hp)) isClosed_closure) hsub
    (subset_closure (Set.mem_singleton _))

private theorem sncOfNonzero {D H : Divisor X} {x : X.S}
    (h : SNCAt D x) (he : ∀ P, H P ≠ 0 → x ∈ P.locus → D P ≠ 0) :
    SNCAt H x := by
  obtain ⟨hr, n, t, hd, ht, j, hj, heq⟩ := h
  let e : {P : Prime X // H P ≠ 0 ∧ x ∈ P.locus} →
      {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} :=
    fun P => ⟨_, he _ P.property.1 P.property.2, P.property.2⟩
  exact ⟨hr, n, t, hd, ht, j ∘ e, hj.comp (fun _ _ h => Subtype.ext
    (congrArg (fun z : {P : Prime X // D P ≠ 0 ∧ x ∈ P.locus} => z.val) h)), fun P => heq (e P)⟩

private theorem outsideOfZero {a : Modification W X} (hx : IsNormal X.S) (hw : IsNormal W.S)
    {H : Divisor X} (hr : RCartier H) (hq : QCartier H) (he : 0 ≤ H) (E : Prime W)
    (hz : PullbackCoeff a H E 0) : a.f E.val ∉ support H := by
  obtain ⟨G, hp, _, _⟩ := pullbackExists hx hw a H hr
  intro h
  have hG : E.val ∈ support G := by rw [Graphs.pull_support_eq hx hw hq he hp]; exact h
  obtain ⟨P, hP, hEP⟩ := Set.mem_iUnion₂.mp hG
  have heq : P = E := by
    have hle := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hEP)
    by_contra hne
    have hlt := lt_of_le_not_ge hle (fun hge => hne (Subtype.ext
      ((Scheme.le_iff_specializes.mp hle).antisymm (Scheme.le_iff_specializes.mp hge)).eq))
    have := Order.coheight_add_one_le hlt
    rw [P.property, E.property] at this
    norm_num at this
  exact Finsupp.mem_support_iff.mp hP (heq.symm ▸ (hp E).unique hz hx)

/-- Strict convex interpolation preserves the floor. For a rational Cartier
increment every old lc centre surviving interpolation misses the increment.
For a dlt upper endpoint we can instead work on its own SNC open. -/
theorem interpolate [IsAlgClosed k] (K B H : Divisor X) (h : Dlt K B)
    (he : 0 ≤ H) (hr : RCartier H) (h1 : LC K (B+H)) (hc : QCartier H ∨ Dlt K (B+H))
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1) :
    Dlt K (B+s • H) ∧
    (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
      LogDiscrepancy a K (B+s • H) E 0 → LogDiscrepancy a K B E 0) ∧
    (∀ P, (B+s • H) P = 1 ↔ B P = 1) := by
  by_cases hs0 : s = 0
  · subst s
    simpa using h
  have hx := h.1.2.1.1
  have hK := h.1.2.1.2.1
  have hsub : SubPair K (B+s • H) :=
    ⟨hx, hK, by rw [← add_assoc]; exact Session1.realAdd h.1.2.1.2.2 (Session1.realSmul hr s)⟩
  have hcalc (T : Variety k) (ht : IsNormal T.S) (a : Modification T X) (E : Prime T) :
      ∃ d, LogDiscrepancy a K (B+s • H) E d ∧ 0 ≤ d ∧
        (LogDiscrepancy a K (B+s • H) E 0 →
          LogDiscrepancy a K B E 0 ∧ PullbackCoeff a H E 0 ∧ LogDiscrepancy a K (B+H) E 0) := by
    obtain ⟨d, ⟨L, hl, hp, hd⟩, hd0⟩ := h1.2.2 T ht a E
    obtain ⟨v, hv, _⟩ := pullbackCoeffUnique hx ht a E H hr
    have hnn := hv.nonneg hx he
    have hbase : PullbackCoeff a (K+B) E (1 + L E - d - v) := by
      have hd' := hd.add_smul hv (-1)
      rw [← add_assoc, neg_one_smul, ← sub_eq_add_neg, add_sub_cancel_right, neg_one_mul,
        ← sub_eq_add_neg] at hd'
      exact hd'
    have hu := hbase.add_smul hv s
    rw [add_assoc, show 1 + L E - d - v + s * v = 1 + L E - (d + (1-s)*v) by ring] at hu
    refine ⟨_, ⟨L, hl, hp, hu⟩, add_nonneg hd0 (mul_nonneg (sub_nonneg.mpr hs1.le) hnn), ?_⟩
    rintro ⟨N, hn, hp', hn'⟩
    have heq := (canonicalLift a hx ht K hK).unique ⟨hn, hp'⟩ ⟨hl, hp⟩
    rw [heq, sub_zero] at hn'
    have heq' := hu.unique hn' hx
    have hz : d + (1-s)*v = 0 := by linarith
    have hv0 : v = 0 := by
      by_contra hne
      have := mul_pos (sub_pos.mpr hs1) (lt_of_le_of_ne hnn (Ne.symm hne))
      linarith
    have hd' : d = 0 := by rwa [hv0, mul_zero, add_zero] at hz
    subst v
    subst d
    exact ⟨⟨L, hl, hp, by simpa using hbase⟩, hv, L, hl, hp, hd⟩
  have htotal : LC K (B+s • H) := by
    refine ⟨add_nonneg h.1.1 (smul_nonneg hs he), hsub, fun T ht a E => ?_⟩
    obtain ⟨d, hd, hn, _⟩ := hcalc T ht a E
    exact ⟨d, hd, hn⟩
  have hzero (T : Variety k) (ht : IsNormal T.S) (a : Modification T X) (E : Prime T)
      (hE : LogDiscrepancy a K (B+s • H) E 0) := (hcalc T ht a E).choose_spec.2.2 hE
  refine ⟨⟨htotal, ?_⟩, fun T ht a E hE => (hzero T ht a E hE).1, fun P => ?_⟩
  · rcases hc with hq | ⟨_, V, hV, hcenter⟩
    · obtain ⟨V, hV, hcenter⟩ := h.2
      let U : X.S.Opens := ⟨(support H)ᶜ, (Graphs.support_closed H).isOpen_compl⟩
      refine ⟨V ⊓ U, fun x hx => sncOfNonzero (hV x hx.1) ?_, fun T ht a E hE => ?_⟩
      · intro P hn hP hb
        have hz : H P = 0 := Finsupp.notMem_support_iff.mp
          (fun hp => hx.2 (Set.mem_iUnion₂.mpr ⟨P, hp, hP⟩))
        exact hn (by simp [hb, hz])
      · obtain ⟨h0, hv, _⟩ := hzero T ht a E hE
        exact ⟨hcenter T ht a E h0, outsideOfZero hx ht hr hq he E hv⟩
    · refine ⟨V, fun x hx => sncOfNonzero (hV x hx) ?_, fun T ht a E hE =>
        hcenter T ht a E (hzero T ht a E hE).2.2⟩
      intro P hn hP hp
      rw [Finsupp.add_apply] at hp
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hn
      rcases (add_eq_zero_iff_of_nonneg (h.1.1 P) (he P)).mp hp with ⟨hB, hH⟩
      exact hn (by rw [hB, hH, mul_zero, add_zero])
  · have hb := h1.2.bound P
    rw [Finsupp.add_apply] at hb
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hH : 0 ≤ H P := he P
    constructor
    · intro hp
      have h0 : H P = 0 := by
        by_contra hne
        have hpos := mul_pos (sub_pos.mpr hs1) (lt_of_le_of_ne hH (Ne.symm hne))
        linarith
      rwa [h0, mul_zero, add_zero] at hp
    · intro hp
      have h0 : H P = 0 := by linarith
      rw [hp, h0, mul_zero, add_zero]

/-- The pointwise incidence bound permits discarding every member through a
prescribed finite set. Nonnegativity preserves the total order estimate. -/
theorem thinMembers (S : Finset X.S) (N d : ℕ)
    (D : Fin (N+S.card*d) → Divisor X)
    (hd : ∀ j, 0 ≤ D j)
    (hi : ∀ x : X.S, ((Finset.univ : Finset (Fin (N+S.card*d))).filter
      fun j => x ∈ support (D j)).card ≤ d) :
    ∃ u : Fin N → Fin (N+S.card*d), (∑ j, D (u j)) ≤ (∑ i, D i) ∧
      ∀ (t : ℝ) (x : X.S), x ∈ S → x ∉ support (t • ∑ j, D (u j)) := by
  let F (x : X.S) := (Finset.univ : Finset (Fin (N+S.card*d))).filter
    fun j => x ∈ support (D j)
  let B := S.biUnion F
  have hb : B.card ≤ S.card*d := by
    refine (Finset.card_biUnion_le).trans ?_
    simpa using (Finset.sum_le_sum (s := S) (f := fun x => (F x).card)
      (g := fun _ => d) (fun x _ => hi x))
  have hc : N ≤ Bᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let e := Bᶜ.equivFin
  let u (i : Fin N) := (e.symm (Fin.castLE hc i)).val
  have hu : Function.Injective u :=
    Subtype.val_injective.comp (e.symm.injective.comp (Fin.castLE_injective hc))
  refine ⟨u, ?_, ?_⟩
  · rw [← Finset.sum_image hu.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hd i)
  intro t x hx h
  obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp h
  have hz (j : Fin N) : D (u j) P = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hp
    have hmem : u j ∈ B := Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨P, hp, hxP⟩⟩⟩
    exact Finset.mem_compl.mp (e.symm (Fin.castLE hc j)).property hmem
  exact Finsupp.mem_support_iff.mp hP (by
    rw [Finsupp.smul_apply, Finset.sum_apply']
    simp [hz])


private theorem scaleRational {D : Divisor X} (h : RationalDiv D) {r : ℝ}
    (hr : ∃ q : ℚ, r = q) : RationalDiv (r • D) := by
  obtain ⟨q, rfl⟩ := hr
  intro P
  obtain ⟨s, hs⟩ := h P
  exact ⟨q*s, by rw [Finsupp.smul_apply, smul_eq_mul, hs, Rat.cast_mul]⟩

variable {U : Variety k} {π : X.S ⟶ U.S} {K : Divisor X}

/-- Take a sufficiently large rational class first, then scale down strictly.
This produces a dlt endpoint for one real weight. -/
private theorem oneDlt [IsAlgClosed k] (S : Finset X.S) (T : ℝ) (ht : 0 < T)
    (A : Divisor X) (ha : Generated π A) (B : Divisor X) (hb : Dlt K B)
    (w : ℝ) (hw : 0 ≤ w)
    (h : ∀ n : ℕ, 0 < n → ∃ J : Divisor X,
      0 ≤ J ∧ RCartier J ∧ QCartier J ∧ RationalDiv J ∧ RelLinEq π J ((n : ℝ) • A) ∧
      LC K (B+J) ∧ ∀ x ∈ S, x ∉ support J) :
    ∃ G : Divisor X, 0 ≤ G ∧ RCartier G ∧ RelLinEq π G (w • A) ∧ Dlt K (B+T • G) ∧
      (∀ x ∈ S, x ∉ support G) ∧ ((∃ q : ℚ, w = q) → RationalDiv G) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (T*w)
  have hn0 := lt_of_le_of_lt (mul_nonneg ht.le hw) hn
  obtain ⟨J, hj, hr, hq, hjq, hl, h1, ha⟩ := h n (by exact_mod_cast hn0)
  let d := w / n
  have hd : 0 ≤ d := div_nonneg hw hn0.le
  have hlt : T*d < 1 := by
    rw [show T*d = T*w/n from (mul_div_assoc T w _).symm, div_lt_one hn0]
    exact hn
  refine ⟨d • J, smul_nonneg hd hj, Session1.realSmul hr _, ?_, ?_, ?_, ?_⟩
  · simpa only [smul_smul, show d * (n : ℝ) = w from div_mul_cancel₀ _ hn0.ne'] using hl.smul d
  · rw [smul_smul]
    exact (interpolate K B J hb hj hr h1 (.inl hq) _ (mul_nonneg ht.le hd) hlt).1
  · intro x hx hm
    obtain ⟨P, hp, hP⟩ := Set.mem_iUnion₂.mp hm
    exact ha x hx (Set.mem_iUnion₂.mpr ⟨P, Finsupp.mem_support_iff.mpr fun hz =>
      (Finsupp.mem_support_iff.mp hp) (by simp [hz]), hP⟩)
  · rintro ⟨q, he⟩
    exact scaleRational hjq ⟨q / n, by simp [d, he]⟩

theorem dltEndpoint [IsAlgClosed k] (S : Finset X.S) (T : ℝ) (ht : 0 < T)
    (B D : Divisor X) (hb : Dlt K B) (hd : Semiample π D)
    (h : ∀ A : Divisor X, Generated π A → ∀ C : Divisor X, Dlt K C →
      ∀ n : ℕ, 0 < n → ∃ J : Divisor X,
        0 ≤ J ∧ RCartier J ∧ QCartier J ∧ RationalDiv J ∧ RelLinEq π J ((n : ℝ) • A) ∧
        LC K (C+J) ∧ ∀ x ∈ S, x ∉ support J) :
    ∃ G : Divisor X, 0 ≤ G ∧ RCartier G ∧ RelLinEq π G D ∧ Dlt K (B+T • G) ∧
      (∀ x ∈ S, x ∉ support G) ∧ (SemiampleQ π D → RationalDiv G) := by
  by_cases hq : SemiampleQ π D
  · obtain ⟨m, hm, ha⟩ := hq
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨G, he, hr, hl, hg, hs, hq⟩ :=
      oneDlt S T ht _ ha B hb (m : ℝ)⁻¹ (inv_nonneg.mpr hm'.le) (h _ ha B hb)
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm'.ne'] at hl
    exact ⟨G, he, hr, hl, hg, hs, fun _ => hq ⟨(m : ℚ)⁻¹, by simp⟩⟩
  obtain ⟨n, r, A, ha, e⟩ := NV.generatedPresentation hb.1.2.1.1 hd
  have aux (s : Finset (Fin n)) :
      ∃ G : Divisor X, 0 ≤ G ∧ RCartier G ∧ RelLinEq π G (∑ i ∈ s, r i • A i) ∧
        Dlt K (B+T • G) ∧ ∀ x ∈ S, x ∉ support G := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0, le_rfl, Session1.realZero, by simpa using RelLinEq.refl π 0,
        by simpa using hb, fun _ _ => by simp [support]⟩
    | @insert i s hi ih =>
      obtain ⟨G, he, hr, hl, hg, hs⟩ := ih
      obtain ⟨F, he', hr', hl', hg', hs', _⟩ :=
        oneDlt S T ht (A i) (ha i).2 _ hg (r i) (ha i).1 (h _ (ha i).2 _ hg)
      refine ⟨F+G, add_nonneg he' he, Session1.realAdd hr' hr, ?_, ?_, ?_⟩
      · rw [Finset.sum_insert hi]
        exact hl'.add hl
      · rw [smul_add, add_comm (T • F), ← add_assoc]
        exact hg'
      · intro x hx hm
        obtain ⟨P, hp, hP⟩ := Set.mem_iUnion₂.mp hm
        have hf : F P = 0 := Finsupp.notMem_support_iff.mp
          (fun h => hs' x hx (Set.mem_iUnion₂.mpr ⟨P, h, hP⟩))
        have hg : G P = 0 := Finsupp.notMem_support_iff.mp
          (fun h => hs x hx (Set.mem_iUnion₂.mpr ⟨P, h, hP⟩))
        exact Finsupp.mem_support_iff.mp hp (by simp [hf, hg])
  obtain ⟨G, he, hr, hl, hg, hs⟩ := aux Finset.univ
  exact ⟨G, he, hr, e.symm ▸ hl, hg, hs, fun hc => (hq hc).elim⟩


attribute [local instance] Variety.scalars

set_option maxHeartbeats 600000 in
theorem movingSystem {A : Divisor X} (hx : IsNormal X.S) (ha : Generated π A) :
    ∃ (D : Divisor X) (V : Submodule k X.F),
      Cartier D ∧ RelLinEq π D A ∧ Module.Finite k V ∧
      (∀ t ∈ V, IsSection D ⊤ 1 t) ∧ ∀ y : X.S, ∃ t ∈ V, GeneratesAt D 1 t y := by
  obtain ⟨F, N, hf, hsp⟩ := Session5.generatedTwist hx ha
  let D := A + N • F
  have hd : Cartier D := Session1.cartier_add ha.1 (NV.cartierNat hf.1 N)
  have hl : RelLinEq π D A := ((RelLinEq.ofTwist hf).smul (N : ℝ)).congrDiff
    (by simp [D, Nat.cast_smul_eq_nsmul])
  choose g hg using hsp
  have := X.compact
  obtain ⟨I, hi⟩ := isCompact_univ.elim_finite_subcover (fun x => ((g x).nv : Set X.S))
    (fun x => (g x).nv.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hg x⟩)
  let f := fun i : I => (g i.val).f
  let V := Submodule.span k (Set.range f)
  have hv (t) (ht : t ∈ V) : IsSection D ⊤ 1 t := by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨i, rfl⟩ := ht
      refine (unroundedSectionTest D ⊤ 1 _ (g i.val).ne).mpr fun P _ => ?_
      simpa only [Nat.cast_one, one_mul] using (g i.val).nn P
    | zero => exact Or.inl rfl
    | add s t _ _ hs ht =>
      by_cases hz : s+t = 0
      · exact Or.inl hz
      rcases hs with rfl | hs
      · simpa using ht
      rcases ht with rfl | ht
      · rw [add_zero]; exact Or.inr hs
      refine Or.inr fun P hp => ?_
      have := primeStalkDVR hx P
      have hmin := Scheme.ord_add (x := P.val) hz
      have h₁ := hs P hp
      have h₂ := ht P hp
      unfold ord at h₁ h₂ ⊢
      omega
    | smul c t _ ht =>
      by_cases hc : c = 0
      · exact Or.inl (by simp [hc])
      by_cases hz : t = 0
      · exact Or.inl (by simp [hz])
      refine Or.inr fun P hp => ?_
      let e := (Scheme.ΓSpecIso (.of k)).inv ≫ X.toSpec.appTop
      have hu := (isUnit_iff_ne_zero.mpr hc).map e.hom
      have he : Scheme.ord (algebraMap k X.F c) P.val = 0 :=
        Scheme.ord_of_isUnit hu (Opens.mem_top _)
      rw [Algebra.smul_def, ord, Scheme.ord_mul ((map_ne_zero (algebraMap k X.F)).mpr hc) hz,
        he, zero_add]
      exact (ht.resolve_left hz) P hp
  refine ⟨D, V, hd, hl, Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range f)),
    hv, fun x => ?_⟩
  obtain ⟨i, hi', hx⟩ := Set.mem_iUnion₂.mp (hi (Set.mem_univ x))
  exact ⟨f ⟨i, hi'⟩, Submodule.subset_span (Set.mem_range_self _), hx⟩

theorem relativeCorrection {D A J : Divisor X} (hc : Cartier D)
    (hl : RelLinEq π D A) (m n : ℕ) (hm : 0 < m)
    (he : LinEq (m • J) (m • ((n : ℝ) • D))) :
    QCartier J ∧ RelLinEq π J ((n : ℝ) • A) := by
  obtain ⟨f, hf⟩ := he
  have hq := Session5.principalTwist hf π
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine ⟨⟨m, hm, ?_⟩, RelLinEq.trans ?_ (hl.smul (n : ℝ))⟩
  · have hnd : Cartier ((n : ℝ) • D) := by
      rw [Nat.cast_smul_eq_nsmul]
      exact NV.cartierNat hc n
    simpa using Session1.cartier_add hq.1 (NV.cartierNat hnd m)
  · refine ((RelLinEq.ofTwist hq).smul (m : ℝ)⁻¹).congrDiff ?_
    rw [smul_zero, sub_zero, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm0]


end BCHM.Dilution
end
end
