module

public import BCHM.Divisors
public import BCHM.Session1.Linear
public import BCHM.Session2.ResolutionProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import BCHM.Session4.ExSNC
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Passing a perturbation to a log resolution and back

The crepant subboundary on the resolution can have negative coefficients.
The comparison uses the actual pullback at all exceptional primes.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Dilution
variable {k : Type u} [Field k] {X W Y T : Variety k}

/-- A crepant comparison can be tested on a common normal model. -/
theorem kltCrepant [IsAlgClosed k] {K B : Divisor X} {L C : Divisor W}
    (a : Modification W X) (h : SubPair K B) (h' : SubPair L C)
    (hk : PushesTo a L K) (hg : PullsTo a (K+B) (L+C)) :
    Klt K B ↔ Klt L C := by
  constructor
  · intro hlt Y hy b
    let c := Resolution.compose a b
    obtain ⟨M, hm, hmc, hM⟩ := hlt Y hy c
    obtain ⟨N, ⟨hn, hnb⟩, _⟩ := canonicalLift b h'.1 hy L h'.2.1
    have he : M = N := (canonicalLift c h.1 hy K h.2.1).unique ⟨hm, hmc⟩
      ⟨hn, PushesTo.compose (a := a) (b := b) (c := c) rfl h.1 h'.1 hk hnb⟩
    refine ⟨M, hm, he.symm ▸ hnb, fun E => ?_⟩
    obtain ⟨d, hd, hlt⟩ := hM E
    exact ⟨d, (pullCoeffComposite (c := c) (b := b) rfl h.1 h'.1 h.2.2 hg E d).mpr hd, hlt⟩
  · intro hlt Y hy b
    obtain ⟨T, c, e, ht, he⟩ := commonModel h.1 a b
    let f := Resolution.compose a c
    have hf : e.f ≫ b.f = f.f := he.symm
    obtain ⟨M, hm, hmc, hM⟩ := hlt T ht c
    obtain ⟨N, ⟨hn, hnb⟩, _⟩ := canonicalLift b h.1 hy K h.2.1
    obtain ⟨J, ⟨hj, hje⟩, _⟩ := canonicalLift e hy ht N hn
    have hMJ : M = J := (canonicalLift f h.1 ht K h.2.1).unique
      ⟨hm, PushesTo.compose (a := a) (b := c) (c := f) rfl h.1 h'.1 hk hmc⟩
      ⟨hj, PushesTo.compose hf h.1 hy hnb hje⟩
    obtain ⟨G, hp, hr, _⟩ := pullbackExists h.1 hy b (K+B) h.2.2
    obtain ⟨H, hq, _, hpush⟩ := pullbackExists hy ht e G hr
    refine ⟨N, hn, hnb, fun E => ?_⟩
    obtain ⟨F, hF⟩ := (e.primeOver hy E).exists
    obtain ⟨d, hd, hlt⟩ := hM F
    have hd' := (pullCoeffComposite (c := f) (b := c) rfl h.1 h'.1 h.2.2 hg F d).mp hd
    have heq := ((pullCoeffComposite hf h.1 hy h.2.2 hp F d).mpr hd').unique (hq F) hy
    rw [heq, hpush E F hF, hMJ, hje E F hF] at hlt
    exact ⟨_, hp E, hlt⟩

theorem kltSubLC {K B : Divisor X} (h : SubPair K B) (hk : Klt K B) : SubLC K B := by
  refine ⟨h, fun T ht a E => ?_⟩
  obtain ⟨L, hl, hpush, hlt⟩ := hk T ht a
  obtain ⟨v, hv, he⟩ := hlt E
  exact ⟨1 + L E - v, ⟨L, hl, hpush, by rwa [sub_sub_cancel]⟩, sub_nonneg.mpr he.le⟩

/-- Crepant comparison of sub-lc pairs, including negative coefficients. -/
theorem subLcCrepant [IsAlgClosed k] {K B : Divisor X} {L C : Divisor W}
    (a : Modification W X) (h : SubPair K B) (h' : SubPair L C)
    (hk : PushesTo a L K) (hg : PullsTo a (K+B) (L+C)) :
    SubLC K B ↔ SubLC L C := by
  constructor
  · intro hlt
    refine ⟨h', fun Y hy b E => ?_⟩
    let c := Resolution.compose a b
    obtain ⟨d, hd, hn⟩ := hlt.2 Y hy c E
    exact ⟨d, (crepantDiscrepancy a b c rfl hy K B L C h h' hk hg E d).mpr hd, hn⟩
  · intro hlt
    refine ⟨h, fun Y hy b E => ?_⟩
    obtain ⟨T, c, e, ht, he⟩ := commonModel h.1 a b
    let f := Resolution.compose a c
    have hf : e.f ≫ b.f = f.f := he.symm
    obtain ⟨F, hF⟩ := (e.primeOver hy E).exists
    obtain ⟨d, hd, hn⟩ := hlt.2 T ht c F
    obtain ⟨M, hm, hmc, hM⟩ :=
      (crepantDiscrepancy a c f rfl ht K B L C h h' hk hg F d).mp hd
    obtain ⟨N, ⟨hN, hnb⟩, _⟩ := canonicalLift b h.1 hy K h.2.1
    obtain ⟨J, ⟨hj, hje⟩, _⟩ := canonicalLift e hy ht N hN
    have hMJ : M = J := (canonicalLift f h.1 ht K h.2.1).unique ⟨hm, hmc⟩
      ⟨hj, PushesTo.compose hf h.1 hy hnb hje⟩
    obtain ⟨G, hp, hr, _⟩ := pullbackExists h.1 hy b (K+B) h.2.2
    obtain ⟨H, hq, _, hpush⟩ := pullbackExists hy ht e G hr
    have heq := ((pullCoeffComposite hf h.1 hy h.2.2 hp F _).mpr hM).unique (hq F) hy
    rw [hpush E F hF, hMJ, hje E F hF] at heq
    exact ⟨d, ⟨N, hN, hnb, by rw [heq]; exact hp E⟩, hn⟩


private theorem primeOverIso {a : Modification W X} (Q : Prime W)
    (h : IsoAt a.f (a.f Q.val)) : Order.coheight (a.f Q.val) = 1 := by
  obtain ⟨U, hu, hi⟩ := h
  let y : (a.f ⁻¹ᵁ U).toScheme := ⟨Q.val, hu⟩
  calc
    _ = Order.coheight ((a.f ∣_ U) y) := by
      rw [← morphismRestrict_base_coe a.f U y]
      exact coheight_eq_of_isOpenImmersion U.ι
    _ = Order.coheight y := coheight_eq_of_isOpenImmersion (a.f ∣_ U)
    _ = Order.coheight Q.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ U).ι).symm
    _ = 1 := Q.property

/-- Resolve the support of a subpair. Outside the prescribed closed set the
crepant boundary vanishes, since the morphism is a local isomorphism there. -/
theorem resolveBoundary [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    {K B : Divisor X} (h : SubPair K B) (hk : SubLC K B) :
    ∃ (W : Variety k) (a : Modification W X) (L C R : Divisor W),
      Smooth W.toSpec ∧ SubPair L C ∧ SubLC L C ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+C) ∧
      C ≤ R ∧ (∀ x, SNCAt C x) ∧ (∀ Q, R Q = 0 ∨ R Q = 1) ∧ ∀ x, SNCAt R x := by
  have : Fact p.Prime := ⟨hp⟩
  have hf : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  let Z : Closeds X.S := ⟨support B, Session4.supportClosed B⟩
  have hz : Z ≠ ⊤ := by
    intro he
    have hm : genericPoint X.S ∈ support B :=
      show genericPoint X.S ∈ Z from by rw [he]; trivial
    obtain ⟨P, _, hP⟩ := Set.mem_iUnion₂.mp hm
    have heq : P.val = genericPoint X.S :=
      ((specializes_iff_mem_closure.mpr hP).antisymm (genericPoint_specializes _)).eq
    have hc : Order.coheight (genericPoint X.S) = 0 := Order.coheight_top _
    have hp' := P.property
    rw [heq, hc] at hp'
    exact zero_ne_one hp'
  let M : Markings X :=
    ⟨{Z}, fun z h => (Finset.mem_singleton.mp h).symm ▸ hz, ∅, by simp, ∅, ∅, by simp⟩
  have hM : M.closedUnion = Z := by simp [M, Markings.closedUnion]
  have hg : M.GoodOn ⊥ := by simp [Markings.GoodOn, M]
  obtain ⟨W, a, _, hw, _, _, _, ⟨T, hT, hbad, hs⟩, _⟩ := simultaneousResolution hf h.1 M ⊥ hg
  have hsm : Smooth W.toSpec := by
    have := W.locallyFiniteType
    exact smooth_of_isRegular_over_perfectField W.toSpec
      ((isRegular_iff_regular_stalks W.S).mpr ⟨inferInstance, fun y => (hs y).1⟩)
  obtain ⟨L, ⟨hl, hpush⟩, _⟩ := canonicalLift a h.1 hw K h.2.1
  obtain ⟨J, hpull, hcar, hj⟩ := pullbackExists h.1 hw a (K+B) h.2.2
  let C := J-L
  have he : L+C = J := by simp [C]
  have hsub : SubPair L C := ⟨hw, hl, by rwa [he]⟩
  have hpc : PullsTo a (K+B) (L+C) := he.symm ▸ hpull
  have hlt := (subLcCrepant a h hsub hpush hpc).mp hk
  let R : Divisor W := Finsupp.onFinset C.support
    (fun Q => if C Q = 0 then 0 else 1) (fun Q hQ => Finsupp.mem_support_iff.mpr
      (fun hz => hQ (ite_eq_left hz)))
  have hR (Q) : R Q = if C Q = 0 then 0 else 1 := rfl
  have hle : C ≤ R := by
    intro Q
    rw [hR]
    split
    · exact le_of_eq ‹_›
    exact hlt.bound Q
  have heq : support C = support R := by
    have h : C.support = R.support := by
      ext Q
      simp only [Finsupp.mem_support_iff,hR]
      by_cases h0 : C Q = 0 <;> simp [h0]
    unfold support
    rw [h]
  suffices hsub' : support R ⊆ T by
    exact ⟨W,a,L,C,R,hsm,hsub,hlt,hpush,hpc,hle,
      fun y => Session4.sncAtOfStrictAt hw T C (heq.symm ▸ hsub') y (hs y),
      fun Q => by rw [hR]; split <;> simp,
      fun y => Session4.sncAtOfStrictAt hw T R hsub' y (hs y)⟩
  intro z hz'
  obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.mp hz'
  refine (closure_minimal (Set.singleton_subset_iff.mpr ?_) T.isClosed) hzQ
  by_contra hq
  have hiso : IsoAt a.f (a.f Q.val) := Classical.byContradiction fun hh => hq (hbad Q.val hh)
  let P : Prime X := ⟨a.f Q.val, primeOverIso Q hiso⟩
  have hb : B P = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hP
    apply hq
    apply hT
    rw [hM]
    exact Set.mem_iUnion₂.mpr ⟨P, hP, subset_closure (Set.mem_singleton _)⟩
  have hc : C Q = 0 := by
    change (J-L) Q = 0
    rw [Finsupp.sub_apply, hj P Q rfl, hpush P Q rfl, Finsupp.add_apply, hb, add_zero, sub_self]
  exact (Finsupp.mem_support_iff.mp hQ) (by rw [hR, ite_eq_left hc])

/-! ## Free systems and principal corrections on a modification -/

attribute [local instance] Variety.scalars

set_option maxHeartbeats 500000 in
theorem pullSystem (a : Modification W X) (hx : IsNormal X.S)
    {D : Divisor X} {A : Divisor W} (hp : PullsTo a D A)
    (V : Submodule k X.F) [Module.Finite k V] (hs : ∀ t ∈ V, IsSection D ⊤ 1 t)
    (hf : ∀ x : X.S, ∃ s ∈ V, GeneratesAt D 1 s x) :
    ∃ U : Submodule k W.F, Module.Finite k U ∧
      (∀ t ∈ U, IsSection A ⊤ 1 t) ∧ ∀ y : W.S, ∃ t ∈ U, GeneratesAt A 1 t y := by
  let e : X.F →ₗ[k] W.F := (AlgEquiv.ofCommutes a.pull a.pull_constants).toLinearMap
  refine ⟨V.map e, Module.Finite.map _ _, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · exact Or.inl (by rw [ht0, map_zero])
    apply (unroundedSectionTest A ⊤ 1 (a.pull t) ((map_ne_zero _).mpr ht0)).mpr
    intro Q _
    obtain ⟨F, hF, _⟩ := principalExists t ht0
    have he : 0 ≤ D + F := by
      intro P
      rw [Finsupp.zero_apply, Finsupp.add_apply, hF.2, add_comm]
      simpa only [Nat.cast_one, one_mul] using
        (unroundedSectionTest D ⊤ 1 t ht0).mp (hs _ ht) P trivial
    have hc : PullbackCoeff a F Q (ord Q (a.pull t)) :=
      EquationOn.pullCoeff (V := ⊤) ⟨ht0, fun P _ => hF.2 P⟩ a Q trivial
    have h := (hp Q).add_smul hc 1
    rw [one_smul, one_mul] at h
    rw [Nat.cast_one, one_mul, add_comm]
    exact h.nonneg hx he
  · intro y
    obtain ⟨t, ht, ht0, U, hU, he⟩ := hf (a.f y)
    refine ⟨e t, Submodule.mem_map_of_mem ht, (map_ne_zero a.pull).mpr ht0,
      a.f ⁻¹ᵁ U, hU, fun Q hQ => ?_⟩
    have heq : EquationOn D U t⁻¹ := by
      refine ⟨inv_ne_zero ht0, fun P hP => ?_⟩
      have hP' := he P hP
      rw [Nat.cast_one, one_mul, add_eq_zero_iff_eq_neg'] at hP'
      rw [hP', ord, ord, Scheme.ord_inv, Int.cast_neg]
    have hv := (hp Q).unique (heq.pullCoeff a Q hQ) hx
    change (ord Q (a.pull t) : ℝ) + ((1 : ℕ) : ℝ) * A Q = 0
    rw [hv, map_inv₀, ord, ord, Scheme.ord_inv, Int.cast_neg, Nat.cast_one, one_mul,
      add_neg_cancel]

theorem scalePull {a : Modification W X} {D : Divisor X} {H : Divisor W}
    (h : PullsTo a D H) (c : ℝ) : PullsTo a (c • D) (c • H) := by
  have hz : PullsTo a 0 0 :=
    fun _ => ⟨⊤, 0, 0, 0, trivial, fun i => Fin.elim0 i, by simp, by simp⟩
  simpa using pullbackLinear a _ _ _ _ hz h c

/-- A rational principal correction upstairs is induced by the same correction
of rational functions downstairs. -/
theorem descendRational {a : Modification W X} (hx : IsNormal X.S) (hw : IsNormal W.S)
    {D : Divisor X} {H G : Divisor W} (hd : RCartier D) (h : PullsTo a D H)
    (he : 0 ≤ G) (hq : RationalDiv G) (m : ℕ) (hm : 0 < m) (hl : LinEq (m • G) (m • H)) :
    ∃ J : Divisor X, 0 ≤ J ∧ RationalDiv J ∧ LinEq (m • J) (m • D) ∧
      RCartier J ∧ PullsTo a J G := by
  obtain ⟨f, hf⟩ := hl
  obtain ⟨F, hF, _⟩ := principalExists (a.pull.symm f) ((map_ne_zero _).mpr hf.1)
  have hc : Cartier F := fun _ => ⟨⊤, _, trivial, hF.1, fun P _ => hF.2 P⟩
  have hp : PullsTo a F (m • G - m • H) := by
    intro Q
    rw [hf.2 Q, ← a.pull.apply_symm_apply f]
    exact EquationOn.pullCoeff (V := ⊤) ⟨hF.1, fun P _ => hF.2 P⟩ a Q trivial
  let J := D + (m : ℝ)⁻¹ • F
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hJ : PullsTo a J G := by
    have ht := pullbackLinear a _ _ _ _ h hp (m : ℝ)⁻¹
    rw [← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm'] at ht
    simpa [J] using ht
  have hpush := hJ.pushesTo hx hw
  refine ⟨J, fun P => ?_, fun P => ?_, ⟨a.pull.symm f, ?_⟩,
    Session1.realAdd hd (Session1.realSmul (Session1.realCartier hc) _), hJ⟩
  · obtain ⟨Q, hQ⟩ := (a.primeOver hx P).exists
    rw [← hpush P Q hQ]
    exact he Q
  · obtain ⟨Q, hQ⟩ := (a.primeOver hx P).exists
    rw [← hpush P Q hQ]
    exact hq Q
  · change Principal (m • (D + (m : ℝ)⁻¹ • F) - m • D) _
    rw [smul_add, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hm']
    exact hF

/-! ## Finite sums of weighted free classes

The rational assertion is retained by choosing the upper weight equal to
the requested one whenever the latter is rational. -/

variable {n : ℕ}

private theorem kltScale {K B H : Divisor X} (hb : SubPair K B) (he : 0 ≤ H)
    (hk : Klt K (B+H)) (c : ℝ) (hc : c ≤ 1) : Klt K (B+c • H) := by
  intro T ht a
  obtain ⟨L, hl, hpush, hd⟩ := hk T ht a
  refine ⟨L, hl, hpush, fun E => ?_⟩
  obtain ⟨v, hv, hlt⟩ := hd E
  obtain ⟨d, hd, _⟩ := pullbackCoeffUnique hb.1 ht a E _ hb.2.2
  have hH : PullbackCoeff a H E (v-d) := by
    have h := hv.add_smul hd (-1)
    rw [← add_assoc, neg_one_smul, ← sub_eq_add_neg, add_sub_cancel_left, neg_one_mul,
      ← sub_eq_add_neg] at h
    exact h
  have hnn := hH.nonneg hb.1 he
  refine ⟨d + c*(v-d), ?_, ?_⟩
  · simpa [add_assoc] using hd.add_smul hH c
  linarith only [hlt, mul_le_mul_of_nonneg_right hc hnn]

private def ChoiceAt (D : Divisor X) (w : ℝ) (G : Divisor X) : Prop :=
  0 ≤ G ∧ RCartier G ∧ (∃ (r : ℝ) (A : Divisor X), (∃ t, Principal A t) ∧
    G-w • D = r • A) ∧ ((∃ q : ℚ, w = q) → RationalDiv G ∧
      ∃ m : ℕ, 0 < m ∧ LinEq (m • G) (m • (w • D)))

private theorem chooseWeight (D K B : Divisor X) (hb : SubPair K B)
    (w : ℝ) (hw : 0 < w)
    (h : ∀ c : ℚ, 0 < c → ∃ F : Divisor X, 0 ≤ F ∧ RCartier F ∧ Klt K (B+F) ∧
      RationalDiv F ∧ ∃ m : ℕ, 0 < m ∧ LinEq (m • F) (m • ((c : ℝ) • D))) :
    ∃ G : Divisor X, ChoiceAt D w G ∧ Klt K (B+G) := by
  obtain ⟨c, hwc, hcq⟩ : ∃ c : ℚ, w ≤ (c : ℝ) ∧ ((∃ q : ℚ, w = q) → w = c) := by
    by_cases hq : ∃ q : ℚ, w = q
    · obtain ⟨q, hq⟩ := hq
      exact ⟨q, hq.le, fun _ => hq⟩
    obtain ⟨q, hq'⟩ := exists_rat_gt w
    exact ⟨q, hq'.le, fun he => (hq he).elim⟩
  have hc := hw.trans_le hwc
  obtain ⟨F, he, hr, hk, hq, m, hm, f, hf⟩ := h c (by exact_mod_cast hc)
  let d := w / c
  have hd : 0 < d := div_pos hw hc
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine ⟨d • F, ⟨smul_nonneg hd.le he, Session1.realSmul hr _, ?_, ?_⟩,
    kltScale hb he hk d ((div_le_one hc).mpr hwc)⟩
  · refine ⟨d*(m : ℝ)⁻¹, _, ⟨f, hf⟩, ?_⟩
    rw [← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, mul_smul, inv_smul_smul₀ hm0,
      smul_sub, smul_smul, show d * (c : ℝ) = w from div_mul_cancel₀ _ hc.ne']
  · intro hwq
    have hd1 : d = 1 := div_eq_of_eq_mul hc.ne' (by rw [one_mul]; exact hcq hwq)
    rw [hd1, one_smul, hcq hwq]
    exact ⟨hq, m, hm, f, hf⟩

private theorem linSum (s : Finset (Fin n)) (G H : Fin n → Divisor X)
    (h : ∀ i, ∃ m : ℕ, 0 < m ∧ LinEq (m • G i) (m • H i)) :
    ∃ m : ℕ, 0 < m ∧ LinEq (m • ∑ i ∈ s, G i) (m • ∑ i ∈ s, H i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, 1, one_ne_zero, fun P => by simp [ord, Scheme.ord_one]⟩
  | @insert i s hi ih =>
    obtain ⟨l, hl, f, hf⟩ := h i
    obtain ⟨m, hm, g, hg⟩ := ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨l*m, mul_pos hl hm, f^m * g^l, mul_ne_zero (pow_ne_zero _ hf.1)
      (pow_ne_zero _ hg.1), fun P => ?_⟩
    have ha := hf.2 P
    have hb := hg.2 P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.add_apply, nsmul_eq_mul,
      Nat.cast_mul, ord, Scheme.ord_mul (pow_ne_zero _ hf.1) (pow_ne_zero _ hg.1), Scheme.ord_pow,
      Int.cast_add, Int.cast_mul, Int.cast_natCast] at ha hb ⊢
    rw [← ha, ← hb]
    ring

theorem combineWeights (K B : Divisor X) (hb : SubPair K B) (hk : Klt K B)
    (D : Fin n → Divisor X) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (h : ∀ i, ∀ C : Divisor X, SubPair K C → Klt K C → ∀ c : ℚ, 0 < c →
      ∃ F : Divisor X, 0 ≤ F ∧ RCartier F ∧ Klt K (C+F) ∧ RationalDiv F ∧
        ∃ m : ℕ, 0 < m ∧ LinEq (m • F) (m • ((c : ℝ) • D i))) :
    ∃ G : Divisor X, 0 ≤ G ∧ RLinEq G (∑ i, w i • D i) ∧ Klt K (B+G) ∧
      ((∀ i, ∃ q : ℚ, w i = q) → RationalDiv G ∧
        ∃ m : ℕ, 0 < m ∧ LinEq (m • G) (m • ∑ i, w i • D i)) := by
  have aux (s : Finset (Fin n)) : ∃ G : Fin n → Divisor X,
      (∀ i ∈ s, ChoiceAt (D i) (w i) (G i)) ∧
      SubPair K (B + ∑ i ∈ s, G i) ∧ Klt K (B + ∑ i ∈ s, G i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simpa using hb, by simpa using hk⟩
    | @insert i s hi ih =>
      obtain ⟨A, ha, hs, hks⟩ := ih
      obtain ⟨F, hf, hkf⟩ := chooseWeight (D i) K _ hs _ (hw i) (h i _ hs hks)
      let G := Function.update A i F
      have heq : ∑ j ∈ s, G j = ∑ j ∈ s, A j := Finset.sum_congr rfl fun j hj =>
        Function.update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _
      have he : B + ∑ j ∈ insert i s, G j = B + ∑ j ∈ s, A j + F := by
        rw [Finset.sum_insert hi, show G i = F from Function.update_self ..,
          heq, add_comm F, add_assoc]
      refine ⟨G, ?_, ?_, he.symm ▸ hkf⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [G] using hf
        · rw [show G j = A j from Function.update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _]
          exact ha j hj
      · rw [he]
        exact ⟨hb.1, hb.2.1, by rw [← add_assoc]; exact Session1.realAdd hs.2.2 hf.2.1⟩
  obtain ⟨G, hG, _, hlt⟩ := aux Finset.univ
  have he i := hG i (Finset.mem_univ i)
  choose r A hp heq using fun i => (he i).2.2.1
  refine ⟨_, Finset.sum_nonneg (fun i _ => (he i).1),
    ⟨n, r, A, hp, by rw [← Finset.sum_sub_distrib]; simp_rw [heq]⟩, hlt, fun hq => ?_⟩
  have hr i := (he i).2.2.2 (hq i)
  refine ⟨fun P => ?_, linSum Finset.univ G (fun i => w i • D i) (fun i => (hr i).2)⟩
  choose q hq' using fun i => (hr i).1 P
  exact ⟨∑ i, q i, by rw [Finset.sum_apply', Rat.cast_sum]; simp_rw [hq']⟩

end BCHM.Dilution
end
end
