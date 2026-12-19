module

public import BCHM.ComparisonStages
import BCHM.Divisors
import BCHM.Numerical
import BCHM.Session1.CurveBounds
import BCHM.Session2.LocalOrders
public import BCHM.Session2.ResolutionProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Comparing the same free linear system on different charts. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison
open Session1
variable {k : Type u} [Field k] {X Y Z U : Variety k} {n : ℕ} {A : Setup k n}
    {M : Envelope A} {D : Divisor M.V} {i : ℕ}

theorem realOfIndex (N : Divisor X) (i : ℕ) (hi : 0 < i) (hc : Cartier (i • N)) :
    RCartier N := by
  have he : (i : ℝ)⁻¹ • (i • N) = N := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  exact he ▸ realSmul (realCartier hc) (i : ℝ)⁻¹

theorem belowAlong {g : Modification X A.S} {P : Divisor X}
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (r : Modification Y A.S) (he : a.f ≫ g.f = r.f)
    (hp : RCartier P) {Q : Divisor Y} (hQ : PullsTo a P Q)
    (hb : Below A g i P) : Below A r i Q := by
  intro Z hz b E d hd
  let c := Resolution.compose a b
  have hd' := (pullCoeffComposite (c := c) rfl hx hy hp hQ E d).mp hd
  obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hl⟩ := hb Z hz c E d hd'
  refine ⟨r.pull s, ⟨s, hs, rfl⟩, (map_ne_zero _).mpr ((map_ne_zero _).mp hs0), ?_⟩
  rw [← g.pull_comp a r he]
  exact hl

theorem belowDescend {g : Modification X A.S} {P : Divisor X}
    (hx : IsNormal X.S) (hy : IsNormal Y.S)
    (a : Modification Y X) (r : Modification Y A.S) (he : a.f ≫ g.f = r.f)
    (hp : RCartier P) {Q : Divisor Y} (hQ : PullsTo a P Q)
    (hb : Below A r i Q) : Below A g i P := by
  intro Z hz b E d hd
  obtain ⟨W, u, v, hw, huv⟩ := commonModel hx a b
  obtain ⟨F, hF, _⟩ := v.primeOver hz E
  let c := Resolution.compose b v
  have hd' : PullbackCoeff c P F d := by
    obtain ⟨V, l, t, f, hv, hf, hP, h⟩ := hd
    refine ⟨V, l, t, f, ?_, hf, hP, ?_⟩
    · change b.f (v.f F.val) ∈ V
      rwa [hF]
    · change d = ∑ j, t j * (ord F (v.pull (b.pull (f j))) : ℝ)
      simpa only [v.ord_pull hz hw F E hF] using h
  obtain ⟨_, ⟨s, hs, rfl⟩, hs0, hl⟩ := hb W hw u F d
    ((pullCoeffComposite (c := c) huv hx hy hp hQ F d).mpr hd')
  refine ⟨g.pull s, ⟨s, hs, rfl⟩, (map_ne_zero _).mpr ((map_ne_zero _).mp hs0), ?_⟩
  have heq : u.pull (r.pull s) = v.pull (b.pull (g.pull s)) := by
    rw [← g.pull_comp a r he, a.pull_comp u c huv]
    rfl
  rwa [heq, v.ord_pull hz hw F E hF] at hl

theorem belowMonoNormal (hx : IsNormal X.S) (g : Modification X A.S) {P Q : Divisor X}
    (hq : RCartier Q) (hb : Below A g i Q) (he : P ≤ Q) : Below A g i P := by
  intro Y hy a E d hd
  obtain ⟨b, hh⟩ := coeffExists a E hq
  obtain ⟨f, hf, hf0, h⟩ := hb Y hy a E b hh
  have hle := sub_nonneg.mp ((coeffSub hh hd).nonneg hx (sub_nonneg.mpr he))
  exact ⟨f, hf, hf0, (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))).trans h⟩

theorem belowLeFree {g : Modification X A.S} {P N : Divisor X}
    (hx : IsNormal X.S) (hp : RCartier P) (hb : Below A g i P) (hN : FreePart A g i N) : P ≤ N := by
  intro E
  obtain ⟨d, hd⟩ := coeffExists (Modification.identity X) E hp
  obtain ⟨f, hf, hf0, hle⟩ := hb X hx (Modification.identity X) E d hd
  have hge := sectionAtPrime (hN.2.2.1 hf) hf0 E
  rw [identityCoeff _ _ hd] at hle
  change (ord E f : ℝ) + i * P E ≤ 0 at hle
  rw [Finsupp.smul_apply, nsmul_eq_mul] at hge
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hN.1.1 : (0 : ℝ) < i)
  linarith

theorem Chart.over (V : Chart M D) :
    V.h.f ≫ (Resolution.compose M.r M.μ).f = V.r.f := by
  rw [V.cr, V.cm, Category.assoc]
  rfl

theorem Chart.candidate (V : Chart M D) {H : Divisor M.V}
    (hh : PullsTo M.π M.H H) : PullsTo V.h H V.H :=
  fun E => (pullCoeffComposite V.cp.symm M.normal M.normalV (ampleReal M.ample) hh E _).mpr
    (V.pull.2 E)

theorem Chart.shift (V : Chart M D) {H : Divisor M.V} (hh : PullsTo M.π M.H H) (t : ℝ) :
    PullsTo V.h (H - t • D) (V.H - t • V.B) := by
  intro E
  rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  exact coeffSub (V.candidate hh E) (coeffSmul (V.pull.1 E) t)

theorem Chart.freeLe (V : Chart M D) {N : Divisor V.Y} (h : FreePart A V.r i N) :
    N ≤ V.H := by
  obtain ⟨H, hh, _⟩ := pullbackExists M.normal M.normalV M.π M.H (ampleReal M.ample)
  intro E
  obtain ⟨_, ⟨s, hs, rfl⟩, hs0, W, hw, he⟩ := h.2.2.2 E.val
  have hb := M.upper _ V.normal V.h E i h.1.1 h.1.2 H (V.H E) hh (V.candidate hh E)
    _ ⟨s, hs, (map_ne_zero _).mp hs0, rfl⟩
  have hcomp : V.h.pull (M.μ.pull (M.r.pull s)) = V.r.pull s :=
    (Resolution.compose M.r M.μ).pull_comp V.h V.r V.over s
  dsimp only at hb
  rw [hcomp] at hb
  apply le_of_mul_le_mul_left _ (by exact_mod_cast h.1.1 : (0 : ℝ) < i)
  linarith only [hb, he E hw]

theorem Chart.freeGap (V : Chart M D) {N : Divisor V.Y} (h : FreePart A V.r i N)
    (hs : N.support ⊆ V.B.support) (hd : Cartier D)
    {H : Divisor M.V} (hh : PullsTo M.π M.H H) (hr : RCartier H) :
    ∃ c : ℝ, 0 < c ∧ Below A (Resolution.compose M.r M.μ) i (H - c • D) := by
  have hsub : (V.H - N).support ⊆ V.B.support := by
    intro E hE
    by_contra hn
    exact Finsupp.mem_support_iff.mp hE (by simp
      [Finsupp.notMem_support_iff.mp (mt (fun h' => V.supp.2.2 h') hn),
       Finsupp.notMem_support_iff.mp (mt (fun h' => hs h') hn)])
  obtain ⟨c, hc, he⟩ := supportBound V.B _ V.bad.2.1 hsub
  refine ⟨c, hc, belowDescend M.normalV V.normal V.h V.r V.over
    (realSub hr (realSmul (realCartier hd) c)) (V.shift hh c)
    (belowMono V (freeBelow V h) ?_)⟩
  exact sub_le_comm.mp he

section Curves
variable [IsAlgClosed k]

theorem degreeGeneratedAt (hx : IsNormal X.S) (C : Curve X) (P : Divisor X)
    (m : ℕ) (hm : 0 < m) (hc : Cartier (m • P)) (s : X.F) (hs : s ∈ Sections (m • P))
    (hg : GeneratesAt P m s (C.f (genericPoint C.T.S))) :
    0 ≤ degree C P := by
  obtain ⟨G, hG⟩ := restrictCartier_exists hx C.f hc
  have h1 : IsSection (m • P) ⊤ 1 s :=
    sectionOn.mpr (fun x _ => by simpa using hs x)
  have h2 : GeneratesAt (m • P) 1 s (C.f (genericPoint C.T.S)) := by
    simpa [GeneratesAt, nsmul_eq_mul] using hg
  have h := degree_of_section hx C hG (fun _ => trivial) h1 h2
  rw [← degree_cartier hx C hG, ← Nat.cast_smul_eq_nsmul ℝ, degree_smul hx C
    (realOfIndex P m hm hc)] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

theorem amplePullDegree (hx : IsNormal X.S) (hy : IsNormal Y.S) (hu : IsAffine U.S)
    (π : X.S ⟶ U.S) (a : Modification Y X) (H : Divisor X) (hH : AmpleCartier π H)
    (B : Divisor Y) (hb : PullsTo a H B) (hc : Cartier B) (C : Curve Y) :
    0 ≤ degree C B := by
  let y := C.f (genericPoint C.T.S)
  obtain ⟨m, f, W, hm, hf, hw, _, he⟩ :=
    hH.2 ⟨⊤, isAffineOpen_top _⟩ (a.f y) trivial
  obtain ⟨hf0, V, hv, heq⟩ := ((he _).mp hw).2
  have hs : f ∈ Sections (m • H) := fun x => sectionOn.mp hf x trivial
  apply degreeGeneratedAt hy C B m hm (cartierNat hc m) (a.pull f)
  · exact fun x => .inr fun E _ => by
      rw [Finsupp.smul_apply, nsmul_eq_mul]
      exact pulledSectionOrder hx hy a E _ ⟨1, one_pos, by simpa using hH.1⟩ (hb E) m
        (hs _) hf0
  · refine ⟨(map_ne_zero _).mpr hf0, a.f ⁻¹ᵁ V, hv, fun E hE => ?_⟩
    have h' : PullbackCoeff a (m • H) E (-(ord E (a.pull f) : ℝ)) := by
      refine ⟨V, 1, fun _ => -1, fun _ => f, hE, fun _ => hf0, fun Q hQ => ?_, by simp⟩
      simp only [Finsupp.smul_apply, nsmul_eq_mul, Finset.univ_unique,
        Finset.sum_singleton, neg_mul, one_mul]
      linarith only [heq Q hQ]
    have h'' := coeffSmul (hb E) m
    rw [Nat.cast_smul_eq_nsmul] at h''
    rw [h''.unique h' hx, add_neg_cancel]

theorem Chart.candidateDegree (V : Chart M D) (C : Curve V.Y) :
    0 ≤ degree C V.H := by
  have := A.affine
  have := A.finite
  obtain ⟨r, c, H, hH, he⟩ := M.ample
  choose B hb hc using fun i => (hH i).2.1.pull M.normal V.π
  have hs (s : Finset (Fin (r+1))) : PullsTo V.π (∑ i ∈ s, c i • H i) (∑ i ∈ s, c i • B i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact fun E => coeffZero _ _
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      intro E
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact coeffAdd (coeffSmul (hb j E) _) (ih E)
  have heq : V.H = ∑ i, c i • B i := by
    ext E
    have h := V.pull.2 E
    rw [he] at h
    exact h.unique (hs Finset.univ E) M.normal
  rw [heq, degree_sum V.normal C _ _ (fun i => realSmul (realCartier (hc i)) _)]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [degree_smul V.normal C (realCartier (hc i))]
  exact mul_nonneg (hH i).1.le (amplePullDegree M.normal V.normal (isAffine_of_isAffineHom A.base)
    M.τ.f V.π (H i) (hH i).2 (B i) (hb i) (hc i) C)

theorem Chart.segmentAmple (V : Chart M D) {N E : Divisor V.Y}
    (h : FreePart A V.r i N) (he : Ample (V.r.f ≫ A.g.f) (-E))
    (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1) :
    Ample (V.r.f ≫ A.g.f) (V.H - b • (V.H - N + E)) := by
  let π := V.r.f ≫ A.g.f
  have hp : ProjectiveOver π := (Resolution.compose A.g V.r).projective
  have hnef : Nef π ((1-b) • V.H + b • N) := by
    apply (nefCurveCriterion π hp V.normal _
      (realAdd (realSmul (V.real _) _) (realSmul (V.real _) _))).mpr
    intro C _
    rw [linearDegree V.normal C _ N b (V.real _) (V.real _),
      degree_smul V.normal C (V.real _)]
    obtain ⟨s, hs, hgen⟩ := h.2.2.2 (C.f (genericPoint C.T.S))
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb') (V.candidateDegree C))
      (mul_nonneg hb.le (degreeGeneratedAt V.normal C N i h.1.1 h.2.1 s (h.2.2.1 hs) hgen))
  have ha : Ample π (b • (-E)) := by
    obtain ⟨r, c, H, hH, heq⟩ := he
    refine ⟨r, fun j => b * c j, H, fun j => ⟨mul_pos hb (hH j).1, (hH j).2⟩, ?_⟩
    rw [heq, Finset.smul_sum]
    simp only [mul_smul]
  rw [show V.H - b • (V.H-N+E) = b • (-E) + ((1-b) • V.H + b • N) by module]
  exact ampleAddNef π hp V.normal _ _ ha hnef
end Curves


theorem Chart.nonexcLeast (V : Chart M D) {N : Divisor V.Y} (hn : FreePart A V.r i N)
    (E : Prime V.Y) (P : Prime M.Z) (hp : V.μ.f E.val = P.val) :
    IsLeast {x : ℝ | ∃ f ∈ Leading A M.r i, f ≠ 0 ∧ x = (ord P f : ℝ)}
      (-(i : ℝ) * N E) := by
  have he (s : A.S.F) : ord E (V.r.pull s) = ord P (M.r.pull s) := by
    rw [← M.r.pull_comp V.μ V.r V.cr.symm, V.μ.ord_pull M.crepant.2.2.2.1.1 V.normal E P hp]
  constructor
  · obtain ⟨_, ⟨s, hs, rfl⟩, hs0, W, hw, hg⟩ := hn.2.2.2 E.val
    refine ⟨_, ⟨s, hs, rfl⟩, (map_ne_zero _).mpr ((map_ne_zero _).mp hs0), ?_⟩
    rw [← he]
    linarith only [hg E hw]
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, hs0, rfl⟩
    have h := sectionAtPrime (hn.2.2.1 (show V.r.pull s ∈ Leading A V.r i from ⟨s, hs, rfl⟩))
      ((map_ne_zero _).mpr ((map_ne_zero _).mp hs0)) E
    rw [he, Finsupp.smul_apply, nsmul_eq_mul] at h
    linarith

theorem Chart.freeDvd (V : Chart M D) {N L : Divisor V.Y} {j : ℕ}
    (hn : FreePart A V.r i N) (hl : FreePart A V.r j L) (hij : i ∣ j) : N ≤ L := by
  intro E
  obtain ⟨_, ⟨s, hs, rfl⟩, hs0, W, hw, hg⟩ := hn.2.2.2 E.val
  obtain ⟨l, he⟩ := hij
  have ht : V.r.pull s ^ l ∈ Leading A V.r j := by
    refine ⟨s^l, ?_, map_pow _ _ _⟩
    rw [he, mul_comm, mul_smul]
    exact imagePow hs l
  have h := sectionAtPrime (hl.2.2.1 ht) (pow_ne_zero _ hs0) E
  rw [ord, Scheme.ord_pow, Finsupp.smul_apply, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hl.1.1 : (0 : ℝ) < j)
  have hg' := hg E hw
  unfold ord at hg'
  rw [he] at h ⊢
  push_cast at h ⊢
  linarith only [h, congrArg (fun x : ℝ => (l : ℝ) * x) hg']

/-- A single divisible degree improves all nonexceptional components.
It is chosen before the chart which principalizes the two degrees. -/
theorem Chart.improvingDegree (U : Chart M D) {N₀ : Divisor U.Y}
    (hn₀ : FreePart A U.r i N₀) (t : ℝ) (ht : 0 < t) :
    ∃ j : ℕ, Allowed A j ∧ ∀ (V : Chart M D) (N L E : Divisor V.Y),
      FreePart A V.r i N → FreePart A V.r j L → 0 ≤ E → E.support = V.B.support →
      ∀ b : ℝ, t ≤ b → ∀ Q ∈ V.B.support, ¬ Exceptional V.μ Q →
        (V.H - b • (V.H - N + E)) Q < L Q := by
  have hz := M.crepant.2.2.2.1.1
  obtain ⟨H, hh, hr, _⟩ := pullbackExists M.normal M.normalV M.π M.H (ampleReal M.ample)
  obtain ⟨G, hg, _⟩ := pushforwardUnique M.μ hz M.normalV H
  obtain ⟨R, hR, _⟩ := pushforwardUnique U.μ hz U.normal N₀
  let S := (G-R).support.filter fun P => R P < G P
  have hs (P) (h : P ∈ S) : 0 < t * (G P - R P) :=
    mul_pos ht (sub_pos.mpr (Finset.mem_filter.mp h).2)
  obtain ⟨j, hj, hdiv, hnear⟩ := simultaneousOrders A M H G hh hg S _
    hs i hn₀.1
  refine ⟨j, hj, fun V N L E hn hl hE hsup b hb Q hQ hne => ?_⟩
  let P : Prime M.Z := ⟨_, not_not.mp hne⟩
  have heq : V.H Q = G P := by
    exact PushesTo.compose V.cm.symm hz M.normalV hg
      ((V.candidate hh).pushesTo M.normalV V.normal) P Q rfl
  have hnq : N Q = R P := by
    obtain ⟨F, hF, _⟩ := U.μ.primeOver hz P
    have h := (V.nonexcLeast hn Q P rfl).unique (U.nonexcLeast hn₀ F P hF)
    exact (mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.1.1.ne') : -(i : ℝ) ≠ 0) h).trans (hR P F hF)
  have hE' : 0 < E Q := lt_of_le_of_ne (hE Q)
    (Finsupp.mem_support_iff.mp (show Q ∈ E.support by rwa [hsup])).symm
  have hgap : 0 ≤ G P - R P := by rw [← heq, ← hnq]; exact sub_nonneg.mpr (V.freeLe hn Q)
  have hpos := mul_pos (ht.trans_le hb) hE'
  rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Finsupp.sub_apply, heq, hnq]
  rcases hgap.eq_or_lt with hzero | hpos'
  · have hle := V.freeDvd hn hl hdiv Q
    rw [hnq] at hle
    rw [← hzero, zero_add]
    linarith
  · have hmem : P ∈ S := Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (by rw [Finsupp.sub_apply]; exact hpos'.ne'),
        sub_pos.mp hpos'⟩
    obtain ⟨f, hf, hf0, hlt⟩ := hnear P hmem
    have hlo := (V.nonexcLeast hl Q P rfl).2
      (show (ord P f : ℝ) ∈ _ from ⟨f, hf, hf0, rfl⟩)
    have hlt' : G P - t * (G P - R P) < L Q := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ j)
      linarith only [hlt, hlo]
    linarith only [hlt', hpos, mul_le_mul_of_nonneg_right hb hgap]

theorem baseApproximation [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hd : 2 ≤ n) (range : InRange p A.X) (M : Envelope A) :
    ∃ D : Divisor M.V, Cartier D ∧ 0 ≤ D ∧ Nonempty (Chart M D) ∧ ∀ H, PullsTo M.π M.H H →
      Approximable A (Resolution.compose M.r M.μ) D H := by
  obtain ⟨D, hD, hD0, hprep⟩ := prepareCharts hp A range M
  obtain ⟨i, hi, hi'⟩ := A.index
  have hi₀ : Allowed A i := ⟨hi, hi'⟩
  obtain ⟨U, _, _, _, _, _, _, hfree⟩ := hprep 1 (fun _ => i) (fun _ => hi₀)
  obtain ⟨N₀, hn₀, hs₀⟩ := hfree 0
  refine ⟨D, hD, hD0, ⟨U⟩, fun H hh => ?_⟩
  obtain ⟨H', hh', hr, _⟩ := pullbackExists M.normal M.normalV M.π M.H (ampleReal M.ample)
  have heq : H' = H := Finsupp.ext (fun E => (hh' E).unique (hh E) M.normal)
  subst H'
  obtain ⟨c, hc, hgap⟩ := U.freeGap hn₀ hs₀ hD hh hr
  intro ε hε
  let t := ε / 2 / (c+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (c+1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨j, hj, hdir⟩ := U.improvingDegree hn₀ t ht
  obtain ⟨V, E, _, he, heB, heq, hamp, hfree'⟩ :=
    hprep 2 ![i,j] (by intro l; fin_cases l; exact hi₀; exact hj)
  obtain ⟨N, hn, hs⟩ := hfree' 0
  obtain ⟨L, hl, hsL⟩ := hfree' 1
  change FreePart A V.r i N at hn
  change FreePart A V.r j L at hl
  let G := V.H - N + E
  have hgn : 0 ≤ G := add_nonneg (sub_nonneg.mpr (V.freeLe hn)) he
  have hgs : G.support = V.B.support := by
    ext Q
    constructor
    · intro hQ
      by_contra h
      have h1 : V.H Q = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => V.supp.2.2 a) h)
      have h2 : N Q = 0 := Finsupp.notMem_support_iff.mp (mt (fun a => hs a) h)
      have h3 : E Q = 0 := Finsupp.notMem_support_iff.mp (by rwa [heq])
      exact Finsupp.mem_support_iff.mp hQ (by simp [G, h1, h2, h3])
    · intro hQ
      have hpos : 0 < E Q := lt_of_le_of_ne (he Q)
        (Finsupp.mem_support_iff.mp (show Q ∈ E.support by rwa [heq])).symm
      exact Finsupp.mem_support_iff.mpr (add_pos_of_nonneg_of_pos
        (sub_nonneg.mpr (V.freeLe hn Q)) hpos).ne'
  obtain ⟨b, ⟨⟨hb, hb'⟩, ha⟩, hmin⟩ := leastParameter V i N E hn he hgs.le
  have hbt : b < t := by
    by_contra! h
    have hpos := ht.trans_le h
    obtain ⟨x, hx, hxb, ha'⟩ := improveParameter hp range V G L b hpos hgs hgn
      (V.segmentAmple hn hamp b hpos hb') ha j hl hsL (hdir V N L E hn hl he heq b h)
    exact hxb.not_ge (hmin ⟨⟨hx, hxb.le.trans hb'⟩, ha'⟩)
  have hle : V.H - c • V.B ≤ N :=
    belowLeFree V.normal (V.real _) (belowAlong M.normalV V.normal V.h V.r V.over
      (realSub hr (realSmul (realCartier hD) c)) (V.shift hh _) hgap) hn
  obtain ⟨l, hallow, hbelow⟩ := ha (ε/2) (half_pos hε)
  refine ⟨l, hallow, belowDescend M.normalV V.normal V.h V.r V.over
    (realSub hr (realSmul (realCartier hD) ε)) (V.shift hh ε)
    (belowMono V hbelow (fun Q => ?_))⟩
  have h1 := hle Q
  have h2 := heB Q
  have h3 : 0 ≤ G Q := hgn Q
  have h4 : 0 ≤ V.B Q := V.bad.2.1 Q
  change (V.H - ε • V.B) Q ≤ (V.H - b • G - (ε/2) • V.B) Q
  simp only [G, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h1 h3 ⊢
  have h5 := mul_le_mul_of_nonneg_left h1 ht.le
  have h6 := mul_le_mul_of_nonneg_left h2 ht.le
  linarith only [h5, h6, mul_le_mul_of_nonneg_right hbt.le h3,
    congrArg (fun x : ℝ => x * V.B Q) ht']

theorem belowMultiple {g : Modification Y A.S} {P : Divisor Y}
    (hb : Below A g i P) (m : ℕ) (hm : i ∣ m) : Below A g m P := by
  obtain ⟨j, rfl⟩ := hm
  intro Z hz a E b hc
  obtain ⟨_, ⟨s, hs, rfl⟩, hne, h⟩ := hb _ hz a E b hc
  refine ⟨g.pull s ^ j, ⟨s^j, by rw [mul_comm, mul_smul]; exact imagePow hs j,
    map_pow _ _ _⟩, pow_ne_zero _ hne, ?_⟩
  rw [map_pow, ord, Scheme.ord_pow]
  push_cast
  unfold ord at h
  linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) j) h]

end BCHM.Comparison
end
end
