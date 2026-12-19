module

public import BCHM.Basic
public import BCHM.Divisors
public import BCHM.Session2.DilutionCharts
public import BCHM.Session2.DilutionParameters
public import BCHM.Session2.DilutionRegular
public import BCHM.Session2.DilutionSmooth
public import BCHM.Session2.DilutionDescent
public import BCHM.Session2.DilutionDlt
public import BCHM.Session2.DilutionTrace
public import BCHM.Session2.DilutionTotal
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.GStepsSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Perturbing by free systems

The §3.2 argument in the manuscript, including the log smooth instances of
Tanaka's perturbation theorem used in §§20–22. Section representatives are
compared by principal divisors in the same function field.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Dilution

variable {k : Type u} [Field k] {X W U : Variety k}
attribute [local instance] Variety.scalars

structure FreeSystem (X : Variety k) where
  D : Divisor X
  cartier : Cartier D
  V : Submodule k X.F
  finite : Module.Finite k V
  sections : ∀ s ∈ V, IsSection D ⊤ 1 s
  free : ∀ x : X.S, ∃ s ∈ V, GeneratesAt D 1 s x

def ReducedSNC (R : Divisor X) : Prop :=
  (∀ P, R P = 0 ∨ R P = 1) ∧ ∀ x, SNCAt R x

-- @proof pre:jetBound | 595 | hard
/-- Vanishing orders of nonzero sections of a finite generated system at
closed points of a smooth variety admit a single upper bound. The same
statement applied to each stratum gives the bound for restricted sections. -/
theorem boundedOrder [IsAlgClosed k] (hx : Smooth X.toSpec) (M : FreeSystem X) :
    ∃ b : ℕ, ∀ s ∈ M.V, s ≠ 0 → ∀ x : X.S, IsClosed ({x} : Set X.S) →
      ∀ t : X.F, LocalEquation M.D x t → ∃ z : X.S.presheaf.stalk x,
        algebraMap (X.S.presheaf.stalk x) X.S.functionField z = t*s ∧
        z ∉ IsLocalRing.maximalIdeal _ ^ b := by
  have := M.finite
  exact sectionOrderBound hx M.D M.cartier M.V M.sections

-- @proof pre:frobenius | 605 | hard
/-- In a regular local ring a product of order at most b on the parameter
stratum survives modulo the q-th powers of the parameters after raising it
to the indicated power and multiplying by the boundary monomial. -/
theorem parameterSurvival {A : Type u} [CommRing A] [IsRegularLocalRing A]
    {p d : ℕ} [CharP A p] (hp : p.Prime) (hd : ringKrullDim A = d)
    (u : Fin d → A) (hu : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal A)
    (S : Finset (Fin d)) (b e : ℕ) (hb : 0 < b) (h : A)
    (hh : h ∉ Ideal.span (u '' (S : Set (Fin d))) + IsLocalRing.maximalIdeal A ^ (b+1)) :
    (∏ i ∈ S, u i)^(p^e-1) * h^((p^e-1)/b) ∉
      Ideal.span (Set.range fun i => u i ^ (p^e)) := by
  have hq : p^e - 1 + 1 = p^e := Nat.sub_add_cancel (Nat.one_le_pow e p hp.pos)
  simpa only [hq] using parameterSurvivalAux hd u hu S b (p^e-1) h hh

def PointOrderBound (R D : Divisor X) (b : ℕ) : Prop :=
  ∀ x : X.S, IsClosed ({x} : Set X.S) →
    let A := X.S.presheaf.stalk x
    let ι := algebraMap A X.S.functionField
    let I := Ideal.span {s : A | ∃ P : Prime X, R P = 1 ∧ x ∈ P.locus ∧
      LocalEquation P.divisor x (ι s)}
    ∃ h : A, LocalEquation D x (ι h) ∧ h ∉ I + IsLocalRing.maximalIdeal A ^ (b+1)

-- @proof pre:dvrTrace | 613 | research
/-- A bound on the order along every parameter stratum yields the Frobenius
discrepancy inequality at every divisorial valuation for every q = p^e. -/
theorem divisorialTraceBound [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Smooth X.toSpec) (K R D : Divisor X) (hk : IsCanonical K)
    (hr : ReducedSNC R) (hd : Cartier D) (he : 0 ≤ D) (b : ℕ) (hb : 0 < b)
    (h : PointOrderBound R D b) (hw : IsNormal W.S) (a : Modification W X)
    (E : Prime W) (d v : ℝ) (ha : LogDiscrepancy a K R E d)
    (hv : PullbackCoeff a D E v) (e : ℕ) :
    (((p^e-1)/b : ℕ) : ℝ) * v ≤ ((p^e-1 : ℕ) : ℝ) * d := by
  have : Fact p.Prime := ⟨hp⟩
  have hX : Graphs.Regular X := fun x => (hr.2 x).1
  have := X.compact
  obtain ⟨x,hx',hxc⟩ := isClosed_closure.exists_closed_singleton
    (Set.singleton_nonempty (a.f E.val)).closure
  have hspec : a.f E.val ⤳ x := specializes_iff_mem_closure.mpr hx'
  obtain ⟨hreg,m,t,hm,ht,j,hj,heq⟩ := hr.2 x
  obtain ⟨z,hz,hz'⟩ := h x hxc
  obtain ⟨S,hS,hy⟩ := boundaryProduct R hr.1 x t j hj heq
  let := X.stalkScalars x
  have : CharP (X.S.presheaf.stalk x) p := CharP.of_ringHom_of_ne_zero
    (algebraMap k (X.S.presheaf.stalk x)) p hp.ne_zero
  apply monomialOrder hX.normal hw a E K R D hk d v ha hv x hspec t hm ht e _ _ z hy hz
  apply parameterSurvival hp hm t ht S b e hb z
  intro he'
  have hle : Ideal.span (t '' (S : Set (Fin m))) ≤ Ideal.span (branchEquations R x) := by
    apply Ideal.span_mono
    rintro _ ⟨i,hi,rfl⟩
    exact hS i hi
  exact hz' (sup_le_sup hle (le_refl (IsLocalRing.maximalIdeal _ ^ (b+1))) he')

-- @proof eq:trace-est | 592 | research
/-- For a fixed finite list of free systems and any requested number of
members, one can choose all sections to avoid the generic boundary strata
with at most dim X members through any point. Their total order is bounded
by b times log discrepancy, with b independent of those numbers. -/
theorem simultaneousAverage [IsAlgClosed k] {p d n : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Smooth X.toSpec) (hd : topologicalKrullDim X.S = d)
    (K R : Divisor X) (hk : IsCanonical K) (hr : ReducedSNC R) (M : Fin n → FreeSystem X) :
    ∃ b : ℕ, 0 < b ∧ ∀ N : Fin n → ℕ, ∃ D : (i : Fin n) → Fin (N i) → Divisor X,
      (∀ i j, 0 ≤ D i j ∧ ∃ s ∈ (M i).V, Principal (D i j - (M i).D) s) ∧
      (∀ Z : Set X.S, Stratum R Z → ∀ i j, ¬ Z ⊆ support (D i j)) ∧
      (∀ x : X.S, ∑ i, ((Finset.univ : Finset (Fin (N i))).filter
        fun j => x ∈ support (D i j)).card ≤ d) ∧
      ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
        (δ v : ℝ), LogDiscrepancy a K R E δ →
        PullbackCoeff a (∑ i, ∑ j, D i j) E v → v ≤ (b : ℝ) * δ := by
  have hX : Graphs.Regular X := fun x => (hr.2 x).1
  have hn := hX.normal
  have hbound (i : Fin n) := by
    have := (M i).finite
    exact systemPointBound hn R hr.2 (M i).D (M i).cartier (M i).V (M i).sections
  choose r S hS using hbound
  obtain ⟨T,hT⟩ := stratumPoints R
  let b := Finset.univ.sup r + 1
  have hb : 0 < b := Nat.succ_pos _
  refine ⟨b*(d+1), Nat.mul_pos hb (Nat.succ_pos _), fun N => ?_⟩
  let I := Σ i : Fin n, Fin (N i)
  let good (i : I) (A : Divisor X) : Prop :=
    0 ≤ A ∧ (∃ s ∈ (M i.1).V, Principal (A-(M i.1).D) s) ∧
      (∀ x ∈ S i.1, x ∉ support A) ∧ (∀ x ∈ T, x ∉ support A)
  have chooseA (i : I) (F : Finset X.S) : ∃ A, good i A ∧ ∀ x ∈ F, x ∉ support A := by
    obtain ⟨A,hA,hs,ha⟩ := avoidFinite hn (M i.1).D (M i.1).cartier (M i.1).V
      (M i.1).sections (M i.1).free (S i.1 ∪ T ∪ F)
    exact ⟨A,⟨hA,hs,fun x h => ha x (by simp [h]),fun x h => ha x (by simp [h])⟩,
      fun x h => ha x (by simp [h])⟩
  obtain ⟨A,hA,hinc⟩ := boundedIncidence hd good chooseA
  refine ⟨fun i j => A ⟨i,j⟩, fun i j => ⟨(hA ⟨i,j⟩).1,(hA ⟨i,j⟩).2.1⟩,?_,?_,?_⟩
  · intro Z hZ i j hsub
    obtain ⟨x,hx,hxZ⟩ := hT Z hZ
    exact (hA ⟨i,j⟩).2.2.2 x hx (hsub hxZ)
  · intro x
    have h := hinc x
    change ((Finset.univ : Finset (Σ i : Fin n, Fin (N i))).filter
      fun i => x ∈ support (A i)).card ≤ d at h
    rw [← Finset.univ_sigma_univ,Finset.filter_sigma,Finset.card_sigma] at h
    exact h
  intro W hw a E δ v hδ hv
  have hpos : 0 ≤ δ := by
    obtain ⟨L,hL,hpush,hpull⟩ := hδ
    have hsub : SubPair K R := ⟨hn,hk,realCartierOnRegular hn hX _⟩
    have hr1 (P) : R P ≤ 1 := by rcases hr.1 P with h|h <;> simp [h]
    obtain ⟨t,ht,hle,_⟩ := crossingBound K R hsub hr.2 hr1 a hw L hL hpush E
    linarith only [hle,ht.unique hpull hn]
  have hcar (i : I) : Cartier (A i) := by
    obtain ⟨s,_,hs⟩ := (hA i).2.1
    have hc : Cartier (A i - (M i.1).D) :=
      fun x => ⟨⊤,s,trivial,hs.1,fun P _ => hs.2 P⟩
    simpa only [sub_add_cancel] using Session1.cartier_add hc (M i.1).cartier
  have hsum : (∑ i, A i) = ∑ i, ∑ j, A ⟨i,j⟩ := Fintype.sum_sigma A
  rw [← hsum] at hv
  refine totalEstimate hn a E A hcar v δ hv hpos b d (hinc _) (fun i w hw' => ?_)
  obtain ⟨s,hs,hpr⟩ := (hA i).2.1
  have hpoint : PointOrderBound R (A i) b := by
    intro x hx'
    obtain ⟨z,hz,hz'⟩ := hS i.1 (A i) s hs hpr (hA i).2.2.1 x hx'
    have hle : r i.1 ≤ b+1 :=
      (Finset.le_sup (f := r) (Finset.mem_univ i.1)).trans (by unfold b;omega)
    exact ⟨z,hz,fun h => hz' (sup_le_sup (le_refl (Ideal.span (branchEquations R x)))
      (Ideal.pow_le_pow_right hle) h)⟩
  exact limitBound hp hb (divisorialTraceBound hp hx K R (A i) hk hr (hcar i)
    (hA i).1 b hb hpoint hw a E δ w hδ hw')

def QLinEq (D H : Divisor X) : Prop :=
  ∃ m : ℕ, 0 < m ∧ LinEq (m • D) (m • H)

def FreeRational (D : Divisor X) : Prop :=
  ∃ (m : ℕ) (M : FreeSystem X), 0 < m ∧ M.D = m • D

def NoNewPlaces (K B G : Divisor X) : Prop :=
  ∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T),
    LogDiscrepancy a K (B+G) E 0 → LogDiscrepancy a K B E 0

private theorem smoothPerturbationCore [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Smooth X.toSpec) (K B R H : Divisor X)
    (hr : ReducedSNC R) (hb : SubLC K B) (hle : B ≤ R) (hh : FreeRational H)
    (c : ℚ) (hc : 0 < c) (P : Finset X.S) :
    ∃ G : Divisor X, 0 ≤ G ∧ RationalDiv G ∧ QLinEq G ((c : ℝ) • H) ∧
      LC K (R + (2 : ℝ) • G) ∧ SubLC K (B+G) ∧ NoNewPlaces K B G ∧
      (∀ Z : Set X.S, Stratum R Z → ¬ Z ⊆ support G) ∧
      (Klt K B → Klt K (B+G)) ∧ ∀ x ∈ P, x ∉ support G := by
  obtain ⟨m, M, hm, hM⟩ := hh
  have hk := hb.1.2.1
  obtain ⟨d, hdim, _⟩ := hk
  obtain ⟨b, hbp, hall⟩ :=
    simultaneousAverage hp hx hdim K R hb.1.2.1 hr (fun _ : Fin 1 => M)
  obtain ⟨r, N, hrp, hrb, he⟩ := averageMultiplicities m b hm hbp c hc
  obtain ⟨D, hD, havoid, hinc, hbound⟩ := hall (fun _ => N + P.card*d)
  obtain ⟨u, hu, hp⟩ := thinMembers P N d (D 0) (fun j => (hD 0 j).1)
    (by simpa only [Fin.sum_univ_one] using hinc)
  let A (j) := D 0 (u j)
  let S := ∑ j, A j
  let G := (r : ℝ)⁻¹ • S
  have hs : 0 ≤ S := Finset.sum_nonneg fun j _ => (hD 0 (u j)).1
  have hg : 0 ≤ G := smul_nonneg (by positivity : 0 ≤ (r : ℝ)⁻¹) hs
  obtain ⟨hq, hl⟩ := averagePrincipal M.D H M.cartier m hM N r hrp c he A
    (fun i => by obtain ⟨t, _, ht⟩ := (hD 0 (u i)).2; exact ⟨t, ht⟩)
  have hr0 : 0 ≤ R := by
    intro P
    rcases hr.1 P with h | h <;> simp [h]
  have hcar := realCartierOnRegular hb.1.1 (fun x => (hr.2 x).1)
  have hpert := perturbByBound K B R S hb hle hr0 hs hcar b r hbp hrb (by
    intro T ht a E δ v hδ hv
    obtain ⟨w, hw, _⟩ := pullbackCoeffUnique hb.1.1 ht a E (∑ j, D 0 j) (hcar _)
    have h := hw.add_smul hv (-1)
    rw [neg_one_smul, ← sub_eq_add_neg, neg_one_mul, ← sub_eq_add_neg] at h
    have hle := sub_nonneg.mp (h.nonneg hb.1.1 (sub_nonneg.mpr hu))
    exact hle.trans (hbound T ht a E _ _ hδ (by simpa only [Fin.sum_univ_one] using hw)))
  exact ⟨G, hg, hq, ⟨r, hrp, hl⟩, hpert.1, hpert.2.1, hpert.2.2.1,
    avoidStrataOfSum R A _ (fun Z hz j => havoid Z hz 0 (u j)), hpert.2.2.2, hp _⟩

-- @proof TanP | 9495 | research
/-- For a semiample rational class on a smooth projective model, one can
represent twice any positive rational multiple effectively while retaining
log canonicity of the reduced SNC pair. Halving creates no new lc places
for the original log smooth subboundary, and preserves sub-klt if present. -/
theorem smoothPerturbation [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (hx : Smooth X.toSpec) (hpr : IsHProjective X.toSpec) (K B R H : Divisor X)
    (hr : ReducedSNC R) (hb : SubLC K B) (hle : B ≤ R) (hh : FreeRational H)
    (c : ℚ) (hc : 0 < c) :
    ∃ G : Divisor X, 0 ≤ G ∧ RationalDiv G ∧ QLinEq G ((c : ℝ) • H) ∧
      LC K (R + (2 : ℝ) • G) ∧ SubLC K (B+G) ∧ NoNewPlaces K B G ∧
      (∀ Z : Set X.S, Stratum R Z → ¬ Z ⊆ support G) ∧
      (Klt K B → Klt K (B+G)) := by
  obtain ⟨G, hg, hq, hlin, hr', hb', hn, hs, hk, _⟩ :=
    smoothPerturbationCore hp hx K B R H hr hb hle hh c hc ∅
  exact ⟨G, hg, hq, hlin, hr', hb', hn, hs, hk⟩

private theorem push_of_pull (a : Modification W X)
    (hx : IsNormal X.S) (hw : IsNormal W.S) (D : Divisor X) (G : Divisor W)
    (hd : RCartier D) (hp : PullsTo a D G) : PushesTo a G D := by
  obtain ⟨G', hg, _, hg'⟩ := pullbackExists hx hw a D hd
  have he : G = G' := Finsupp.ext fun E =>
    (pullbackCoeffUnique hx hw a E D hd).unique (hp E) (hg E)
  exact he.symm ▸ hg'

private theorem principalPull (a : Modification W X) (D : Divisor X) (G : Divisor W)
    (f : X.F) (hd : Principal D f) (hg : Principal G (a.pull f)) :
    RCartier D ∧ PullsTo a D G := by
  constructor
  · refine ⟨1, fun _ => 1, fun _ => D, fun _ x =>
      ⟨⊤, f, trivial, hd.1, fun P _ => hd.2 P⟩, by simp⟩
  · intro E
    refine ⟨⊤, 1, fun _ => 1, fun _ => f, trivial, fun _ => hd.1, ?_, ?_⟩
    · intro P _
      simpa using hd.2 P
    · simpa using hg.2 E

private theorem pull_sub_sum (a : Modification W X)
    {D : Divisor X} {G : Divisor W} (hp : PullsTo a D G)
    {ι : Type*} (c : ι → ℝ) (A : ι → Divisor X) (B : ι → Divisor W)
    (h : ∀ i, PullsTo a (A i) (B i)) (s : Finset ι) :
    PullsTo a (D - ∑ i ∈ s, c i • A i) (G - ∑ i ∈ s, c i • B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (c i • A i),
      add_comm (c i • B i), ← sub_sub, ← sub_sub]
    simpa only [neg_smul, sub_eq_add_neg] using
      pullbackLinear a _ _ _ _ ih (h i) (-c i)

-- @proof pre:pullback | 11980 | hard
/-- When two representatives upstairs differ by a real sum of principal
divisors and the original one comes from downstairs, the new one is the
actual pullback of its pushforward, including at exceptional primes. -/
theorem pullbackAfterPush [IsAlgClosed k] (a : Modification W X)
    (hx : IsNormal X.S) (hw : IsNormal W.S)
    (D : Divisor X) (G J : Divisor W) (hd : RCartier D) (hp : PullsTo a D G)
    (he : RLinEq G J) : ∃ H : Divisor X, PushesTo a J H ∧ RLinEq D H ∧ PullsTo a H J := by
  obtain ⟨r, c, A, hf, hdecomp⟩ := he
  choose f hf using hf
  have hdown : ∀ i, ∃ D' : Divisor X, Principal D' (a.pull.symm (f i)) := by
    intro i
    exact (principalExists _ ((map_ne_zero _).mpr (hf i).1)).exists
  choose B hb using hdown
  have hrel : ∀ i, RCartier (B i) ∧ PullsTo a (B i) (A i) := by
    intro i
    exact principalPull a _ _ _ (hb i) (by simpa using hf i)
  have hj : J = G - ∑ i, c i • A i := by rw [← hdecomp, sub_sub_cancel]
  refine ⟨D - ∑ i, c i • B i, ?_, ⟨r, c, B, fun i => ⟨_, hb i⟩, sub_sub_cancel _ _⟩, ?_⟩
  · intro P E hE
    rw [hj, Finsupp.sub_apply, Finsupp.sub_apply, Finset.sum_apply', Finset.sum_apply',
      push_of_pull a hx hw D G hd hp P E hE]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.smul_apply, Finsupp.smul_apply,
      push_of_pull a hx hw _ _ (hrel i).1 (hrel i).2 P E hE]
  · rw [hj]
    exact pull_sub_sum a hp c B A (fun i => (hrel i).2) _

private theorem dltRational [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ U.S) (K : Divisor X) (S : Finset X.S)
    (A : Divisor X) (ha : Generated π A) (C : Divisor X) (hc : Dlt K C)
    (n : ℕ) (hn : 0 < n) :
    ∃ J : Divisor X, 0 ≤ J ∧ RCartier J ∧ QCartier J ∧ RationalDiv J ∧
      RelLinEq π J ((n : ℝ) • A) ∧ LC K (C+J) ∧ ∀ x ∈ S, x ∉ support J := by
  have hx := hc.1.2.1.1
  obtain ⟨D, V, hd, hl, hf, hs, hgen⟩ := movingSystem hx ha
  obtain ⟨W, a, L, E, R, hsm, hsub, hlc, hpush, hpull, hle, _, hr⟩ :=
    resolveBoundary hp hc.1.2.1 hc.1.2
  obtain ⟨H, hh, hch⟩ := hd.pull hx a
  obtain ⟨V', hv', hs', hf'⟩ := pullSystem a hx hh V hs hgen
  have hfree : FreeRational H :=
    ⟨1, ⟨H, hch, V', hv', hs', hf'⟩, Nat.one_pos, (one_smul ℕ H).symm⟩
  choose x hx' using Resolution.surjective a
  obtain ⟨G, hg, hq, ⟨m, hm, hm'⟩, _, hsg, _, _, _, havoid⟩ :=
    smoothPerturbationCore hp hsm L E R H hr hlc hle hfree n (by exact_mod_cast hn) (S.image x)
  rw [Rat.cast_natCast] at hm'
  obtain ⟨J, hj, hjq, hjl, hjc, hjp⟩ := descendRational hx hsub.1
    (Session1.realSmul (Session1.realCartier hd) (n : ℝ)) (scalePull hh (n : ℝ)) hg hq m hm hm'
  obtain ⟨hj', hrel⟩ := relativeCorrection hd hl m n hm hjl
  have hsub' : SubPair K (C+J) :=
    ⟨hx, hc.1.2.1.2.1, by rw [← add_assoc]; exact Session1.realAdd hc.1.2.1.2.2 hjc⟩
  have hp' : PullsTo a (K+(C+J)) (L+(E+G)) := by
    simpa only [add_assoc, one_smul] using pullbackLinear a _ _ _ _ hpull hjp 1
  refine ⟨J, hj, hjc, hj', hjq, hrel, ⟨add_nonneg hc.1.1 hj,
    (subLcCrepant a hsub' hsg.1 hpush hp').mpr hsg⟩, ?_⟩
  intro y hy
  have h := havoid (x y) (Finset.mem_image_of_mem _ hy)
  rwa [Graphs.pull_support_eq hx hsub.1 hj' hj hjp, Set.mem_preimage, hx'] at h

-- @proof pre:dilution | 582 | research
/-- Relative semiample perturbations of a dlt pair admit effective representatives
preserving dlt, the old floor and all lc centres throughout a prescribed bounded
interval. No new lc places occur. Rational semiample inputs admit rational output. -/
theorem dltPerturbation [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (K B D : Divisor X)
    (h : Dlt K B) (hd : Semiample π D) (c : ℚ) (hc : 0 < c) :
    ∃ G : Divisor X, 0 ≤ G ∧ RelLinEq π G D ∧
      (SemiampleQ π D → RationalDiv G) ∧
      (∀ Z : Set X.S, Stratum B Z → ¬ Z ⊆ support G) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ (c : ℝ) →
        Dlt K (B + t • G) ∧ NoNewPlaces K B (t • G) ∧
        (∀ P : Prime X, (B + t • G) P = 1 ↔ B P = 1) := by
  obtain ⟨S, hs⟩ := stratumPoints B
  let T := 2 * (c : ℝ)
  have ht : 0 < T := by positivity
  obtain ⟨G, he, hr, hl, hend, havoid, hq⟩ :=
    dltEndpoint S T ht B D h hd (dltRational hp π K S)
  refine ⟨G, he, hl, hq, ?_, fun t ht0 htc => ?_⟩
  · intro Z hZ hsub
    obtain ⟨x, hx, hz⟩ := hs Z hZ
    exact havoid x hx (hsub hz)
  have hlt : t / T < 1 := by
    rw [div_lt_one ht]
    have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
    unfold T
    linarith
  have hh := interpolate K B (T • G) h (smul_nonneg ht.le he) (Session1.realSmul hr T)
    hend.1 (.inr hend) (t/T) (div_nonneg ht0 ht.le) hlt
  rw [smul_smul, div_mul_cancel₀ _ ht.ne'] at hh
  exact hh

-- @proof pre:subklt | 11965 | research
/-- On a normal quasi-projective variety a positive real combination of free
rational classes has an effective real linearly equivalent representative
preserving a fixed sub-klt pair. Rational weights give rational equivalence. -/
theorem subKltPerturbation [IsAlgClosed k] {p n : ℕ} [CharP k p] (hp : p.Prime)
    (K B : Divisor X) (hb : SubPair K B) (hk : Klt K B)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (D : Fin n → Divisor X)
    (hd : ∀ i, FreeRational (D i)) :
    ∃ G : Divisor X, 0 ≤ G ∧ RLinEq G (∑ i, w i • D i) ∧ Klt K (B+G) ∧
      ((∀ i, ∃ q : ℚ, w i = q) → RationalDiv G ∧ QLinEq G (∑ i, w i • D i)) := by
  apply combineWeights K B hb hk D w hw
  intro i C hC hkC c hc
  obtain ⟨W, a, L, E, R, hsm, hsub, hlc, hpush, hpull, hle, _, hr⟩ :=
    resolveBoundary hp hC (kltSubLC hC hkC)
  have hlt := (kltCrepant a hC hsub hpush hpull).mp hkC
  obtain ⟨m, M, hm, he⟩ := hd i
  obtain ⟨A, ha, hca⟩ := M.cartier.pull hC.1 a
  have := M.finite
  obtain ⟨V, hv, hs, hf⟩ := pullSystem a hC.1 ha M.V M.sections M.free
  let H := (m : ℝ)⁻¹ • A
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hfree : FreeRational H := by
    refine ⟨m, ⟨A, hca, V, hv, hs, hf⟩, hm, ?_⟩
    change A = m • ((m : ℝ)⁻¹ • A)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hm0]
  have hde : (m : ℝ)⁻¹ • M.D = D i := by
    rw [he, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hm0]
  have hD : RCartier (D i) := hde ▸
    Session1.realSmul (Session1.realCartier M.cartier) (m : ℝ)⁻¹
  have hH : PullsTo a (D i) H := by
    have h := scalePull ha (m : ℝ)⁻¹
    rwa [hde] at h
  obtain ⟨G, hg, hq, ⟨r, hrp, hlin⟩, _, hsg, _, _, hkg, _⟩ :=
    smoothPerturbationCore hp hsm L E R H hr hlc hle hfree c hc ∅
  obtain ⟨J, hj, hjq, hjl, hjc, hjp⟩ := descendRational hC.1 hsub.1
    (Session1.realSmul hD (c : ℝ)) (scalePull hH (c : ℝ)) hg hq r hrp hlin
  have hsub' : SubPair K (C+J) :=
    ⟨hC.1, hC.2.1, by rw [← add_assoc]; exact Session1.realAdd hC.2.2 hjc⟩
  have hp' : PullsTo a (K+(C+J)) (L+(E+G)) := by
    simpa [add_assoc] using pullbackLinear a _ _ _ _ hpull hjp 1
  exact ⟨J, hj, hjc, (kltCrepant a hsub' hsg.1 hpush hp').mpr (hkg hlt), hjq, r, hrp, hjl⟩

end BCHM.Dilution
end
end
