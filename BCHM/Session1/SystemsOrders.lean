module

public import BCHM.Types.Systems
public import BCHM.Session1.Linear
public import BCHM.Divisors
public import Mathlib.Tactic.Linarith

/-! Coefficients on one fixed model and comparison of system orders. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory BCHM.Session1
open scoped Classical
universe u

namespace BCHM.Bounded

variable {k : Type u} [Field k] {X W : Variety k} {a : Modification W X} {E : Prime W}
  {D G K B : Divisor X} {d g : ℝ}

theorem qCartierReal (h : QCartier D) : RCartier D := by
  obtain ⟨n, hn, hc⟩ := h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr := realSmul (realCartier hc) (n : ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul] at hr

theorem coeffZero (a : Modification W X) (E : Prime W) : PullbackCoeff a 0 E 0 :=
  ⟨⊤, 0, 0, 0, trivial, fun i => Fin.elim0 i, by simp, by simp⟩

theorem coeffLinear (h : PullbackCoeff a D E d) (h' : PullbackCoeff a G E g) (t : ℝ) :
    PullbackCoeff a (D + t • G) E (d + t*g) := by
  obtain ⟨V, m, c, f, hv, hf, hd, hd'⟩ := h
  obtain ⟨U, n, b, s, hu, hs, hg, hg'⟩ := h'
  refine ⟨V ⊓ U, m+n, Fin.append c (fun i => t * b i), Fin.append f s,
    ⟨hv, hu⟩, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [hf, hs]
  · intro P hP
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hd P hP.1, hg P hP.2]
    simp [Fin.sum_univ_add, Finset.mul_sum, mul_assoc]
  · rw [hd', hg']
    simp [Fin.sum_univ_add, Finset.mul_sum, mul_assoc]

theorem coeffAdd (h : PullbackCoeff a D E d) (h' : PullbackCoeff a G E g) :
    PullbackCoeff a (D + G) E (d + g) := by simpa using coeffLinear h h' 1

theorem coeffSmul (h : PullbackCoeff a D E d) (t : ℝ) :
    PullbackCoeff a (t • D) E (t*d) := by simpa using coeffLinear (coeffZero a E) h t

theorem coeffSum {ι : Type*} (s : Finset ι) {R : ι → Divisor X} {x : ι → ℝ}
    (h : ∀ i, PullbackCoeff a (R i) E (x i)) :
    PullbackCoeff a (∑ i ∈ s, R i) E (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using coeffZero a E
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact coeffAdd (h i) ih

theorem coeffPrincipal {f : X.F} (h : Principal D f) :
    PullbackCoeff a D E (ord E (a.pull f)) :=
  ⟨⊤, 1, fun _ => 1, fun _ => f, trivial, fun _ => h.1,
    fun P _ => by simpa using h.2 P, by simp⟩

theorem coeffSource (hx : IsNormal X.S) (hw : IsNormal W.S) (hc : RCartier D)
    (h : PullbackCoeff a D E d) (P : Prime X) (he : a.f E.val = P.val) :
    d = D P := by
  obtain ⟨F, hF, _, hp⟩ := pullbackExists hx hw a D hc
  exact ((pullbackCoeffUnique hx hw a E D hc).unique h (hF E)).trans (hp P E he)

theorem coeffNonneg (hx : IsNormal X.S) (hw : IsNormal W.S) (hc : RCartier D)
    (he : 0 ≤ D) (h : PullbackCoeff a D E d) : 0 ≤ d := by
  obtain ⟨F, hF, _, _⟩ := pullbackExists hx hw a D hc
  rw [(pullbackCoeffUnique hx hw a E D hc).unique h (hF E)]
  exact effectivePullback a hx hw D F hc he hF E

theorem MarkOrder.nonneg (hx : IsNormal X.S) (hw : IsNormal W.S) {M : Mark X}
    (h : MarkOrder a E M d) : 0 ≤ d := by
  obtain ⟨b, hb, ⟨f, hf, hf0, rfl⟩, _⟩ := h
  obtain ⟨F, hF, _⟩ := principalExists f hf0
  have hc : Cartier F := fun _ => ⟨⊤, f, trivial, hf0, fun P _ => hF.2 P⟩
  refine coeffNonneg hx hw (realAdd (qCartierReal M.rational) (realCartier hc)) ?_
    (coeffAdd hb (coeffPrincipal hF))
  intro P
  rw [Finsupp.add_apply, hF.2]
  exact M.effective f hf hf0 P

theorem MarkOrder.unique (hx : IsNormal X.S) (hw : IsNormal W.S) {M : Mark X}
    (h : MarkOrder a E M d) (h' : MarkOrder a E M g) : d = g := by
  obtain ⟨b, hb, hs⟩ := h
  obtain ⟨c, hc, ht⟩ := h'
  obtain rfl := (pullbackCoeffUnique hx hw a E M.G (qCartierReal M.rational)).unique hb hc
  exact hs.unique ht

theorem rationalCoeff (hx : IsNormal X.S) (hw : IsNormal W.S) (hc : QCartier D)
    (h : PullbackCoeff a D E d) : ∃ t : ℚ, d = t := by
  have hr := qCartierReal hc
  obtain ⟨m, hm, hcart⟩ := hc
  obtain ⟨V, f, hv, hf, he⟩ := hcart (a.f E.val)
  have h' : PullbackCoeff a (m • D) E (ord E (a.pull f)) :=
    ⟨V, 1, fun _ => 1, fun _ => f, hv, fun _ => hf, fun P hp => by simpa using he P hp, by simp⟩
  have h'' := coeffSmul h' (m : ℝ)⁻¹
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity : (m : ℝ) ≠ 0),
    one_smul] at h''
  refine ⟨(m : ℚ)⁻¹ * ord E (a.pull f), ?_⟩
  rw [(pullbackCoeffUnique hx hw a E D hr).unique h h'']
  push_cast
  rfl

theorem rationalDisc (h : RationalPair K B) (hw : IsNormal W.S)
    (hd : LogDiscrepancy a K B E d) : ∃ t : ℚ, d = t := by
  obtain ⟨L, ⟨_, _, _, _, hL⟩, _, he⟩ := hd
  obtain ⟨q, hq⟩ := rationalCoeff h.1.1.1 hw h.2.2 he
  obtain ⟨z, hz, _⟩ := hL E
  refine ⟨1 + z - q, ?_⟩
  push_cast
  rw [hz] at hq
  linarith

theorem MarkOrder.rational (hx : IsNormal X.S) (hw : IsNormal W.S) {M : Mark X}
    (h : MarkOrder a E M d) : ∃ t : ℚ, d = t := by
  obtain ⟨b, hb, ⟨f, _, _, rfl⟩, _⟩ := h
  obtain ⟨t, rfl⟩ := rationalCoeff hx hw M.rational hb
  exact ⟨t + ord E (a.pull f), by push_cast; rfl⟩

theorem TestSystems.decrease {n : ℕ} {M : Fin n → Mark X} {s : Bool}
    {v w : Fin n → ℝ} (ht : TestSystems K B M w s) (hx : IsNormal X.S)
    (hle : v ≤ w) : TestSystems K B M v s := by
  intro T hT g F
  obtain ⟨δ, x, hδ, hx', hs⟩ := ht T hT g F
  refine ⟨δ, x, hδ, hx', ?_⟩
  have hsum : ∑ i, v i * x i ≤ ∑ i, w i * x i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) ((hx' i).nonneg hx hT)
  cases s
  · exact hsum.trans hs
  · exact hsum.trans_lt hs

theorem discPositive (h : KltPair K B) (hw : IsNormal W.S)
    (a : Modification W X) (E : Prime W) :
    ∃ d : ℝ, 0 < d ∧ LogDiscrepancy a K B E d := by
  obtain ⟨L, hL, hp, hlt⟩ := h.2.2 W hw a
  obtain ⟨d, hd, hd'⟩ := hlt E
  exact ⟨1 + L E - d, sub_pos.mpr hd', L, hL, hp, by simpa using hd⟩

theorem discSub (h : LogDiscrepancy a K B E d) (h' : PullbackCoeff a D E g) :
    LogDiscrepancy a K (B + D) E (d-g) := by
  obtain ⟨L, hL, hp, he⟩ := h
  refine ⟨L, hL, hp, ?_⟩
  rw [← add_assoc, sub_sub_eq_add_sub, add_sub_right_comm]
  exact coeffAdd he h'

theorem discUnique [IsAlgClosed k] (h : SubPair K B) (hw : IsNormal W.S)
    (hd : LogDiscrepancy a K B E d) (hg : LogDiscrepancy a K B E g) : d = g := by
  obtain ⟨L, hL, hp, he⟩ := hd
  obtain ⟨L', hL', hp', he'⟩ := hg
  obtain rfl := (canonicalLift a h.1 hw K h.2.1).unique ⟨hL, hp⟩ ⟨hL', hp'⟩
  have heq := (pullbackCoeffUnique h.1 hw a E _ h.2.2).unique he he'
  linarith

theorem kltSubLC (h : KltPair K B) : LC K B := by
  refine ⟨h.2.1, h.1, fun _ hw a E => ?_⟩
  obtain ⟨d, hd, h'⟩ := discPositive h hw a E
  exact ⟨d, h', hd.le⟩

end BCHM.Bounded
end
end
