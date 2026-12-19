module

public import BCHM.Session2.ResolutionProduct
public import BCHM.Session2.GraphShift
import BCHM.Session2.Joint
import BCHM.Session2.LocalOrders
import BCHM.Session2.Residues
import BCHM.Session2.Uniform
import BCHM.Session3.Frames
import BCHM.Session1.Restriction
import BCHM.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison of log discrepancies on the graph of the ample model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Comparison
variable {k : Type u} [Field k] {X W : Variety k} {n : ℕ} {A : Setup k n}
    {M : Envelope A} {D D' : Divisor A.X} {G G' : Divisor M.T} {c c' : ℚ}

/-- The difference of two principal corrections uses the same field identification. -/
theorem Envelope.transfer.sub (h : M.transfer D c G) (h' : M.transfer D' c' G') :
    M.transfer (D-D') (c-c') (G-G') := by
  obtain ⟨d, x, s, hd, hx, hs, ht⟩ := h
  obtain ⟨e, y, t, he, hy, hr, hu⟩ := h'
  change Principal _ (M.field s) at ht
  change Principal _ (M.field t) at hu
  have ht0 := (map_ne_zero _).mp hu.1
  have hinv := Session1.restrict_inv hr ht0
  refine ⟨d*e, x^e * (y⁻¹)^d, s^e * (t⁻¹)^d, Nat.mul_pos hd he, ?_,
    restrictMul (restrictPow hs _) (restrictPow hinv _), ?_⟩
  · have hi : Principal (-(e • (D' - (c' : ℝ) • A.P))) y⁻¹ := by
      simpa using principalZPow hy (-1)
    rw [Rat.cast_sub, sub_smul, sub_sub_sub_comm, smul_sub, mul_smul,
      smul_comm d e (D - (c : ℝ) • A.P), mul_smul, sub_eq_add_neg, ← smul_neg]
    exact principalMul (principalPow hx _) (principalPow hi _)
  · change Principal _ (M.field _)
    have hi : Principal (-(e • (G' - (c' : ℝ) • M.H))) (M.field t)⁻¹ := by
      simpa using principalZPow hu (-1)
    rw [map_mul, map_pow, map_pow, map_inv₀, Rat.cast_sub, sub_smul, sub_sub_sub_comm,
      smul_sub, mul_smul, smul_comm d e (G - (c : ℝ) • M.H), mul_smul,
      sub_eq_add_neg, ← smul_neg]
    exact principalMul (principalPow ht _) (principalPow hi _)

/-- Positive slopes preserve effectivity because the principal correction
itself occurs in the restricted system of that weight. -/
theorem Envelope.transfer.effective (h : M.transfer D c G) (hc : 0 < c) (hD : 0 ≤ D) :
    0 ≤ G := by
  obtain ⟨d,f,s,hd,hf,hs,hg⟩ := h
  change Principal _ (M.field s) at hg
  have hs0 := (map_ne_zero _).mp hg.1
  let q := (d : ℚ) * c
  have hq : 0 < q := mul_pos (by positivity) hc
  have hle : -(d • (D - (c : ℝ) • A.P)) ≤ (q : ℝ) • A.P := by
    unfold q
    rw [Rat.cast_mul, Rat.cast_natCast, mul_smul, Nat.cast_smul_eq_nsmul, smul_sub, neg_sub]
    exact sub_le_self _ (nsmul_nonneg hD _)
  have him : s ∈ Image A.ν ((q : ℝ) • A.P) :=
    ⟨f, fun x => localMono hle (negativeLocal hf x),hs⟩
  intro E
  have ho := rationalOrder M E q hq s him hs0
  rw [← hg.2 E] at ho
  simp only [q, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.sub_apply, smul_eq_mul,
    Rat.cast_mul, Rat.cast_natCast] at ho
  change 0 ≤ G E
  apply nonneg_of_mul_nonneg_right _ (by positivity : (0 : ℝ) < d)
  linarith only [ho]

/-- Push the change of canonical frame down through a modification. -/
theorem canonicalPush [IsAlgClosed k] (a : Modification W X)
    (hw : IsNormal W.S) (hx : IsNormal X.S) {K : Divisor X} {L : Divisor W}
    (hL : IsCanonical L) (hp : PushesTo a L K) : IsCanonical K := by
  obtain ⟨J,hJ⟩ := canonicalExists X hx
  obtain ⟨N,⟨hN,hp'⟩,_⟩ := canonicalLift a hx hw J hJ
  obtain ⟨s,hs,hs'⟩ := canonicalFrames hw L N hL hN
  obtain ⟨t,rfl⟩ := a.pull.surjective s
  have he : Principal (K-J) t := by
    refine ⟨(map_ne_zero_iff _ a.pull.injective).mp hs, fun P => ?_⟩
    obtain ⟨E, hE, _⟩ := a.primeOver hx P
    rw [← a.ord_pull hx hw E P hE, ← hs', Finsupp.sub_apply, Finsupp.sub_apply,
      hp P E hE, hp' P E hE]
  have hk := hJ.changeFrame he
  rw [add_comm J, sub_add_cancel] at hk
  exact hk

/-- Pulling the two corrected equations to the graph cancels the
principal part, even when the target polarization is only real Cartier. -/
theorem Envelope.transfer.graph (h : M.transfer D c G)
    {P : Divisor A.S} {PV H J : Divisor M.V}
    (hr : Restriction A.ν.ι A.P P) (hp : PullsTo (Resolution.compose M.r M.μ) P PV)
    (hh : PullsTo M.π M.H H) (hj : PullsTo M.π G J) :
    ∃ (B : Divisor A.S) (B' : Divisor M.V), Restriction A.ν.ι D B ∧
      PullsTo (Resolution.compose M.r M.μ) B B' ∧ J = B' - (c : ℝ) • (PV-H) := by
  obtain ⟨d,f,s,hd,hf,hs,hg⟩ := h
  change Principal _ (M.field s) at hg
  obtain ⟨L,hl,_⟩ := principalExists s ((map_ne_zero _).mp hg.1)
  let B := (d : ℝ)⁻¹ • L + (c : ℝ) • P
  have hB : Principal (d • (B - (c : ℝ) • P)) s := by
    unfold B
    rw [add_sub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
    exact hl
  have hb := correctedRestriction hr hd c hf hB hs
  obtain ⟨i, hi, _, hi', _⟩ := id hb
  let r := Resolution.compose M.r M.μ
  obtain ⟨B', hb', _⟩ := pullbackExists A.ν.normal M.normalV r B (realOfIndex B i hi hi')
  refine ⟨B,B',hb,hb',?_⟩
  have h₁ := correctedEquation r A.ν.normal hb' hp c hB
  have h₂ := correctedEquation M.π M.normal hj hh c hg
  have eq : M.π.pull (M.field s) = r.pull s := by
    rw [← M.r.pull_comp M.μ r rfl s]
    exact RingEquiv.apply_symm_apply _ _
  rw [eq] at h₂
  ext E
  have he := (h₂.2 E).trans (h₁.2 E).symm
  simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, nsmul_eq_mul] at he ⊢
  linarith only [mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) he]

theorem Envelope.transfer.graphBound {B : Divisor A.X}
    (h : M.transfer (A.K.K + A.L.divisor + B) c G) (hc : 0 ≤ c) (hb : B ≤ A.B)
    {P : Divisor A.S} {PV H J R : Divisor M.V}
    (hr : Restriction A.ν.ι A.P P) (hp : PullsTo (Resolution.compose M.r M.μ) P PV)
    (hh : PullsTo M.π M.H H) (hj : PullsTo M.π G J) (he : 0 ≤ PV-H)
    (hR : PullsTo (Resolution.compose M.r M.μ) (A.R.K+A.Δ) R) : J ≤ R := by
  obtain ⟨F,F',hf,hf',rfl⟩ := h.graph hr hp hh hj
  have hu := restrictionSub A.adj.2.2.2 hf
  have hn : 0 ≤ A.K.K + A.L.divisor + A.B - (A.K.K + A.L.divisor + B) :=
    sub_nonneg.mpr (add_le_add_right hb _)
  have hle : 0 ≤ A.R.K + A.Δ - F := by
    intro Q
    have hl : Local (A.K.K + A.L.divisor + A.B - (A.K.K + A.L.divisor + B))
        (A.ν.ι Q.val) 1 := .inr fun P _ => by simpa [ord] using hn P
    simpa [ord] using restrictionOrder A.normalX A.ν.ι Q 1 one_ne_zero hl (restrictUnit _) hu
  refine (sub_le_self _ (smul_nonneg (by exact_mod_cast hc) he)).trans ?_
  exact fun E => sub_nonneg.mp ((coeffSub (hR E) (hf' E)).nonneg A.ν.normal hle)

/-- A real Cartier subboundary dominated on a common model by a klt
log canonical divisor has positive log discrepancies. -/
theorem kltOnGraph [IsAlgClosed k] (M : Envelope A)
    {K Λ : Divisor M.T} {KV J R : Divisor M.V}
    (hk : IsCanonical KV) (hz : PushesTo M.μ KV M.KZ) (ht : PushesTo M.π KV K)
    (hs : SubPair K Λ) (hj : PullsTo M.π (K+Λ) J) (hc : RCartier J)
    (hR : PullsTo (Resolution.compose M.r M.μ) (A.R.K+A.Δ) R)
    (hle : J ≤ R) : Klt K Λ := by
  have hj' : PullsTo M.π (K+Λ) (KV + (J-KV)) := by rwa [add_comm KV, sub_add_cancel]
  apply Klt.descends hs M.π M.normalV ht hj'
  intro Y hy a
  let r := Resolution.compose M.r M.μ
  let g := Resolution.compose r a
  have hc' : a.f ≫ r.f = g.f := rfl
  have hv : PushesTo r KV A.R.K :=
    PushesTo.compose rfl A.ν.normal M.crepant.2.2.2.1.1 M.crepant.2.1 hz
  obtain ⟨L,⟨hl,ha⟩,_⟩ := canonicalLift a M.normalV hy KV hk
  obtain ⟨N,hn,hg,hn'⟩ := A.klt.2.2 Y hy g
  have he : N = L := (canonicalLift g A.ν.normal hy A.R.K A.klt.1.2.1).unique
    ⟨hn,hg⟩ ⟨hl,PushesTo.compose hc' A.ν.normal M.normalV hv ha⟩
  subst N
  refine ⟨L,hl,ha,fun E => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hn' E
  have hd'' := (pullCoeffComposite hc' A.ν.normal M.normalV A.klt.1.2.2 hR E d).mpr hd
  obtain ⟨e,he⟩ := coeffExists a E hc
  rw [add_comm KV,sub_add_cancel]
  exact ⟨e,he,lt_of_le_of_lt
    (sub_nonneg.mp ((coeffSub hd'' he).nonneg M.normalV (sub_nonneg.mpr hle))) hd'⟩

end BCHM.Comparison
end
