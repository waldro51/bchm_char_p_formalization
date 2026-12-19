module

public import BCHM.Session2.TraceOperator
public import BCHM.Session2.TraceStable
import BCHM.Session2.DilutionTrace
import Mathlib.Tactic.Linarith

/-! Application to the Cartier operator of a pair. The order bound at
a prime shows that the trace of the anticanonical twist is regular. -/
@[expose] public noncomputable section
open AlgebraicGeometry
open scoped Classical
universe u
namespace BCHM.Comparison.Frobenius
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Variety k} {n p : ℕ}
  [CharP k p] [Fact p.Prime]
attribute [local instance] Variety.scalars

def twistDiv (K : Frame X n) (Ξ : Divisor X) (q : ℕ) : Divisor X :=
  (1 - (q : ℝ)) • (K.K+Ξ)

theorem twist_negative (K : Frame X n) (Ξ : Divisor X) {q : ℕ} (hq : 0 < q) :
    twistDiv K Ξ q = - ((q-1) • (K.K+Ξ)) := by
  rw [twistDiv,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub hq,Nat.cast_one,← neg_smul,neg_sub]

theorem weight_twist (K : Frame X n) (Ξ : Divisor X) {q : ℕ} (hq : 0 < q) (j : ℕ) :
    weight q j • twistDiv K Ξ q = twistDiv K Ξ (q^j) := by
  rw [twist_negative K Ξ hq,twist_negative K Ξ (pow_pos hq _),smul_neg,
    ← mul_smul,weight_mul q j hq]

theorem regularTrace (hx : IsNormal X.S) (K : Frame X n) (Ξ : Divisor X)
    (hΞ : 0 ≤ Ξ) (e : ℕ) (x : X.S) (b : X.F) (hb : Local (twistDiv K Ξ (p^e)) x b) :
    Local 0 x (operator K p e b) := by
  by_cases hg : operator K p e b = 0
  · exact .inl hg
  have hf : b ≠ 0 := by rintro rfl; exact hg (map_zero _)
  refine .inr fun P hp => ?_
  have hq := pow_pos (Fact.out : p.Prime).pos e
  have h₁ := hb.resolve_left hf P hp
  rw [twist_negative _ _ hq,Finsupp.neg_apply,Finsupp.smul_apply,nsmul_eq_mul,
    Finsupp.add_apply,Nat.cast_sub hq,Nat.cast_one] at h₁
  have h₂ := Dilution.traceOrder hx K P e hf hg (operator_trace K p e b)
  rw [Nat.cast_sub hq,Nat.cast_one] at h₂
  rw [Finsupp.zero_apply,add_zero]
  by_contra! hn
  have ht : ord P (operator K p e b) ≤ -1 := by
    have h' : ord P (operator K p e b) < 0 := by exact_mod_cast hn
    omega
  have hq' : (1:ℝ) ≤ (p^e : ℕ) := by exact_mod_cast hq
  have ht' : (ord P (operator K p e b) : ℝ) ≤ -1 := by exact_mod_cast ht
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ Ξ P from hΞ P),
    mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) (p^e))]

theorem stableIdeal {e : ℕ} (hp : p.Prime) (he : 0 < e)
    (K : Frame X n) (hx : IsNormal X.S) (Ξ : Divisor X)
    (hΞ : 0 ≤ Ξ) (hc : Cartier ((p^e-1) • (K.K+Ξ))) :
    ∃ (I : X.S.IdealSheafData) (N : ℕ),
      (∀ x, (∃ b, Local (twistDiv K Ξ (p^e)) x b ∧ Trace K (p^e) b 1) → x ∉ I.support) ∧
      ∀ j ≥ N, ∀ x : X.S, ∀ f : X.F, InIdeal I x f ↔
        ∃ b, Local (twistDiv K Ξ ((p^e)^j)) x b ∧ Trace K ((p^e)^j) b f := by
  let q := p^e
  let D := twistDiv K Ξ q
  have hq : 0 < q := pow_pos hp.pos e
  have hd : Cartier D := by
    rw [show D = _ from twist_negative K Ξ hq]
    simpa only [neg_one_zsmul] using cartierInt hc (-1)
  let F : ImageMap D q :=
    ⟨operator K p e,hq,operator_mul K p e,regularTrace hx K Ξ hΞ e⟩
  let H (j : ℕ) : ImageMap (weight q j • D) (q^j) :=
    ⟨operator K p (e*j),pow_pos hq _,fun s t => by
      rw [show q^j = p^(e*j) from (pow_mul _ _ _).symm]
      exact operator_mul K p (e*j) s t,fun x b hb => by
      apply regularTrace hx K Ξ hΞ
      rw [pow_mul,← weight_twist K Ξ hq j]
      exact hb⟩
  obtain ⟨I,N,hI,hN⟩ := F.stable H (operator_comp_mul K p e)
    (one_lt_pow₀ hp.one_lt he.ne') hx hd
  refine ⟨I,N,?_,fun j hj x f => ?_⟩
  · rintro x ⟨b,hb,h⟩
    exact hI x ⟨b,hb,(trace_iff K p e _ _).mp h⟩
  rw [hN j hj]
  change (∃ b, Local (weight q j • twistDiv K Ξ q) x b ∧ operator K p (e*j) b = f) ↔ _
  rw [weight_twist K Ξ hq]
  simp only [← trace_iff,pow_mul,q]

end BCHM.Comparison.Frobenius
end
