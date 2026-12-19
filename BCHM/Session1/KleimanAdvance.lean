module

public import BCHM.Session1.KleimanUniform
public import BCHM.Session1.KleimanWeight
public import BCHM.Session1.KleimanStep
import BCHM.Session1.KleimanChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Descent from an ample twist. The hypothesis on the induction
step concerns two new divisors, both of which still dominate an
ample class on all finite parametrized curves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session1.Kleiman
variable {k : Type u} [Field k] {X : Variety k} {D H T G : Divisor X}

def Uniform (D : Divisor X) : Prop :=
  ∃ (H : Divisor X) (d : ℕ), AmpleCartier (toBase X) H ∧ 0 < d ∧
    ∀ C : Curve X, AlgebraicGeometry.IsFinite C.f → weight C H ≤ d * weight C D

lemma bounds {a b r c d m : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hc : c ≤ r*b) (hd : 0 < d) (hm : 0 < m) (x y : ℝ) (hy : 0 ≤ y)
    (h : y ≤ d*x) :
    y ≤ d*((a : ℝ)*x + b*y)-a*y ∧
    y ≤ d*((m : ℝ)*(r*((a : ℝ)*x + b*y)-c*y)) := by
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (hy.trans h) (by positivity)
  have hdb : (1 : ℝ) ≤ d*(b : ℝ) := by exact_mod_cast Nat.mul_pos hd hb
  have hma : (1 : ℝ) ≤ (m : ℝ)*r*a := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hm hr) ha
  have hrc : (c : ℝ) ≤ (r : ℝ)*b := by exact_mod_cast hc
  constructor
  · calc
      y ≤ (d*(b : ℝ))*y := le_mul_of_one_le_left hy hdb
      _ ≤ d*((a : ℝ)*x + b*y)-a*y := by
        linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) a)]
  · calc
      y ≤ d*x := h
      _ ≤ (d : ℝ) * ((m*r*(a : ℝ))*x) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hma) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_assoc (m : ℝ),mul_assoc (m : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right hrc hy]

variable (hx : IsNormal X.S)
include hx

lemma rechoose (h : Uniform D) :
    ∃ (K : Divisor X) (d : ℕ), BB.AffineSystem K ∧ 0 ≤ K ∧ 0 < d ∧
      ∀ C : Curve X, AlgebraicGeometry.IsFinite C.f → weight C K ≤ d * weight C D := by
  obtain ⟨H,d,hh,hd',h⟩ := h
  obtain ⟨w,hw,hs⟩ := BB.affinePower (base_iso k) hh
  obtain ⟨K,hK,h₀,he⟩ := affine_effective hs
  refine ⟨K,w*d,hK,h₀,Nat.mul_pos hw hd',fun C hf => ?_⟩
  rw [weight_equivalent hx C he hK.1 hs.1,weight_natural hx C hh.1,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h C hf) (by positivity)

theorem descent (hpX : IsHProjective X.toSpec) (N : ℕ) (hd : Cartier D) (h : Uniform D)
    (remove : ∀ (T K : Divisor X), BB.AffineSystem T → 0 ≤ T → BB.AffineSystem K →
      0 ≤ K → ∀ (a d r c : ℕ), 0 < a → 0 < d → 0 < r → 0 < c → N*d*c < r*a →
      Uniform (d • T-a • K) → (∀ m : ℕ, 0 < m → Uniform (m • (r • T-c • K))) →
      AmpleCartier (toBase X) (r • T-c • K)) :
    AmpleCartier (toBase X) D := by
  obtain ⟨H,d,hh,h₀,hp,hb⟩ := rechoose hx h
  let S (a b : ℕ) := AmpleCartier (toBase X) (a • D + b • H)
  have hs : ∃ b, S 1 b := by
    obtain ⟨b,hb⟩ := start_system hx hd hh
    exact ⟨b,by unfold S; rw [one_smul]; exact ample_of_system hb⟩
  suffices ∃ a, 0 < a ∧ S a 0 by
    obtain ⟨a,ha,h⟩ := this
    unfold S at h
    rw [zero_smul,add_zero] at h
    exact ample_root hd ha h
  apply untwist S N d hs
  intro a b ha hb' hT r c hr hrc hgap
  obtain ⟨w,hw,ht⟩ := BB.affinePower (base_iso k) hT
  obtain ⟨T,ht',ht₀,e⟩ := affine_effective ht
  let K := w • H
  have hk : BB.AffineSystem K := hh.power hw
  have hk₀ : 0 ≤ K := smul_nonneg (Nat.zero_le w) h₀
  have eq : LinEq (r • T-c • K) (w • ((r*a) • D + (r*b-c) • H)) := by
    obtain ⟨t,he⟩ := multiple_equivalent e r
    refine ⟨t,?_⟩
    have hv : w • ((r*a) • D + (r*b-c) • H) + c • K =
        r • w • (a • D+b • H) := by
      unfold K
      ext P
      simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_sub hrc,Nat.cast_mul]
      ring
    rw [sub_sub,add_comm (c • K),hv]
    exact he
  have hq := cartier_add (multiple_cartier D hd (r*a)) (multiple_cartier H hh.1 (r*b-c))
  refine ample_root hq hw (equivalent_ample ?_ (multiple_cartier _ hq w) eq)
  by_cases hcz : c = 0
  · rw [hcz,zero_smul,sub_zero]
    exact ample_of_system (ht'.power hr)
  have hc := Nat.pos_of_ne_zero hcz
  have hbounds (m : ℕ) (hm : 0 < m) (C : Curve X) (hf : AlgebraicGeometry.IsFinite C.f) :
      weight C K ≤ weight C (d • T-a • K) ∧
      weight C K ≤ d*weight C (m • (r • T-c • K)) := by
    have heq : weight C T = a*((w : ℝ)*weight C D) + b*weight C K := by
      rw [weight_equivalent hx C e ht'.1 ht.1,weight_natural hx C hT.1,
        weight_sum hx C (multiple_cartier D hd a) (multiple_cartier H hh.1 b),
        weight_natural hx C hd,weight_natural hx C hh.1]
      unfold K
      rw [weight_natural hx C hh.1]
      ring
    have he (j l : ℕ) : weight C (j • T-l • K) =
        (j : ℝ)*(a*((w : ℝ)*weight C D)+b*weight C K) - l*weight C K := by
      rw [weight_sub hx C (multiple_cartier T ht'.1 j) (multiple_cartier K hk.1 l),
        weight_natural hx C ht'.1,weight_natural hx C hk.1,heq]
    have hg : Cartier (r • T-c • K) := by
      rw [sub_eq_add_neg]
      exact cartier_add (multiple_cartier _ ht'.1 r) (cartier_neg (multiple_cartier _ hk.1 c))
    rw [weight_natural hx C hg,he,he]
    refine bounds ha hb' hr hrc hp hm _ _ (weight_positive hx C hpX (ample_of_system hk) hf).le ?_
    unfold K
    rw [weight_natural hx C hh.1,mul_left_comm (d : ℝ)]
    exact mul_le_mul_of_nonneg_left (hb C hf) (by positivity)
  exact remove T K ht' ht₀ hk hk₀ a d r c ha hp hr hc hgap
    ⟨K,1,ample_of_system hk,one_pos,fun C hf => by simpa using (hbounds 1 one_pos C hf).1⟩
    (fun m hm => ⟨K,d,ample_of_system hk,hp,fun C hf => (hbounds m hm C hf).2⟩)

end BCHM.Session1.Kleiman
end
