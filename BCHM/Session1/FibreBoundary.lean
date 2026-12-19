module

public import BCHM.Session1.FibreSharp
import BCHM.Session2.Sections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The effective rational correction. We add a rational multiple of the
principal divisor of the change of Frobenius operator. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct
universe u
namespace BCHM.Session1.Transport
open BCHM.Generic

variable {k L : Type u} [Field k] [Field L] {X : Variety k} {Y : Variety L}

open Comparison

theorem integral_canonical (K : Divisor X) (hk : IsCanonical K) : IntegralDiv K := by
  obtain ⟨n,_,w,_,h⟩ := hk
  intro P
  obtain ⟨m,hm,_⟩ := h P
  exact ⟨m,hm⟩

theorem rational_image (a : FieldMap Y X) (K B : Divisor X) (D : Divisor Y)
    (hk : IntegralDiv K) (hq : RationalDiv B) (hw : a.Weil (K+B) D) : RationalDiv D := by
  intro Q
  obtain ⟨P,e,_,he⟩ := hw Q
  obtain ⟨m,hm⟩ := hk P
  obtain ⟨r,hr⟩ := hq P
  exact ⟨e*(m+r),by simp [he,hm,hr]⟩

lemma boundary (D J : Divisor Y) (hd : QCartier D) (hq : RationalDiv D)
    (hj : IntegralDiv J) (m : ℕ) (hm : 0 < m)
    (b : Y.F) (hb : b ≠ 0)
    (h : ∀ Q : Prime Y, (m : ℝ) * J Q ≤ (ord Q b : ℝ) + m * D Q) :
    ∃ G : Divisor Y, 0 ≤ G ∧ RationalDiv G ∧ QCartier (J+G) ∧
      LinEq (m • D) (m • (J+G)) := by
  obtain ⟨A,hA,_⟩ := principalExists b hb
  let H := D + (m : ℝ)⁻¹ • A
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : m • H = m • D + A := by
    ext Q
    simp only [H,Finsupp.smul_apply,Finsupp.add_apply,nsmul_eq_mul,smul_eq_mul]
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hm'.ne',one_mul]
  refine ⟨H-J,?_,?_,?_,?_⟩
  · intro Q
    change 0 ≤ (H-J) Q
    simp only [H,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hA.2]
    apply nonneg_of_mul_nonneg_right _ hm'
    rw [mul_sub,mul_add,← mul_assoc,mul_inv_cancel₀ hm'.ne',one_mul]
    linarith [h Q]
  · intro Q
    obtain ⟨r,hr⟩ := hq Q
    obtain ⟨j,hj⟩ := hj Q
    exact ⟨r+(m : ℚ)⁻¹*(ord Q b : ℚ)-j,by simp [H,hA.2,hr,hj]⟩
  · rw [add_sub_cancel]
    obtain ⟨n,hn,hc⟩ := hd
    have ca : Cartier A := fun _ => ⟨⊤,b,trivial,hb,fun P _ => hA.2 P⟩
    refine ⟨n*m,mul_pos hn hm,?_⟩
    rw [mul_smul,he,smul_add,smul_comm n m]
    exact cartierAdd (cartierNat hc m) (cartierNat ca n)
  · rw [add_sub_cancel,he]
    refine ⟨b⁻¹,inv_ne_zero hb,fun Q => ?_⟩
    rw [Finsupp.sub_apply,Finsupp.add_apply,hA.2]
    simp [ord,Scheme.ord_inv]


end BCHM.Session1.Transport
end
