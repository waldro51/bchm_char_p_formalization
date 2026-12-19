module

public import BCHM.Session3.GStepsResidualSystem
import BCHM.Session5.Vertices
import BCHM.Session4.ExRationalLC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fractional bounds on the normalized floor and adjunction of
a selected average. The index of a branch is determined by its
bare different and is independent of the chosen marks. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Inversion Session4 Session5
variable {k : Type u} [Field k] {X : Variety k} {P : Prime X}
    {N : PrimeNormalization P} {K D : Divisor X} {L Θ H : Divisor N.T}
    {p n : ℕ}

theorem add_different (h : IsDifferent N K 0 L Θ)
    (hz : D P = 0) (hr : ProperRestriction N.ν D H) :
    IsDifferent N K D L (Θ+H) := by
  obtain ⟨_,J,hJ,hres,h⟩ := h
  exact ⟨hz,J,hJ,hres,by simpa only [add_zero,one_smul,add_assoc] using add_proper h hr 1⟩

private theorem index_fract (m : ℕ) (hm : 0 < m) (x : ℝ)
    (h : ∃ z : ℤ, m*x = (z:ℝ)) : Int.fract x ≤ 1 - 1 / (m:ℝ) := by
  obtain ⟨z,hz⟩ := h
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he : (z:ℝ) - m * (⌊x⌋:ℝ) < m := by
    rw [← hz,← mul_sub]
    simpa only [mul_one,Int.fract] using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hm'
  have he' : z - (m:ℤ)*⌊x⌋ < m := by exact_mod_cast he
  have he'' : (z:ℝ) - m * (⌊x⌋:ℝ) ≤ m - 1 := by
    exact_mod_cast (show z - (m:ℤ)*⌊x⌋ ≤ (m:ℤ)-1 by omega)
  rw [← hz,← mul_sub] at he''
  apply (mul_le_mul_iff_right₀ hm').mp
  rw [mul_sub (m:ℝ) 1,mul_one,mul_div_cancel₀ _ hm'.ne']
  exact he''

variable [IsAlgClosed k] [CharP k p]

private theorem common_index (hp : p.Prime) (hd : InRange p X)
    (h : Plt K P.divisor) (hf : QFactorial X) (h0 : IsDifferent N K 0 L Θ)
    (Q : Prime N.T) {m : ℕ} (hm : 0 < m) (hΘ : Θ Q = 1-1/(m:ℝ))
    (he : 0 ≤ D) (hi : IntegralDiv D) (hz : D P = 0)
    (hpr : ProperRestriction N.ν D H) :
    ∃ z : ℤ, m * H Q = (z:ℝ) := by
  obtain ⟨j,l,hj,hΘ',hc,_⟩ :=
    markedDifferent hp hd K D h hf he hz N L Θ (Θ+H) h0 (add_different h0 hz hpr) Q
  have heq : m = j := by
    rw [hΘ,sub_right_inj,one_div,one_div,inv_inj] at hΘ'
    exact_mod_cast hΘ'
  subst j
  choose z hz' using hi
  refine ⟨∑ R ∈ D.support, (l R : ℤ) * z R,?_⟩
  rw [Finsupp.add_apply,add_right_inj] at hc
  rw [hc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  simp [hz']

theorem fractions (hp : p.Prime) (hd : InRange p X)
    (h : Plt K P.divisor) (hf : QFactorial X) (h0 : IsDifferent N K 0 L Θ)
    (hL : IsCanonical L) {R : Fin n → Divisor X} {S : Fin n → Divisor N.T}
    (hr : ∀ i, 0 ≤ R i ∧ IntegralDiv (R i) ∧ R i P = 0 ∧ ProperRestriction N.ν (R i) (S i)) :
    Fractions Θ (L+Θ) S := by
  intro b z Q
  obtain ⟨m,hm,hΘ,-⟩ := branchIndex hp hd K h hf N L Θ h0 Q
  obtain ⟨_,_,_,_,hcoeff⟩ := hL
  obtain ⟨t,ht,-⟩ := hcoeff Q
  choose a ha using fun i => common_index hp hd h hf h0 Q hm hΘ (hr i).1
    (hr i).2.1 (hr i).2.2.1 (hr i).2.2.2
  rw [hΘ]
  refine index_fract m hm _ ⟨b * ((m:ℤ) * (t+1)-1) + ∑ i, z i * a i,?_⟩
  simp only [Finsupp.add_apply,Finset.sum_apply',Finsupp.smul_apply,zsmul_eq_mul,ht,hΘ,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_sum]
  rw [mul_add,Finset.mul_sum]
  congr 1
  · have hne : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    ring
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm,ha]

theorem plt_dlt (h : Plt K D)
    (snc : ∀ R : Prime X, ∃ V : X.S.Opens, R.val ∈ V ∧ ∀ x ∈ V, SNCAt D x) :
    Dlt K D := by
  choose V hV hsnc using snc
  refine ⟨h.1,⨆ R, V R,fun x hx => ?_,fun Y hy a E he => ?_⟩
  · obtain ⟨R,hR⟩ := Opens.mem_iSup.mp hx
    exact hsnc R x hR
  · by_cases hc : Order.coheight (a.f E.val) = 1
    · exact Opens.mem_iSup.mpr ⟨⟨_,hc⟩,hV _⟩
    exact (lt_irrefl _ (h.2 Y hy a E hc 0 he)).elim

theorem bare_rational (hp : p.Prime) (hd : InRange p X)
    (h : Plt K P.divisor) (hf : QFactorial X) (h0 : IsDifferent N K 0 L Θ)
    (hk : KltPair L Θ) : RationalPair L Θ := by
  have hrat : RationalDiv Θ := by
    intro Q
    obtain ⟨m,hm,hΘ,-⟩ := branchIndex hp hd K h hf N L Θ h0 Q
    exact ⟨1-1/(m:ℚ),by simpa using hΘ⟩
  exact ⟨hk,hrat,rationalCartierOfReal hk.1.2.2 (ratAdd (ratOfCanonical hk.1.2.1) hrat)⟩

end BCHM.Graphs.SystemGap
end
