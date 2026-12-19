module

public import BCHM.Types.Systems
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


/-! Numerical identities for the incidence construction. The moving
incidence part of each column is integral. It may introduce new prime
components only with integral coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Incidence
variable {k : Type u} [Field k] {X Y U : Variety k} {π : Y.S ⟶ U.S}
    {K B : Divisor X} {J Θ : Divisor Y} {n N : ℕ}
    {D : Fin n → Divisor Y} {G : Fin n → Divisor X}

theorem fractions (hK : IsCanonical K) (hJ : IsCanonical J) (hf : Fractions B (K+B) G)
    (h : ∀ Q : Prime Y,
      (∃ P : Prime X, Θ Q = B P ∧ ∀ i, ∃ t : ℤ, D i Q = N*G i P + t) ∨
      (Θ Q = 0 ∧ ∀ i, ∃ t : ℤ, D i Q = t)) :
    Fractions Θ (J+Θ) D := by
  intro a z Q
  obtain ⟨u,hu⟩ := integralCanonical hJ Q
  rcases h Q with ⟨P,hQ,hP⟩|⟨hQ,hP⟩
  · obtain ⟨v,hv⟩ := integralCanonical hK P
    choose t ht using hP
    let r := a*(u-v) + ∑ i, z i * t i
    have he : (a • (J+Θ) + ∑ i, z i • D i) Q =
        (a • (K+B) + ∑ i, (z i * (N:ℤ)) • G i) P + (r:ℝ) := by
      simp only [Finsupp.add_apply,Finsupp.smul_apply,zsmul_eq_mul,Finset.sum_apply',
        hu,hv,hQ,ht,r,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_sum,
        mul_add,Finset.sum_add_distrib,mul_assoc]
      ring
    rw [he,Int.fract_add_intCast,hQ]
    exact hf _ _ P
  choose t ht using hP
  have he : (a • (J+Θ) + ∑ i, z i • D i) Q = ((a*u + ∑ i, z i * t i : ℤ):ℝ) := by
    simp [Finsupp.smul_apply,zsmul_eq_mul,Finset.sum_apply',hu,hQ,ht]
  rw [he,hQ,Int.fract_intCast]

theorem completion {δ : ℚ} {v w : Fin n → ℚ} (hN : 0 < N) (hδ : 0 < δ)
    (he : ∑ i, w i * v i = δ)
    (hD : ∀ i, QRel π (D i) (((N*v i/δ:ℚ):ℝ) • (-(J+Θ))))
    (hl : LC J (Θ+∑ i, ((w i:ℝ)/N) • D i)) :
    Completion π J (Θ+∑ i, ((w i:ℝ)/N) • D i) := by
  have hsum : ∑ i, ((w i:ℝ)/N) * ((N*v i/δ:ℚ):ℝ) = 1 := by
    have he' : ∑ i, (w i:ℝ)*(v i:ℝ) = (δ:ℝ) := by exact_mod_cast he
    have h₁ : (N:ℝ) ≠ 0 := by positivity
    have h₂ : (δ:ℝ) ≠ 0 := by positivity
    calc
      _ = ∑ i, (w i:ℝ)*(v i:ℝ)/δ := Finset.sum_congr rfl fun i _ => by
        push_cast
        field_simp
      _ = 1 := by rw [← Finset.sum_div,he',div_self h₂]
  have ht : J+(Θ+∑ i, ((w i:ℝ)/N) • D i) ∈ rationalTwists π := by
    have hs : ∑ i, ((w i:ℝ)/N) • (D i-((N*v i/δ:ℚ):ℝ) • (-(J+Θ))) ∈
        rationalTwists π := by
      refine (rationalTwists π).sum_mem fun i _ => ?_
      rw [← Rat.cast_natCast (α := ℝ),← Rat.cast_div]
      exact rationalScale (hD i)
    simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,hsum,one_smul,
      sub_neg_eq_add] at hs
    rwa [← add_assoc,add_comm]
  have hq : QCartier (J+(Θ+∑ i, ((w i:ℝ)/N) • D i)) := by
    obtain ⟨m,hm,hc,_⟩ := ht
    exact ⟨_,hm,hc⟩
  exact ⟨Computing.rationalBoundary hl.2.1.2.1 hq,hl,by unfold QRel; rw [sub_zero]; exact ht⟩


/-- A row on the product differs from the fixed part by at most
the indicated fraction of its discrepancy. The constant uses only
the degree and the dimension, not the number of columns. -/
theorem estimate_factor {l : ℕ} (hn : l*(l+1)*(2*l+1) < N)
    {δ : ℝ} (hd : 0 ≤ δ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*(l:ℝ)+1)
    (v : Fin n → Fin N → ℝ)
    (hle : ∀ i j, v i j ≤ l*δ)
    (S : Finset (Fin n × Fin N)) (hs : S.card ≤ l+1)
    (hs' : ∀ i j, v i j ≠ 0 → (i,j) ∈ S) :
    ∑ i, w i/N * ∑ j, v i j ≤ ((l:ℝ)*(l+1)*(2*l+1))/N * δ := by
  let f : Fin n × Fin N → ℝ := fun t => w t.1/N * v t.1 t.2
  have hn' : (l:ℝ)*(l+1)*(2*l+1) < N := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hn'
  have hs₁ : (S.card:ℝ) ≤ l+1 := by exact_mod_cast hs
  have he : ∑ i, w i/N * ∑ j, v i j = ∑ t ∈ S, f t := by
    rw [Finset.sum_subset (Finset.subset_univ S) (f := f) (fun t _ h => by
      have hh : v t.1 t.2 = 0 := by_contra fun h' => h (hs' _ _ h')
      simp [f,hh]),Fintype.sum_prod_type]
    simp only [f,Finset.mul_sum]
  rw [he]
  calc
    _ ≤ ∑ _t ∈ S, (2*(l:ℝ)+1)/N * (l*δ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      exact (mul_le_mul_of_nonneg_left (hle _ _) (div_nonneg (hw t.1).1 hn₀.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hw _).2 hn₀.le) (by positivity))
    _ ≤ ((l:ℝ)+1) * ((2*l+1)/N * (l*δ)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs₁ (by positivity)
    _ = ((l:ℝ)*(l+1)*(2*l+1))/N * δ := by ring

theorem estimate {l : ℕ} (hn : l*(l+1)*(2*l+1) < N)
    {δ : ℝ} (hd : 0 ≤ δ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*(l:ℝ)+1)
    (v : Fin n → Fin N → ℝ)
    (hle : ∀ i j, v i j ≤ l*δ)
    (S : Finset (Fin n × Fin N)) (hs : S.card ≤ l+1)
    (hs' : ∀ i j, v i j ≠ 0 → (i,j) ∈ S) :
    ∑ i, w i/N * ∑ j, v i j ≤ δ := by
  have hn' : (l:ℝ)*(l+1)*(2*l+1) < N := by exact_mod_cast hn
  have hn₀ : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hn'
  exact (estimate_factor hn hd w hw v hle S hs hs').trans
    (mul_le_of_le_one_left hd ((div_le_one hn₀).mpr hn'.le))

theorem coefficientBound {l : ℕ} (hn : l*(l+1)*(2*l+1) < N)
    {δ a : ℝ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 2*(l:ℝ)+1)
    (r : Fin n → ℝ) (v : Fin n → Fin N → ℝ)
    (ha : ∑ i, w i * r i ≤ a) (hd : 0 ≤ δ)
    (hle : ∀ i j, v i j ≤ l*δ)
    (S : Finset (Fin n × Fin N)) (hs : S.card ≤ l+1)
    (hs' : ∀ i j, v i j ≠ 0 → (i,j) ∈ S) :
    ∑ i, w i/N * (N*r i + ∑ j, v i j) ≤ a + δ := by
  have hn₀ : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)).ne'
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,div_mul_cancel₀ _ hn₀]
  exact add_le_add ha (estimate hn hd w hw v hle S hs hs')

end BCHM.Bounded.Incidence
end
