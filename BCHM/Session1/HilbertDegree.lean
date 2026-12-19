module

public import BCHM.Session1.HilbertLower
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Dimension and positivity of the Hilbert polynomial. -/
@[expose] public noncomputable section
open Filter Stacks.HilbertFunction.PolynomialQuotient
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session1
attribute [local instance] Variety.scalars
namespace Series
open Polynomial

private lemma on_integers {p : ℚ → Prop} (h : ∀ᶠ n : ℕ in atTop, p (n : ℚ)) :
    ∀ᶠ n : ℤ in atTop, p (n : ℚ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N : ℤ)] with n hn
  have he : (n.toNat : ℚ) = (n : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n))
  rw [← he]
  exact hN _ (by omega)

private lemma compare {P Q : Polynomial ℚ}
    (h : ∀ᶠ m : ℕ in atTop, 0 ≤ P.eval (m : ℚ) ∧ P.eval (m : ℚ) ≤ Q.eval (m : ℚ)) :
    P.natDegree ≤ Q.natDegree :=
  natDegree_le_natDegree (degree_le_of_eventually_le P Q
    (on_integers (p := fun t => 0 ≤ P.eval t) (h.mono fun _ he => he.1))
    (on_integers (p := fun t => P.eval t ≤ Q.eval t) (h.mono fun _ he => he.2)))

private lemma natDegree_stride (P : Polynomial ℚ) {a : ℕ} (ha : 0 < a) :
    (P.comp (Polynomial.X * C (a : ℚ))).natDegree = P.natDegree := by
  have hc : C (a : ℚ) ≠ 0 := C_ne_zero.mpr (by positivity)
  rw [natDegree_comp,natDegree_mul X_ne_zero hc,natDegree_X,natDegree_C,add_zero,mul_one]

theorem polynomial_degree {P : Polynomial ℚ} {f : ℕ → ℕ} {a b n r c d : ℕ}
    (h : ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) = f m)
    (ha : 0 < a) (hb : 0 < b)
    (hlo : ∀ m : ℕ, (m+1)^n ≤ f (m*a))
    (hhi : ∀ m : ℕ, 0 < m → f (m*b) ≤ r*(m*c+d+1)^n) :
    P.natDegree = n ∧ 0 < P.leadingCoeff := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have hp : P ≠ 0 := by
    intro he
    have hpos : 0 < f (N*a) := lt_of_lt_of_le (by positivity) (hlo N)
    have h' := hN (N*a) (Nat.le_mul_of_pos_right N ha)
    rw [he,eval_zero] at h'
    exact hpos.ne' (by exact_mod_cast h'.symm)
  have hnn := leadingCoeff_nonneg_of_eventually_nonneg P (on_integers
    (p := fun t => 0 ≤ P.eval t) (h.mono fun m hm => hm.symm ▸ Nat.cast_nonneg _))
  refine ⟨le_antisymm ?_ ?_,lt_of_le_of_ne hnn (leadingCoeff_ne_zero.mpr hp).symm⟩
  · let L := Polynomial.X*C (c : ℚ) + C (d : ℚ) + 1
    let Q := C (r : ℚ) * L^n
    have hd : L.natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · exact natDegree_mul_le.trans (by simp)
        · simp
      · simp
    have hd' : Q.natDegree ≤ n := by
      apply natDegree_mul_le.trans
      rw [natDegree_C,natDegree_pow,zero_add]
      simpa using Nat.mul_le_mul_left n hd
    rw [← natDegree_stride P hb]
    refine le_trans (compare (Q := Q) ?_) hd'
    filter_upwards [eventually_ge_atTop (N+1)] with m hm
    have he := hN (m*b) ((show N ≤ m by omega).trans (Nat.le_mul_of_pos_right _ hb))
    simp only [eval_comp,eval_mul,eval_X,eval_C,← Nat.cast_mul,he]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    simp only [Q,L,eval_mul,eval_pow,eval_C,eval_add,eval_X,eval_one]
    exact_mod_cast hhi m (by omega)
  · have he : ((Polynomial.X+C 1 : Polynomial ℚ)^n).natDegree = n := by
      rw [natDegree_pow,natDegree_X_add_C,mul_one]
    rw [← natDegree_stride P ha,← he]
    apply compare
    filter_upwards [eventually_ge_atTop N] with m hm
    have h' := hN (m*a) (hm.trans (Nat.le_mul_of_pos_right _ ha))
    simp only [eval_comp,eval_pow,eval_add,eval_mul,eval_X,eval_C,← Nat.cast_mul,h']
    exact ⟨by positivity,by exact_mod_cast hlo m⟩
end Series

variable {k : Type u} [Field k] {X U : Variety k} {H : Divisor X} {π : X.S ⟶ U.S}

theorem sections_hilbert (hx : IsNormal X.S) (hu : IsIso U.toSpec)
    (hπ : ProjectiveOver π) (hc : Cartier H) (ha : Ample π H) {n : ℕ}
    (hd : topologicalKrullDim X.S = n) :
    ∃ P : Polynomial ℚ, P.natDegree = n ∧ 0 < P.leadingCoeff ∧
      ∀ᶠ m : ℕ in atTop, P.eval (m : ℚ) = Module.finrank k (sections H m) := by
  obtain ⟨⟨b,hb,hpow⟩,P,hP⟩ := sections_polynomial hx hu hπ hc ha
  obtain ⟨r,c,d,hb'⟩ := Series.finrank_powers_le (sections_finite hx hu hπ H b)
    (dimension_trdeg hd).le
  obtain ⟨a,ha',hl⟩ := sections_lower hx hu hπ hc ha hd
  have ht := Series.polynomial_degree (f := fun m => Module.finrank k (sections H m))
    hP ha' hb hl (r := r) (c := c) (d := d) (fun m hm => by rw [hpow m hm]; exact hb' m)
  exact ⟨P,ht.1,ht.2,hP⟩

end BCHM.Session1
