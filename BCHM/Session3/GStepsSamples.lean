module

public import BCHM.Session3.GStepsAverage
public import BCHM.Session1.SystemsShift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A real coefficient on a system and fixed rational marks gives
strictly diluted klt averages made of actual members of the system. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Bounded Session1
variable {k : Type u} [Field k] {X Y : Variety k} {n r : ℕ}
    {K B : Divisor X} {M : Fin (n+1) → Mark X}
    {A : Fin (n+1) → Fin r → Divisor X} {w : Fin n → ℚ}
    {t c : ℝ}

private theorem expand (hr : 0 < r) (w : Fin n → ℝ) (c : ℝ)
    (h : ∀ (i : Fin n) j, A i.succ j = (M i.succ).G) :
    ∑ i, ((Fin.cons c w : Fin (n+1) → ℝ) i/r) • ∑ j, A i j =
      (∑ i : Fin n, w i • (M i.succ).G) + (c/r) • ∑ j, A 0 j := by
  rw [Fin.sum_univ_succ,Fin.cons_zero,add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.cons_succ,h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')]

theorem test_of_samples [IsAlgClosed k] (h : RationalPair K B) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ (w i : ℝ)) (hc : 0 ≤ c) (D : Fin r → Divisor X)
    (hD : ∀ i, ∃ f ∈ (M 0).V, Principal (D i - (M 0).G) f)
    (hone : ∀ i : Fin n, (1 : X.F) ∈ (M i.succ).V)
    (hk : KltPair K (B + ((∑ i : Fin n, (w i : ℝ) • (M i.succ).G) + (c/r) • ∑ j, D j))) :
    TestSystems K B M (Fin.cons c (fun i => (w i : ℝ))) true := by
  let A : Fin (n+1) → Fin r → Divisor X := Fin.cons D (fun i _ => (M i.succ).G)
  refine average_test (A := A) h hr ?_ ?_ ?_
  · intro i
    cases i using Fin.cases
    · simpa using hc
    · rename_i i
      simpa using hw i
  · intro i j
    cases i using Fin.cases
    · simpa [A] using hD j
    · rename_i i
      refine ⟨1,hone i,one_ne_zero,fun Q => ?_⟩
      simp [A,ord,Scheme.ord_one]
  · rw [expand (M := M) hr _ _ (by simp [A])]
    simpa only [A,Fin.cons_zero] using hk

theorem test_lower [IsAlgClosed k] (h : RationalPair K B) {u v : Fin n → ℝ}
    {R : Fin n → Mark X} (ht : TestSystems K B R u true) (hle : v ≤ u) :
    TestSystems K B R v false := by
  intro Y hy a E
  obtain ⟨d,v,hd,hv,he⟩ := ht.decrease h.1.1.1 hle Y hy a E
  exact ⟨d,v,hd,hv,le_of_lt he⟩

attribute [local instance] Variety.scalars

/-- Input from free-system averaging, restricted to one rational weight vector. -/
def AdmitsAverages (K B : Divisor X) (M : Fin n → Mark X) : Prop :=
  ∀ v : Fin n → ℚ, (∀ i, 0 ≤ v i) →
    TestSystems K B M (fun i => (v i : ℝ)) false →
      ∃ (r : ℕ) (A : Fin n → Fin r → Divisor X), 0 < r ∧
        (∀ i j, 0 ≤ A i j ∧ (∃ f ∈ (M i).V, Principal (A i j - (M i).G) f) ∧
          RCartier (A i j)) ∧ LC K (B + ∑ i, ((v i : ℝ)/r) • ∑ j, A i j)

theorem samples_of_test [IsAlgClosed k] (h : RationalPair K B)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (ht : 0 < t) (ht' : t < 1)
    (hconst : ∀ i : Fin n, (M i.succ).V = Submodule.span k {1})
    (hs : TestSystems K B M (Fin.cons c (fun i => (w i : ℝ))) false)
    (ha : AdmitsAverages K B M) :
    ∃ (r : ℕ) (D : Fin r → Divisor X), 0 < r ∧
      (∀ j, 0 ≤ D j ∧ ∃ f ∈ (M 0).V, Principal (D j - (M 0).G) f) ∧
      KltPair K (B + t • ((∑ i : Fin n, (w i : ℝ) • (M i.succ).G) + (c/r) • ∑ j, D j)) := by
  obtain ⟨q,hq,hqc⟩ := exists_rat_btwn (mul_lt_of_lt_one_left hc ht')
  have hq0 : 0 < (q : ℝ) := (mul_pos ht hc).trans hq
  let v : Fin (n+1) → ℚ := Fin.cons q w
  have hv (i) : 0 ≤ v i := by
    cases i using Fin.cases
    · simpa [v] using Rat.cast_nonneg.mp hq0.le
    · rename_i i
      simpa [v] using hw i
  obtain ⟨r,A,hr,hA,hl⟩ := ha v hv (hs.decrease h.1.1.1 (by
    intro i
    cases i using Fin.cases <;> simp [v,hqc.le]))
  have he (i : Fin n) (j) : A i.succ j = (M i.succ).G := by
    obtain ⟨f,hf,hf'⟩ := (hA i.succ j).2.1
    rw [hconst] at hf
    have he : A i.succ j - (M i.succ).G = 0 := by
      ext P
      rw [hf'.2,(constantPrincipal _ hf hf'.1).2]
    exact sub_eq_zero.mp he
  let u : Fin (n+1) → ℝ := Fin.cons c (fun i => (w i : ℝ))
  have hu (i) : 0 ≤ u i := by
    cases i using Fin.cases
    · simpa [u] using hc.le
    · rename_i i
      simpa [u] using hw i
  have hu' (i) : t * u i ≤ (v i : ℝ) ∧ (0 < t * u i → t * u i < (v i : ℝ)) := by
    cases i using Fin.cases
    · simpa [u,v] using And.intro hq.le (fun _ : 0 < t*c => hq)
    · rename_i i
      simp only [u,v,Fin.cons_succ]
      have h' := Rat.cast_nonneg (K := ℝ) |>.mpr (hw i)
      exact ⟨mul_le_of_le_one_left h' ht'.le,fun hi =>
        mul_lt_of_lt_one_left (pos_of_mul_pos_right hi ht.le) ht'⟩
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hlt := dilute h (F := fun i => ∑ j, A i j) (w' := fun i => t * (u i/r))
    (fun i => Finset.sum_nonneg fun j _ => (hA i j).1)
    (fun i => realSum _ _ fun j => (hA i j).2.2) hl
    (fun i => mul_nonneg ht.le (div_nonneg (hu i) hr'.le))
    (fun i => by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (hu' i).1 hr'.le)
    (fun i hi => by
      rw [← mul_div_assoc] at hi ⊢
      exact div_lt_div_of_pos_right ((hu' i).2 ((div_pos_iff_of_pos_right hr').mp hi)) hr')
  refine ⟨r,A 0,hr,fun j => ⟨(hA 0 j).1,(hA 0 j).2.1⟩,?_⟩
  rw [← expand hr (fun i => (w i : ℝ)) c he,Finset.smul_sum]
  simp only [smul_smul]
  exact hlt

end BCHM.Graphs.SystemGap
end
