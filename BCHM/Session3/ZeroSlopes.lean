module
public import BCHM.Types.Graphs
public import BCHM.Session5.Vertices
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Numerical choices at a wall with one negative and one numerically
trivial unit component. Keep both and lower every other coefficient. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session3.Zero
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}

theorem rat_prime (P : Prime X) : RationalDiv P.divisor := by
  intro Q
  by_cases e : P = Q
  · exact ⟨1,by simp [Prime.divisor,e]⟩
  exact ⟨0,by simp [Prime.divisor,e]⟩

theorem rat_sub {D G : Divisor X} (h : RationalDiv D) (h' : RationalDiv G) :
    RationalDiv (D-G) := by
  intro Q
  obtain ⟨r,hr⟩ := h Q
  obtain ⟨s,hs⟩ := h' Q
  exact ⟨r-s,by simp [hr,hs]⟩

theorem rat_scale {D : Divisor X} (h : RationalDiv D) (q : ℚ) :
    RationalDiv ((q : ℝ) • D) := by
  intro Q
  obtain ⟨r,hr⟩ := h Q
  exact ⟨q*r,by simp [hr]⟩

theorem negative_test (a : Modification X W) (hx : IsNormal X.S) (hf : QFactorial X)
    (hr : RankOne a.f) :
    ∃ C : Curve X, C.Vertical a.f ∧ (∀ D, Ample a.f (-D) → degree C D < 0) ∧
      ∀ D, degree C D = 0 → NumEq a.f D 0 := by
  have rc := realCartierOfFactorial hf
  obtain ⟨H,_,hne,hspan⟩ := hr
  have hC : ∃ C : Curve X, C.Vertical a.f ∧ degree C H ≠ 0 := by
    by_contra! h
    exact hne ⟨rc _, fun C hv => by simpa using h C hv⟩
  obtain ⟨C,hv,hC⟩ := hC
  have hn : C.cls ≠ 0 := fun h => hC (by simpa [Curve.cls,rc] using congrFun h H)
  refine ⟨C,hv,fun D ha => ?_,fun D hd => ?_⟩
  · have hp := (ampleConeCriterion a.f a.projective hx _ (rc _)).mp ha _
      (curve_mem hv) hn
    simpa [Curve.cls,rc,degreeNeg hx C (rc D)] using hp
  · obtain ⟨t,ht⟩ := hspan D (rc D)
    have he := degree_eq hx (rc _) (rc _) ht hv
    rw [degree_smul hx C (rc H),hd] at he
    have ht0 := (mul_eq_zero.mp he.symm).resolve_right hC
    simpa only [ht0,zero_smul] using ht

theorem slope (a : Modification X W) (hx : IsNormal X.S) (hf : QFactorial X)
    (C : Curve X) (hC : ∀ D, degree C D = 0 → NumEq a.f D 0)
    (S : Prime X) (hs : degree C S.divisor < 0) (D : Divisor X) (hd : RationalDiv D)
    (hD : degree C D < 0) :
    ∃ q : ℚ, 0 < q ∧ QCartier (D - (q:ℝ) • S.divisor) ∧
      NumEq a.f (D - (q:ℝ) • S.divisor) 0 := by
  obtain ⟨r,hr⟩ := ratDegree hx hf hd C
  obtain ⟨s,hS⟩ := ratDegree hx hf (rat_prime S) C
  have hs' : s < 0 := by exact_mod_cast (show (s : ℝ) < 0 by rwa [← hS])
  have hr' : r < 0 := by exact_mod_cast (show (r : ℝ) < 0 by rwa [← hr])
  refine ⟨r/s,div_pos_of_neg_of_neg hr' hs',qcOfRat hf
    (rat_sub hd (rat_scale (rat_prime S) _)),hC _ ?_⟩
  have rc := realCartierOfFactorial hf
  rw [degreeSub hx C (rc _) (rc _),degree_smul hx C (rc _),Rat.cast_div,← hr,← hS,
    div_mul_cancel₀ _ hs.ne,sub_self]

theorem lower (K B : Divisor X) (h : Dlt K B) (hf : QFactorial X) (hb : RationalDiv B)
    (C : Curve X) (hn : degree C (K+B) < 0) (S P : Prime X) (hne : S ≠ P)
    (hs : B S = 1) (hp : B P = 1) :
    ∃ G : Divisor X, RationalDiv G ∧ 0 ≤ G ∧ G S = 0 ∧ G P = 0 ∧ (∀ R, G R < 1) ∧
      0 ≤ S.divisor + P.divisor + G ∧ S.divisor + P.divisor + G ≤ B ∧
      degree C (K+(S.divisor+P.divisor+G)) < 0 := by
  let A := S.divisor + P.divisor
  let F := B - A
  have hF (R : Prime X) : 0 ≤ F R ∧ F R ≤ 1 := by
    by_cases e : S = R
    · subst R; simp [F,A,Prime.divisor,hs,hne.symm]
    by_cases e' : P = R
    · subst R; simp [F,A,Prime.divisor,hp,hne]
    simpa [F,A,Prime.divisor,e,e'] using And.intro (h.1.1 R) (h.1.2.bound R)
  have hA : 0 ≤ A := by
    intro R
    simp [A,Prime.divisor,Finsupp.single_apply]; split_ifs <;> simp
  have h0 : 0 ≤ F := fun R => (hF R).1
  let d := degree C F
  have hd : 0 < |d| + 1 := by positivity
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn
    (lt_min zero_lt_one (div_pos (neg_pos.mpr hn) hd))
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht'
  have he : (0 : ℝ) ≤ ↑(1 - t : ℚ) := by push_cast; linarith
  let G := ((1-t : ℚ) : ℝ) • F
  have hG : 0 ≤ G := smul_nonneg he h0
  have hrat : RationalDiv F := rat_sub hb (ratAdd (rat_prime S) (rat_prime P))
  refine ⟨G,rat_scale hrat _,hG,by simp [G,F,A,Prime.divisor,hs,hne.symm],
    by simp [G,F,A,Prime.divisor,hp,hne],fun R => ?_,add_nonneg hA hG,?_,?_⟩
  · unfold G
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact (mul_le_of_le_one_right he (hF R).2).trans_lt (by push_cast; linarith)
  · have hle : G ≤ F := by
      intro R
      change ((↑(1 - t : ℚ) : ℝ) • F) R ≤ _
      rw [Finsupp.smul_apply,smul_eq_mul]
      exact mul_le_of_le_one_left (hF R).1 (by push_cast; linarith)
    exact (add_le_add_right hle A).trans_eq (show A + F = B by unfold F; abel)
  · have hx := h.1.2.1.1
    have rc := realCartierOfFactorial hf
    have heq : K+(S.divisor+P.divisor+G) = (K+B)-(t:ℝ) • F := by
      change K+(A+G) = _
      simp only [G,Rat.cast_sub,Rat.cast_one,sub_smul,one_smul]
      unfold F
      abel
    rw [heq,degreeSub hx C (rc _) (rc _),degree_smul hx C (rc _)]
    have hsmall := (lt_div_iff₀ hd).mp ht2
    have hbound := mul_le_mul_of_nonneg_left (neg_le_abs d) ht.le
    change degree C (K+B) - t * d < 0
    linarith

end BCHM.Session3.Zero
end
