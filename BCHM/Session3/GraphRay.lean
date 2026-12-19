module

public import BCHM.Session3.GMainThreshold
import BCHM.Session3.GStepsSeparate
import BCHM.Session3.GStepsUpper
import BCHM.Numerical
import Mathlib.Tactic.Linarith

/-! The wall computations for the two graph programs use a nonnegative
expression on the floor. In the first program the exceptional primes
over the old base need not be exceptional over the graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {π : X.S ⟶ W.S}
  {B D H : Divisor X} {α : CurveClass X}

structure FloorForm (π : X.S ⟶ W.S) (B D H : Divisor X) : Prop where
  effective : 0 ≤ H
  floor : ∀ Q, H Q ≠ 0 → B Q = 1
  num : NumEq π D H

variable [IsAlgClosed k]

theorem FloorForm.expression (h : FloorForm π B D H) (hx : IsNormal X.S)
    (hf : QFactorial X) (hα : α ∈ Cone π) :
    α D = ∑ P ∈ H.support, H P * α P.divisor := by
  have rc := realCartierOfFactorial hf
  have he : H = ∑ P ∈ H.support, H P • P.divisor := by
    ext Q
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single Q]
    · simp [Prime.divisor]
    · intro P _ hp
      simp [Prime.divisor,hp]
    · intro hq
      simp [Finsupp.notMem_support_iff.mp hq]
  rw [cone_eq (rc _) (rc _) (fun C hv => degree_eq hx (rc _) (rc _) h.num hv) hα]
  exact (congrArg α he).trans (coneCombination hx H.support (fun P => rc P.divisor) H hα)

theorem FloorForm.negative (h : FloorForm π B D H) (hx : IsNormal X.S)
    (hf : QFactorial X) (hα : α ∈ Cone π) (hd : α D < 0) : SeesFloor B α := by
  rw [h.expression hx hf hα] at hd
  by_contra hn
  apply hd.not_ge
  exact Finset.sum_nonneg fun P hp =>
    mul_nonneg (h.effective P) (le_of_not_gt fun h' =>
      hn ⟨P,h.floor P (Finsupp.mem_support_iff.mp hp),h'⟩)

theorem FloorForm.positive (h : FloorForm π B D H) (hx : IsNormal X.S)
    (hf : QFactorial X) (hα : α ∈ Cone π) (hd : 0 < α D) :
    ∃ P : Prime X, B P = 1 ∧ 0 < α P.divisor := by
  rw [h.expression hx hf hα] at hd
  by_contra! hn
  exact hd.not_ge (Finset.sum_nonpos fun P hp => mul_nonpos_of_nonneg_of_nonpos
    (h.effective P) (hn P (h.floor P (Finsupp.mem_support_iff.mp hp))))

theorem FloorForm.vanish (h : FloorForm π B D H) (hx : IsNormal X.S)
    (hf : QFactorial X) (hα : α ∈ Cone π) (hd : α D = 0)
    (hn : ∀ P : Prime X, B P = 1 → α P.divisor ≤ 0)
    {P : Prime X} (hp : α P.divisor < 0) : H P = 0 := by
  rw [h.expression hx hf hα] at hd
  have hle (Q) (hq : Q ∈ H.support) : H Q * α Q.divisor ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (h.effective Q) (hn Q (h.floor Q (Finsupp.mem_support_iff.mp hq)))
  by_contra hne
  exact mul_ne_zero hne hp.ne ((Finset.sum_eq_zero_iff_of_nonpos hle).mp hd P
    (Finsupp.mem_support_iff.mpr hne))

theorem FloorForm.threshold (a : Modification X W) (hx : IsNormal X.S)
    (hf : QFactorial X) (h : FloorForm a.f B D H) (C : Divisor X)
    (hq : QCartier D) (hqC : QCartier C)
    (v : ℝ) (hv : 0 < v) (hu : Nef a.f (D+v • C)) (hn : ¬ Nef a.f D)
    (M : ℝ) (hshort : ∀ α, Extremal a.f α → α D < 0 → SeesFloor B α →
      ∃ Z : Curve X, OnRay α Z.cls ∧ 0 < -degree Z D ∧ -degree Z D ≤ M) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧ Nef a.f (D+u • C) ∧
      Extremal a.f α ∧ α D < 0 ∧ SeesFloor B α ∧ α (D+u • C) = 0 := by
  refine rational_threshold_of_rays a hx hf D C hq hqC v hv hu hn (SeesFloor B) M ?_ hshort
  intro L hL
  have hl := realCartierOfFactorial hf L
  rw [nefCurveCriterion a.f a.projective hx L hl] at hL
  push Not at hL
  obtain ⟨C,hv,hn⟩ := hL
  obtain ⟨α,ha,hd⟩ := negative_extremal a.projective hx hl C hv hn
  exact ⟨α,ha,hd,h.negative hx hf ha.1⟩

theorem FloorForm.positive_at_wall (h : FloorForm π B D H) (hx : IsNormal X.S)
    (hf : QFactorial X) (hα : α ∈ Cone π) {A : Divisor X} (ha : α A < 0)
    {u : ℝ} (hu : 0 < u) (hw : α (A+u • D) = 0) :
    ∃ P : Prime X, B P = 1 ∧ 0 < α P.divisor := by
  apply h.positive hx hf hα
  rw [cone_linear hx (realCartierOfFactorial hf _) (realCartierOfFactorial hf _) u hα] at hw
  exact pos_of_mul_pos_right (show 0 < u * α D by linarith) hu.le

end BCHM.Graphs
end
