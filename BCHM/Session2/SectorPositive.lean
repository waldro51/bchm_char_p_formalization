module

public import BCHM.Session2.SectorGap
import BCHM.Session2.WallStart
import BCHM.Session4.ExPullback
import BCHM.ComparisonStages
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The final weight plus a positive multiple of the wall is ample.
The same combination is twice the final weight minus the effective gap. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {m : ℕ} {F : Fan m} {U : FanModel F W} {w v : Fin m} {u : ℝ}

theorem earlyNef (s : Status D U w (Fin.last m)) : Nef U.f.f (early F w U.E) := by
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
  intro A hA
  rw [early,degree_sum hy A _ _ (fun _ => rc _)]
  refine Finset.sum_nonneg fun j _ => ?_
  split
  next hj =>
    have hh := s.leftNef j hj.1 (Fin.le_last _)
    rw [unchanged U.E (hj.2.trans Fin.castSucc_lt_succ.le)] at hh
    exact (nefCurveCriterion _ U.f.projective hy _ (rc _)).mp hh A hA
  exact (degree_zero hy A).ge

theorem polarNef (s : Status D U w (Fin.last m)) (hv : v.succ = Fin.last m) :
    Nef U.f.f (polar F w U.E v) := by
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
  intro A hA
  rw [polar,degree_sum hy A _ _ (fun _ => rc _)]
  refine Finset.sum_nonneg fun j _ => ?_
  unfold part
  split
  · exact (degree_zero hy A).ge
  next hn =>
    have hj := not_or.mp hn
    have hv' : j ≤ v.castSucc := Nat.le_of_lt_succ
      (show j < v.succ by rw [hv]; exact lt_of_le_of_ne (Fin.le_last _) hj.2)
    rw [if_pos hv']
    exact (nefCurveCriterion _ U.f.projective hy _ (rc _)).mp (s.leftNef j hj.1 (Fin.le_last _)) A hA

theorem finishDegree (s : Status D U w (Fin.last m)) (A : Curve U.Y) :
    degree A (finish F w U.E) = (width F w:ℝ)*degree A (adjusted F w U.E (Fin.last m)) +
      (F.v w.castSucc).1 * degree A (early F w U.E) := by
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  rw [finish,← Nat.cast_smul_eq_nsmul ℝ,← Nat.cast_smul_eq_nsmul ℝ,
    linearDegree hy A _ _ _ (rc _) (rc _),degree_smul hy A (rc _)]

theorem finishNef (s : Status D U w (Fin.last m)) : Nef U.f.f (2 • finish F w U.E) := by
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
  intro A hA
  rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hy A (rc _),finishDegree s]
  have hn := fun L => (nefCurveCriterion _ U.f.projective hy L (rc _)).mp
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hn _ (last_nef s) A hA))
    (mul_nonneg (Nat.cast_nonneg _) (hn _ (earlyNef s) A hA)))

theorem finishAmple (s : Status D U w (Fin.last m)) (hv : v.succ = Fin.last m) (hu : 0 < u)
    (ha : Ample U.f.f (U.total + u • polar F w U.E v)) :
    Ample U.f.f (2 • finish F w U.E - gap F w v U.E) := by
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  let a := (F.v w.castSucc).1
  have ha' : 0 < a := by simpa [a,F.last,det] using FanBase.positive F _ _ (Fin.castSucc_lt_last w)
  let e := min (width F w:ℝ) ((a:ℝ)/u)
  have he : 0 < e := lt_min (Nat.cast_pos.mpr (width_pos s.center)) (div_pos (Nat.cast_pos.mpr ha') hu)
  have he₁ : e ≤ (width F w:ℝ) := min_le_left _ _
  have he₂ : e*u ≤ (a:ℝ) := (le_div_iff₀ hu).mp (min_le_right _ _)
  let M := finish F w U.E + a • polar F w U.E v
  let G := adjusted F w U.E (Fin.last m) + u • polar F w U.E v
  have hn : Nef U.f.f (M - e • G) := by
    apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
    intro A hA
    have h := fun L => (nefCurveCriterion _ U.f.projective hy L (rc _)).mp
    have hf := mul_nonneg (sub_nonneg.mpr he₁) (h _ (last_nef s) A hA)
    have hp := mul_nonneg (sub_nonneg.mpr he₂) (h _ (polarNef s hv) A hA)
    have hb := mul_nonneg (Nat.cast_nonneg a (α := ℝ)) (h _ (earlyNef s) A hA)
    unfold M G
    rw [degreeSub hy A (rc _) (rc _),degree_smul hy A (rc _),← Nat.cast_smul_eq_nsmul ℝ,
      linearDegree hy A _ _ _ (rc _) (rc _),linearDegree hy A _ _ _ (rc _) (rc _),
      finishDegree s]
    unfold a at *
    linear_combination hf + hp + hb
  rw [gap,two_smul,show finish F w U.E + finish F w U.E -
    (finish F w U.E - (F.v w.castSucc).1 • polar F w U.E v) = M by unfold M a;abel]
  simpa only [sub_add_cancel] using hn.2 G (last_ample s ha) e he

theorem gapIndex (U : FanModel F W) (w v : Fin m) : QCartier (gap F w v U.E) := by
  apply rationalSystem _ (realCartierOfFactorial U.fac _)
  intro P
  obtain ⟨d,hd⟩ := finishIntegral U w P
  obtain ⟨b,hb⟩ := polarRational U w v P
  exact ⟨d - (F.v w.castSucc).1*b,by simp [gap,hd,hb,nsmul_eq_mul]⟩

end BCHM.Comparison.Sector
end
