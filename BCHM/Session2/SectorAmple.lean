module

public import BCHM.Session2.SectorPolar
public import BCHM.Session2.AxisAmple
import BCHM.Session4.ExPullback
import BCHM.Session4.ExRationalLC
import BCHM.Session1.Linear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! All changes of polarization in the right sector are proportional
to the adjusted last class. This gives ample systems on the final model
for the simultaneous comparison of the axis sections. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {m : ℕ} {F : Fan m} {C : Crossing D} {U : FanModel F W}
  {w i v : Fin m} {u : ℝ}

theorem last_eq (U : FanModel F W) : left F U.E (Fin.last m) = U.total := by
  have he := FanBase.part_left F U.E (Fin.last m)
  have hr : right F U.E (Fin.last m) = 0 := by
    simp [right,not_lt.mpr (Fin.le_last _)]
  rw [FanBase.part,hr,F.last] at he
  exact sub_eq_zero.mp (by simpa [FanModel.total,FanBase.first] using he.symm)

theorem factor_last (F : Fan m) (w : Fin m) :
    factor F w (Fin.last m) = (F.v w.succ).1 := by simp [factor,F.last,det]

theorem factor_formula (z : Center F w D.ρ) {j : Fin (m+1)} (hj : w.succ < j) :
    (factor F w j : ℝ) = ((F.v j).2 + (D.ρ:ℝ) * (F.v j).1) * (F.v w.succ).1 := by
  have h := z.formula j
  rw [factor,← Int.cast_natCast,Int.toNat_of_nonneg (FanBase.positive F _ _ hj).le,mul_comm]
  unfold slope at h
  exact_mod_cast h.symm

theorem last_nef (s : Status D U w (Fin.last m)) :
    Nef U.f.f (adjusted F w U.E (Fin.last m)) :=
  s.leftNef _ (by have := F.size;simp;omega) le_rfl

theorem correction_nef (s : Status D U w (Fin.last m)) :
    Nef U.f.f (left F U.E w.castSucc) ∨ left F U.E w.castSucc = 0 := by
  by_cases hw : w.castSucc = 0
  · right
    exact Finset.sum_eq_zero fun j _ => if_neg (not_lt.mpr (hw.symm ▸ Fin.zero_le j))
  have h := s.leftNef _ hw (Fin.le_last _)
  rw [unchanged U.E (show w.castSucc ≤ w.succ from Fin.castSucc_lt_succ.le)] at h
  exact .inl h

theorem last_ample (s : Status D U w (Fin.last m)) (ha : Ample U.f.f (U.total + u • polar F w U.E v)) :
    Ample U.f.f (adjusted F w U.E (Fin.last m) + u • polar F w U.E v) := by
  rw [adjusted,last_eq,add_right_comm]
  rcases correction_nef s with h|h
  · apply ampleAddNef _ U.f.projective s.dlt.1.2.1.1 _ _ ha
    have hy := s.dlt.1.2.1.1
    have rc := realCartierOfFactorial U.fac
    apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
    intro A hA
    rw [← Nat.cast_smul_eq_nsmul ℝ,degree_smul hy A (rc _)]
    exact mul_nonneg (Nat.cast_nonneg _) ((nefCurveCriterion _ U.f.projective hy _ (rc _)).mp h A hA)
  rwa [h,smul_zero,add_zero]

theorem change (s : Status D U w (Fin.last m)) (hi : w.succ ≤ i.castSucc)
    (hv : v.succ = Fin.last m) (A : Curve U.Y) (ha : A.Vertical U.f.f) :
    degree A (polar F w U.E i) = degree A (polar F w U.E v) -
      Axis.loss F D.ρ i * degree A (adjusted F w U.E (Fin.last m)) := by
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  rw [polar,polar,degree_sum hy A _ _ (fun _ => rc _),degree_sum hy A _ _ (fun _ => rc _),
    Axis.loss,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold part
  by_cases he : j = Fin.last m
  · simp [he]
  have hv' : j ≤ v.castSucc := by
    have e : j < v.succ := by rw [hv]; exact lt_of_le_of_ne (Fin.le_last _) he
    exact Nat.le_of_lt_succ e
  by_cases hz : j = 0
  · simp [hz]
  rw [if_neg (not_or.mpr ⟨hz,he⟩),if_neg (not_or.mpr ⟨hz,he⟩),if_pos hv']
  by_cases hj : j ≤ i.castSucc
  · rw [if_pos hj,if_pos (.inr hj),zero_mul,sub_zero]
  rw [if_neg hj,if_neg (not_or.mpr ⟨he,hj⟩),rightDegree U hy D.ρ s.second j A ha,
    degreeAdjusted U hy,degreeAdjusted U hy,last_eq,factor_last,
    factor_formula s.center (hi.trans_lt (lt_of_not_ge hj))]
  ring

theorem varying (s : Status D U w (Fin.last m)) (hv : v.succ = Fin.last m)
    (hu : 0 < u) (ha : Ample U.f.f (U.total + u • polar F w U.E v))
    (i : Fin m) (hi : w.succ ≤ i.castSucc) (C : Crossing D) :
    ∃ N : ℕ, ∀ n ≥ N, Ample U.f.f
      (C.h • polar F w U.E i + n • adjusted F w U.E (Fin.last m)) := by
  let e := (C.h:ℝ)/u
  have he : 0 < e := div_pos (Nat.cast_pos.mpr C.positive) hu
  obtain ⟨N,hN⟩ := exists_nat_gt (e + C.h * Axis.loss F D.ρ i)
  refine ⟨N,fun n hn => ?_⟩
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  let L := adjusted F w U.E (Fin.last m)
  let G := L + u • polar F w U.E v
  let M := C.h • polar F w U.E i + n • L
  have hb : Nef U.f.f (M - e • G) := by
    apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
    intro A hA
    have ht' := (nefCurveCriterion _ U.f.projective hy _ (rc _)).mp (last_nef s) A hA
    have hle : e + C.h * Axis.loss F D.ρ i ≤ (n:ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
    have heu : e * u = (C.h:ℝ) := div_mul_cancel₀ _ hu.ne'
    unfold G M L
    rw [Session4.degreeSub hy A (rc _) (rc _),degree_smul hy A (rc _),
      linearDegree hy A _ _ _ (rc _) (rc _),← Nat.cast_smul_eq_nsmul ℝ C.h,
      ← Nat.cast_smul_eq_nsmul ℝ n,linearDegree hy A _ _ _ (rc _) (rc _),
      degree_smul hy A (rc _),change s hi hv A hA]
    linear_combination (degree A (polar F w U.E v)) * heu + mul_le_mul_of_nonneg_right hle ht'
  simpa only [sub_add_cancel] using hb.2 G (last_ample s ha) e he

end BCHM.Comparison.Sector
end
