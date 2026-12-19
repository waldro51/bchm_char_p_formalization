module

public import BCHM.Session2.WallReached
public import BCHM.Session2.WallRecords
import BCHM.Session2.WallStart
import BCHM.Session2.ResolutionFanBase
import BCHM.Session2.FinalFan
import BCHM.Session3.GStepsNext
import BCHM.Session4.ExPullback
import BCHM.Session4.ExRationalLC
import BCHM.Numerical

/-! On a final model all walls differ numerically by multiples of the
total weight. Hence the last ample combination gives ample linear
systems for comparing the weight along every component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Axis
open WallChart WallStart Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {D : TwoFloors X W}
  {m : ℕ} {F : Fan m} {C : Crossing D} {U : FanModel F W} {L : Divisor U.Y}

theorem totalNef (s : State D U (Fin.last m)) : Nef U.f.f U.total := by
  have h := s.leftNef (Fin.last m) (by have := F.size; simp;omega) le_rfl
  have he := FanBase.part_left F U.E (Fin.last m)
  have hr : right F U.E (Fin.last m) = 0 := by
    simp [right,not_lt.mpr (Fin.le_last _)]
  rw [FanBase.part,hr,F.last] at he
  have he' : left F U.E (Fin.last m) = U.total := sub_eq_zero.mp (by simpa [FanModel.total,FanBase.first] using he.symm)
  rwa [he'] at h

def loss (F : Fan m) (ρ : ℚ) (i : Fin m) :=
  ∑ j : Fin (m+1), if j = Fin.last m ∨ j ≤ i.castSucc then 0
    else ((F.v j).2:ℝ) + (ρ:ℝ) * (F.v j).1

theorem changeWall (s : State D U (Fin.last m)) (i v : Fin m) (hv : v.succ = Fin.last m)
    (A : Curve U.Y) (ha : A.Vertical U.f.f) :
    degree A (wall F U.E i) = degree A (wall F U.E v) - loss F D.ρ i * degree A U.total := by
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  rw [wall,wall,degree_sum hy A _ _ (fun _ => rc _),degree_sum hy A _ _ (fun _ => rc _),
    loss,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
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
  rw [if_neg hj,if_neg (not_or.mpr ⟨he,hj⟩)]
  exact rightDegree U hy D.ρ s.second j A ha

theorem ampleAtLast (ht : Reached C (Fin.last m) U) :
    ∃ (v : Fin m) (u : ℝ), v.succ = Fin.last m ∧ 0 < u ∧
      Ample U.f.f (U.total + u • wall F U.E v) := by
  obtain ⟨R,_,rfl,hN,hstep⟩ := ht
  have hm := F.size
  let i : Fin m := ⟨m-1,by omega⟩
  have hi : i.succ = Fin.last m := by ext; simp [i]; omega
  have h := hstep i (Fin.castSucc_lt_last _)
  rw [hi] at h
  have hs := hN i.castSucc (Fin.le_last _)
  have hu := hN _ le_rfl
  let T := R (Fin.last m)
  obtain ⟨V,g,f,v,M,_,hc,_,hf,hg',_,_,hM,hw,_,ha,he,_⟩ := h
  have hp : ProjectiveOver (f.f ≫ v.f) := by rw [hc]; exact T.f.projective
  have hm := FinalFan.transport _ T i g f hg'.2.1 hs hu hf (ampleReal hM) hw he
  have hr := realCartierOfFactorial T.fac (wall F T.E i)
  obtain ⟨u,hu',ha'⟩ := Graphs.composite_ample hu hg'.2.1 hp ha hM
    (Session4.restrictsOfPull f hg'.2.1 hu (ampleReal hM) hm) hr
  rw [hc] at ha'
  exact ⟨i,u,hi,hu',ha'⟩

theorem systems (s : State D U (Fin.last m)) {v : Fin m} {u : ℝ}
    (hv : v.succ = Fin.last m) (hu : 0 < u) (ha : Ample U.f.f (U.total + u • wall F U.E v))
    (hl : OldFrame C U L) (i : Fin m) :
    ∃ N : ℕ, ∀ n ≥ N, Ample U.f.f (C.h • wall F U.E i + n • L) := by
  let e := (C.h:ℝ)/u
  have he : 0 < e := div_pos (Nat.cast_pos.mpr C.positive) hu
  obtain ⟨N,hN⟩ := exists_nat_gt (e + C.h * loss F D.ρ i)
  refine ⟨N,fun n hn => ?_⟩
  have hy := s.dlt.1.2.1.1
  have rc := realCartierOfFactorial U.fac
  let G := U.total + u • wall F U.E v
  let M := C.h • wall F U.E i + n • L
  have hp : QPrincipal (U.total-L) :=
    ⟨1,image U D C.t,one_pos,by simpa [OldFrame] using hl⟩
  have hb : Nef U.f.f (M - e • G) := by
    apply (nefCurveCriterion _ U.f.projective hy _ (rc _)).mpr
    intro A hA
    have hL := degreeOfPrincipal U.f hy U.fac hp A hA
    rw [Session4.degreeSub hy A (rc _) (rc _),sub_eq_zero] at hL
    have ht' := (nefCurveCriterion _ U.f.projective hy _ (rc _)).mp (totalNef s) A hA
    have hle : e + C.h * loss F D.ρ i ≤ (n:ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
    have heu : e * u = (C.h:ℝ) := div_mul_cancel₀ _ hu.ne'
    unfold G M
    rw [Session4.degreeSub hy A (rc _) (rc _),degree_smul hy A (rc _),
      linearDegree hy A _ _ _ (rc _) (rc _),← Nat.cast_smul_eq_nsmul ℝ C.h,
      ← Nat.cast_smul_eq_nsmul ℝ n,linearDegree hy A _ _ _ (rc _) (rc _),
      degree_smul hy A (rc _),← hL,changeWall s i v hv A hA]
    linear_combination (degree A (wall F U.E v)) * heu + mul_le_mul_of_nonneg_right hle ht'
  simpa only [sub_add_cancel] using hb.2 G ha e he

theorem varyingAmple (s : State D U (Fin.last m)) (ht : Reached C (Fin.last m) U)
    (hl : OldFrame C U L) (i : Fin m) :
    ∃ N : ℕ, ∀ n ≥ N, Ample U.f.f (C.h • wall F U.E i + n • L) := by
  obtain ⟨v,u,hv,hu,ha⟩ := ampleAtLast ht
  exact systems s hv hu ha hl i

end BCHM.Comparison.Axis
end
