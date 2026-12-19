module

public import BCHM.Session2.SectorInterval
import BCHM.Session2.Sections
import BCHM.Session2.ResolutionFanBase
import BCHM.Session3.GStepsSupport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The difference with the last polar divisor is effective and supported
on the passed axes. The final weight agrees with a multiple of the old
weight in a neighbourhood of all those axes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {W : Variety k} {m : ℕ} {F : Fan m}
  {w v : Fin m} (U : FanModel F W)

def axes (U : FanModel F W) (w : Fin m) : Set U.Y.S :=
  ⋃ i : Fin m, ⋃ (_ : w.succ ≤ i.castSucc), (U.E i.castSucc).locus

theorem gapAt (w : Fin m) (hv : v.succ = Fin.last m) (l : Fin (m+1)) :
    0 ≤ gap F w v U.E (U.E l) ∧
      (l ≤ w.castSucc ∨ l = Fin.last m → gap F w v U.E (U.E l) = 0) := by
  let a := (F.v w.castSucc).1
  let f (j : Fin (m+1)) := length F w j • adjusted F w U.E (Fin.last m) +
    a • (if j ≠ 0 ∧ j ≤ w.castSucc then left F U.E j else 0) - a • part F w U.E v j
  have he : gap F w v U.E = ∑ j, f j := by
    unfold gap finish width early polar f a
    rw [Finset.sum_smul,Finset.smul_sum,Finset.smul_sum,Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
  have hh (j) : 0 ≤ f j (U.E l) ∧ (l ≤ w.castSucc ∨ l = Fin.last m → f j (U.E l) = 0) := by
    by_cases hj : j = Fin.last m
    · simp [f,hj,length,part,(Fin.castSucc_lt_last w).not_ge]
    have hv' : j ≤ v.castSucc := Nat.le_of_lt_succ
      (show j < v.succ by rw [hv]; exact lt_of_le_of_ne (Fin.le_last _) hj)
    by_cases hz : j = 0
    · simp [f,hz,length,part]
    unfold f part
    rw [if_neg (not_or.mpr ⟨hz,hj⟩),if_pos hv']
    rcases le_or_gt j w.castSucc with hw|hw
    · rw [if_pos ⟨hz,hw⟩,unchanged U.E (hw.trans Fin.castSucc_lt_succ.le)]
      simp [length,hw.not_gt]
    rw [if_neg (fun h => hw.not_ge h.2),smul_zero,add_zero]
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul]
    exact difference U hw hj l
  rw [he,Finsupp.finsetSum_apply]
  exact ⟨Finset.sum_nonneg (fun j _ => (hh j).1),fun h => Finset.sum_eq_zero fun j _ => (hh j).2 h⟩

theorem leftOff (j : Fin (m+1)) (P : Prime U.Y) (h : ∀ l, l < j → P ≠ U.E l) :
    left F U.E j P = 0 := by
  rw [left,Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  split
  next hl => simp [Prime.divisor,(h l hl).symm]
  rfl

theorem finish_eq [IsAlgClosed k] (w : Fin m) (P : Prime U.Y)
    (h : ∀ j, j < w.castSucc → P ≠ U.E j) :
    finish F w U.E P = (width F w • U.total) P := by
  have he : early F w U.E P = 0 := by
    rw [early,Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    next hj => exact leftOff U j P (fun l hl => h l (hl.trans_le hj.2))
    rfl
  rw [finish,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,he,smul_zero,
    add_zero,adjusted,Finsupp.add_apply,Finsupp.smul_apply,leftOff U _ P h,
    smul_zero,add_zero,last_eq,Finsupp.smul_apply]

theorem gapOff [IsAlgClosed k] (w v : Fin m) (P : Prime U.Y) (h : P ∉ Set.range U.E) :
    gap F w v U.E P = 0 := by
  have hz (j) : P ≠ U.E j := fun e => h ⟨j,e.symm⟩
  rw [gap,Finsupp.sub_apply,Finsupp.smul_apply,polarOff _ _ _ h,smul_zero,sub_zero,
    finish_eq U _ _ (fun j _ => hz j),Finsupp.smul_apply,← last_eq U,
    leftOff U _ _ (fun j _ => hz j),smul_zero]

theorem gap_nonneg [IsAlgClosed k] (w : Fin m) (hv : v.succ = Fin.last m) :
    0 ≤ gap F w v U.E := by
  intro P
  change 0 ≤ gap F w v U.E P
  by_cases h : P ∈ Set.range U.E
  · obtain ⟨l,rfl⟩ := h
    exact (gapAt U w hv l).1
  exact (gapOff U w v P h).ge

theorem gap_support [IsAlgClosed k] (w : Fin m) (hv : v.succ = Fin.last m) :
    support (gap F w v U.E) ⊆ axes U w := by
  intro x hx
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
  have hn := Finsupp.mem_support_iff.mp hP
  obtain ⟨l,rfl⟩ := of_not_not fun h => hn (gapOff U w v P h)
  have h := not_or.mp (fun e => hn ((gapAt U w hv l).2 e))
  have hl : l < Fin.last m := lt_of_le_of_ne (Fin.le_last _) h.2
  let j : Fin m := ⟨l.val,hl⟩
  have hj : j.castSucc = l := Fin.ext rfl
  exact Set.mem_iUnion₂.mpr ⟨j,by rw [hj];exact Nat.lt_of_not_ge h.1,by rwa [hj]⟩

theorem unchangedNear [IsAlgClosed k] (w : Fin m) (x : U.Y.S) (hx : x ∈ axes U w)
    (P : Prime U.Y) (hp : P.val ⤳ x) :
    finish F w U.E P = (width F w • U.total) P := by
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  apply finish_eq U w P
  intro j hj e
  have hw : w.castSucc < w.succ := Fin.castSucc_lt_succ
  rw [e] at hp
  exact Set.disjoint_left.mp (U.apart j i.castSucc (by omega))
    (specializes_iff_mem_closure.mp hp) hx

theorem finishIntegral (w : Fin m) : IntegralDiv (finish F w U.E) := by
  intro P
  choose a ha using fun j => primeIntegral (U.E j) P
  let b (j : Fin (m+1)) := ∑ l, if l < j then det (F.v l) (F.v j) * a l else 0
  have hb (j) : left F U.E j P = (b j : ℝ) := by
    simp [left,b,Finsupp.finsetSum_apply,apply_ite (fun D : Divisor U.Y => D P),
      zsmul_eq_mul,ha,apply_ite (fun x : ℤ => (x : ℝ))]
  refine ⟨width F w * (b (Fin.last m) + factor F w (Fin.last m) * b w.castSucc) +
    (F.v w.castSucc).1 * ∑ j, if j ≠ 0 ∧ j ≤ w.castSucc then b j else 0,?_⟩
  simp [finish,adjusted,early,Finsupp.finsetSum_apply,apply_ite (fun D : Divisor U.Y => D P),
    nsmul_eq_mul,hb,mul_add,apply_ite (fun x : ℤ => (x : ℝ))]

end BCHM.Comparison.Sector
end
