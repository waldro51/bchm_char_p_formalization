module

import BCHM.Session2.WallContraction
public import BCHM.Session2.SectorTest
public import BCHM.Session2.WallAdvance
import BCHM.Session4.ExPullback

/-! Passing a wall of the sector transports all the old nef left divisors.
Only the new left divisor needs the cancellation of slopes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {m : ℕ} {F : Fan m}
  {w i : Fin m} {D : TwoFloors X W} {T U : FanModel F W} {s : Passage T U i}

theorem advance (R : Diagram s) (st : Status D T w i.castSucc)
    (pull : PullsTo s.g s.M (polar F w T.E i)) :
    ∃ st' : Status D U w i.succ, Origin D T st.K st.B → Origin D U st'.K st'.B := by
  obtain ⟨t,ho⟩ := R.advanceFrame st.toFrame
  have hcs : i.castSucc.val = i.val := rfl
  have hsu : i.succ.val = i.val + 1 := rfl
  have hla : (Fin.last m).val = m := rfl
  have hlt : w.succ < i.succ := st.order.trans_lt Fin.castSucc_lt_succ
  have hz (C : Curve T.Y) (hc : C.Vertical s.g.f) (j : Fin (m+1)) :
      degree C (part F w T.E i j) = 0 := by
    obtain ⟨h,h'⟩ := WallNumbers.face st.test s.g s.v s.cg.2.1 s.eg s.ample pull (curve_mem hc)
    have ht := WallNumbers.parts st.test h h' j
    change C.cls (part F w T.E i j) = 0 at ht
    rwa [Curve.cls,if_pos (realCartierOfFactorial T.fac _)] at ht
  have hleft (j) (hj : j ≠ 0) (hj' : j ≤ i.castSucc) :
      Nef U.f.f (adjusted F w U.E j) := by
    have he : s.EqOver (adjusted F w T.E j) (adjusted F w U.E j) := by
      intro P Q e
      simp only [adjusted,Finsupp.add_apply,Finsupp.smul_apply,
        s.weightLeft _ P Q e]
    refine R.moveNef he (st.leftNef j hj hj') fun C hc => ?_
    have hlast : j ≠ Fin.last m := by omega
    simpa only [part,if_neg (not_or.mpr ⟨hj,hlast⟩),if_pos hj'] using hz C hc j
  have hi : i.castSucc ≠ 0 :=
    ne_of_gt ((show 0 < w.succ from Fin.succ_pos _).trans_le st.order)
  have hp := passed st.center st.order t (hleft _ hi le_rfl) s.current
  refine ⟨⟨t,st.center,hlt.le,?_,?_,fun he => (hlt.ne he).elim⟩,ho⟩
  · intro j hj hj'
    rcases hj'.eq_or_lt with rfl|hj'
    · exact newNef U s.target st.center t.second hlt hp
    exact hleft j hj (by omega)
  intro j hj
  refine R.moveNef (s.weightRight j) (st.rightNef j (by omega)) fun C hc => ?_
  by_cases he : j = Fin.last m
  · have hzero : right F T.E j = 0 := Finset.sum_eq_zero fun l _ =>
      if_neg (not_lt.mpr (by rw [he]; exact Fin.le_last _))
    rw [hzero,degree_zero s.source]
  have hj' : j ≠ 0 := ne_of_gt ((Fin.succ_pos i).trans_le hj)
  have hgt : ¬ j ≤ i.castSucc := by omega
  simpa only [part,if_neg (not_or.mpr ⟨hj',he⟩),if_neg hgt] using hz C hc j

end BCHM.Comparison.Sector
end
