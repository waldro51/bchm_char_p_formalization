module

public import BCHM.Session2.WallStart
import BCHM.Session1.CurveBounds
import BCHM.Session1.EffectiveDegree
import BCHM.Session3.GStepsSupport
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Linarith

/-! Passing the next component. Nefness on earlier components follows
from the preceding left class alone, since its companion on the right
misses those components. This avoids transporting individual curves
through the small modification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallStart
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
  {m : ℕ} {F : Fan m} {i : Fin m} (T : FanModel F W)

theorem zeroAway (hx : IsNormal X.S) (A : Curve X) (D : Divisor X)
    (hq : QCartier D) (h : ∀ x, A.f x ∉ support D) : degree A D = 0 := by
  obtain ⟨d,hd,hc⟩ := hq
  let V : X.S.Opens := ⟨_,(Graphs.support_closed D).isOpen_compl⟩
  have he (x) : LocalEquation (d • D) (A.f x) 1 := by
    refine ⟨V,h x,one_ne_zero,fun P hp => ?_⟩
    have hz : D P = 0 := Classical.byContradiction fun hh => hp (Graphs.support_of_coeff hh)
    simp [hz,ord]
  have hr : RestrictsCartier A.f (d • D) 0 := by
    refine ⟨hc,cartierZero,1,1,he _,one_ne_zero,fun P => ?_⟩
    exact ⟨1,1,he _,⟨1,by simp,map_one _⟩,one_ne_zero,by simp [ord]⟩
  have hreal := realSmul (realCartier hc) (d:ℝ)⁻¹
  have hn : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn] at hreal
  apply mul_left_cancel₀ hn
  rw [← degree_smul hx A hreal,Nat.cast_smul_eq_nsmul,degree_cartier hx A hr]
  simp [total]

theorem rightIndex (j : Fin (m+1)) (x : T.Y.S) (hx : x ∈ support (right F T.E j)) :
    ∃ l, j < l ∧ x ∈ (T.E l).locus := by
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
  rw [Finsupp.mem_support_iff,right,Finsupp.finsetSum_apply] at hP
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  have hj : j < l := by by_contra hh; simp [hh] at hl
  have he : T.E l = P := by by_contra hh; simp [hj,Prime.divisor,hh] at hl
  exact ⟨l,hj,by rwa [he]⟩

theorem leftIndex (j : Fin (m+1)) (x : T.Y.S) (hx : x ∈ support (left F T.E j)) :
    ∃ l, l < j ∧ x ∈ (T.E l).locus := by
  obtain ⟨P,hP,hx⟩ := Set.mem_iUnion₂.mp hx
  rw [Finsupp.mem_support_iff,left,Finsupp.finsetSum_apply] at hP
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
  have hj : l < j := by by_contra hh; simp [hh] at hl
  have he : T.E l = P := by by_contra hh; simp [hj,Prime.divisor,hh] at hl
  exact ⟨l,hj,by rwa [he]⟩

theorem rightCartier (j : Fin (m+1)) : QCartier (right F T.E j) := by
  apply T.fac
  intro P
  choose z hz using fun l => primeIntegral (T.E l) P
  refine ⟨∑ l, if j < l then det (F.v j) (F.v l) * z l else 0,?_⟩
  rw [right,Finsupp.finsetSum_apply,Int.cast_sum]
  exact Finset.sum_congr rfl fun l _ => by split <;> simp [zsmul_eq_mul,hz]

def Passed (l : Fin (m+1)) : Prop :=
  ∀ j, j < l → ∀ A : Curve T.Y, A.Vertical T.f.f →
    Set.range A.f ⊆ (T.E j).locus → 0 ≤ degree A T.total

theorem passed (hy : IsNormal T.Y.S) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hs : QPrincipal (FanBase.second F T.E + (ρ:ℝ) • T.total))
    (hl : i.castSucc ≠ 0 → Nef T.f.f (left F T.E i.castSucc))
    (hn : ∀ A : Curve T.Y, A.Vertical T.f.f →
      Set.range A.f ⊆ (T.E i.castSucc).locus → 0 ≤ degree A T.total) : Passed T i.succ := by
  intro j hj A ha hm
  by_cases he : j = i.castSucc
  · exact hn A ha (by rwa [← he])
  have hcs : i.castSucc.val = i.val := rfl
  have hsu : i.succ.val = i.val + 1 := rfl
  have hfin0 : (0 : Fin (m+1)).val = 0 := rfl
  have hi : 0 < i.castSucc := by omega
  have hzero : degree A (right F T.E i.castSucc) = 0 := by
    refine zeroAway hy A _ (rightCartier T _) (fun x h => ?_)
    obtain ⟨l,hlt,hx⟩ := rightIndex T _ _ h
    exact Set.disjoint_left.mp (T.apart j l (by omega)) (hm (Set.mem_range_self x)) hx
  have hleft := (nefCurveCriterion _ T.f.projective hy _ (hl hi.ne').1).mp (hl hi.ne') A ha
  rw [rightDegree T hy ρ hs i.castSucc A ha,sub_eq_zero] at hzero
  rw [hzero] at hleft
  exact nonneg_of_mul_nonneg_right hleft (WallNumbers.slopePos F ρ hρ _ hi)

theorem leftNef (hy : IsNormal T.Y.S) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hs : QPrincipal (FanBase.second F T.E + (ρ:ℝ) • T.total))
    (j : Fin (m+1)) (hp : Passed T j) : Nef T.f.f (left F T.E j) := by
  have rc := realCartierOfFactorial T.fac
  apply (nefCurveCriterion _ T.f.projective hy _ (rc _)).mpr
  intro A ha
  by_cases h : A.f (genericPoint A.T.S) ∈ support (left F T.E j)
  · obtain ⟨l,hlt,hl⟩ := leftIndex T _ _ h
    have ht := hp l hlt A ha (by
      rintro _ ⟨x,rfl⟩
      exact ((genericPoint_specializes x).map A.f.continuous).mem_closed isClosed_closure hl)
    have hr := effective_degree hy A (rc _) (FanBase.right_eff F T.E j)
      (Set.disjoint_left.mp (FanBase.apart F T.E T.apart j) h)
    rw [rightDegree T hy ρ hs j A ha,sub_nonneg] at hr
    exact (mul_nonneg (by positivity) ht).trans hr
  exact effective_degree hy A (rc _) (FanBase.left_eff F T.E j) h

end BCHM.Comparison.WallStart
end
