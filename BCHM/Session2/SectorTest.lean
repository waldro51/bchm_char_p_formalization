module

public import BCHM.Session2.SectorNumerical
import BCHM.Session1.EffectiveDegree
import BCHM.Session4.ExPullback

/-! The adjusted left and ordinary right classes define the same null
equations on the cone as the original triangular system. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
open WallStart Session1 Session4
variable {k : Type u} [Field k] {X W : Variety k} {m : ℕ} {F : Fan m}
  {w i : Fin m} {D : TwoFloors X W} {C : Crossing D} {T : FanModel F W}

def part (F : Fan m) (w : Fin m) (E : Fin (m+1) → Prime X) (i : Fin m)
    (j : Fin (m+1)) : Divisor X :=
  if j = 0 ∨ j = Fin.last m then 0
  else if j ≤ i.castSucc then adjusted F w E j else right F E j

def polar (F : Fan m) (w : Fin m) (E : Fin (m+1) → Prime X) (i : Fin m) : Divisor X :=
  ∑ j, part F w E i j

theorem center_polar (E : Fin (m+1) → Prime X) (hi : w.succ = i.castSucc) :
    polar F w E i = wall F E i := by
  apply Finset.sum_congr rfl
  intro j _
  unfold part
  split
  · rfl
  split
  next hj => exact unchanged E (by rw [hi];exact hj)
  rfl

theorem eliminate (E : Fin (m+1) → Prime X) (hi : w.succ ≤ i.castSucc)
    (φ : Divisor X →ₗ[ℝ] ℝ) (h : ∀ j, φ (part F w E i j) = 0) :
    ∀ j, φ (WallNumbers.term F E i j) = 0 := by
  have hb : φ (left F E w.castSucc) = 0 := by
    by_cases hz : w.castSucc = 0
    · have he : left F E w.castSucc = 0 :=
        Finset.sum_eq_zero (fun j _ => if_neg (not_lt.mpr (hz.symm ▸ Fin.zero_le j)))
      rw [he,map_zero]
    have hlt : w.castSucc < w.succ := Fin.castSucc_lt_succ
    have ha := h w.castSucc
    rwa [part,if_neg (not_or.mpr ⟨hz,(Fin.castSucc_lt_last w).ne⟩),
      if_pos (hlt.le.trans hi),unchanged E hlt.le] at ha
  intro j
  have ha := h j
  unfold part at ha
  unfold WallNumbers.term
  split
  · exact map_zero _
  next hne =>
    rw [if_neg hne] at ha
    split
    next hj =>
      rwa [if_pos hj,adjusted,map_add,map_nsmul,hb,smul_zero,add_zero] at ha
    next hj => rwa [if_neg hj] at ha

structure Status (D : TwoFloors X W) (T : FanModel F W) (w : Fin m) (l : Fin (m+1))
    extends WallStart.Frame D T where
  center : Center F w D.ρ
  order : w.succ ≤ l
  leftNef : ∀ j, j ≠ 0 → j ≤ l → Nef T.f.f (adjusted F w T.E j)
  rightNef : ∀ j, l ≤ j → Nef T.f.f (right F T.E j)
  initial : w.succ = l → Nef T.f.f (-T.total)

variable [IsAlgClosed k]

theorem start (hr : RankOne D.f.f) (hc : Retained C) (h : Starts C T)
    (z : Center F w D.ρ) : ∃ s : Status D T w w.succ, Origin D T s.K s.B := by
  obtain ⟨s,hn,ho⟩ := initialFrame hr hc T h
  have hy := s.dlt.1.2.1.1
  refine ⟨⟨s,z,le_rfl,?_,?_,fun _ => hn⟩,ho⟩
  · intro j _ hj
    rw [unchanged T.E hj]
    exact leftInitial T hy s.second hn j (z.earlier hj)
  intro j hj
  apply rightNefAt T hy D.ρ s.second hn j
  rcases hj.eq_or_lt with rfl|hj
  · exact z.zero.ge
  exact (z.later hj).le

def Status.test (s : Status D T w i.castSucc) : WallNumbers.Test F i T.Y W where
  π := T.f
  affine := D.affine
  normal := D.contr.2.1
  factorial := T.fac
  E := T.E
  distinct := T.distinct
  disjoint := T.apart
  K := s.K
  B := s.B
  rational := s.rat
  dlt := s.dlt
  smallB := s.small
  ρ := D.ρ
  κ := D.κ
  positive := D.pos
  L := -T.total
  first := rfl
  second := by rw [smul_neg,sub_neg_eq_add]; exact s.second
  adjoint := by rw [smul_neg,← sub_eq_add_neg]; exact s.adjoint
  span := fun M _ => s.span M
  generic := degreeGeneric T s.dlt.1.2.1.1 s.generic _ (s.centers i.castSucc)
  part := part F w T.E i
  nef := by
    intro j
    unfold part
    split
    · exact .inl rfl
    next hn =>
      right
      split
      next hj => exact s.leftNef j (not_or.mp hn).1 hj
      next hj => exact s.rightNef j (le_of_not_ge hj)
  eliminate := eliminate T.E s.order
  guard := by
    rcases s.order.eq_or_lt with he|hl
    · exact .inl (s.initial he)
    refine .inr ⟨s.rightNef _ le_rfl,?_⟩
    have hp := s.center.later hl
    unfold slope at hp
    exact_mod_cast hp
  after := by
    have hp := s.center.later (s.order.trans_lt (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
    unfold slope at hp
    exact_mod_cast hp

theorem passed (z : Center F w D.ρ) (hi : w.succ ≤ i.castSucc)
    (s : WallStart.Frame D T) (hl : Nef T.f.f (adjusted F w T.E i.castSucc))
    (hn : ∀ A : Curve T.Y, A.Vertical T.f.f → Set.range A.f ⊆ (T.E i.castSucc).locus →
      0 ≤ degree A T.total) :
    ∀ l, w.succ ≤ l → l < i.succ → ∀ A : Curve T.Y, A.Vertical T.f.f →
      Set.range A.f ⊆ (T.E l).locus → 0 ≤ degree A T.total := by
  intro l hb he A ha hm
  by_cases e : l = i.castSucc
  · exact hn A ha (by rwa [← e])
  have hcs : i.castSucc.val = i.val := rfl
  have hsu : i.succ.val = i.val + 1 := rfl
  have hlt : l < i.castSucc := by omega
  have hy := s.dlt.1.2.1.1
  have hz : degree A (right F T.E i.castSucc) = 0 := by
    refine zeroAway hy A _ (rightCartier T _) (fun x h => ?_)
    obtain ⟨j,hj,hx⟩ := rightIndex T _ _ h
    exact Set.disjoint_left.mp (T.apart l j (by omega)) (hm (Set.mem_range_self x)) hx
  have hleft := (nefCurveCriterion _ T.f.projective hy _ hl.1).mp hl A ha
  have hw : w.castSucc < w.succ := Fin.castSucc_lt_succ
  rw [degreeAdjusted T hy,leftAbsent T hy (hw.trans_le hb) A (hm (Set.mem_range_self _)),
    mul_zero,add_zero] at hleft
  rw [rightDegree T hy D.ρ s.second i.castSucc A ha,sub_eq_zero] at hz
  rw [hz] at hleft
  have hd := z.later (hb.trans_lt hlt)
  unfold slope at hd
  exact nonneg_of_mul_nonneg_right hleft (by exact_mod_cast hd)

end BCHM.Comparison.Sector
end
