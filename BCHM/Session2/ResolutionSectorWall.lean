module

public import BCHM.Session2.ResolutionSectorMirror
public import BCHM.Session2.ResolutionPencilSwap
public import BCHM.Session2.WallValues
import BCHM.Session2.ResolutionPencilTransfer
import BCHM.Session5.Relative
import BCHM.Session4.ExPullback
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At the central ray the two wall classes differ by a rational
principal divisor. The same contraction therefore gives a wall map
in the reversed fan, with the second old floor as its first weight. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W}
  {C : Crossing D} {G : Cut C} {J : PencilWeights C} {B : Pencil J}

open WallChart PencilReturn Session4
variable {m : ℕ} {F : Fan m} {T : FanModel F W} {o w : Fin m} {q : Modification T.Y X}

theorem centre_slope (J : PencilWeights C) : slope D.ρ (J.a,J.b) = 0 := by
  have ha : (J.l:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr J.pos.2.ne'
  have he : (J.b:ℚ)*J.l = (J.m:ℚ)*J.a := by
    have h : J.b*J.l = J.m*J.a := by
      calc
        _ = J.b*(J.a*J.g) := by rw [show J.a*J.g = J.l from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
        _ = J.b*J.g*J.a := by ring
        _ = _ := by rw [show J.b*J.g = J.m from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    exact_mod_cast h
  simp only [slope,J.slope]
  field_simp
  linarith

theorem next_slope (ho : F.v o.castSucc = (J.a,J.b)) :
    0 < slope D.ρ (F.v o.succ) := by
  have hs : slope D.ρ (F.v o.castSucc) = 0 := by rw [ho,centre_slope]
  have hd : ((F.v o.castSucc).1:ℚ)*(F.v o.succ).2 -
      (F.v o.castSucc).2*(F.v o.succ).1 = 1 := by
    have h := F.regular o
    unfold det at h
    exact_mod_cast h
  have he : ((F.v o.castSucc).1:ℚ)*slope D.ρ (F.v o.succ) = 1 := by
    unfold slope at *
    linear_combination hd + ((F.v o.succ).1:ℚ)*hs
  exact pos_of_mul_pos_right (he.symm ▸ one_pos) (Nat.cast_nonneg _)

variable [IsAlgClosed k]

theorem start_reverse (J : PencilWeights C) (a : InitialMap C T q) :
    InitialMap (PencilSwap.crossing J) (reverse T) q := by
  refine ⟨a.normal,a.comm,?_,?_,?_,?_,?_,?_⟩
  · change q.f (T.E (0 : Fin (m+1)).rev).val = D.A.val
    rw [Fin.rev_zero,a.last]
  · change q.f (T.E (Fin.last m).rev).val = D.S.val
    rw [Fin.rev_last,a.zero]
  · intro j hj hj'
    exact a.interior j.rev (fun h => hj' (Fin.rev_inj.mp (h.trans (Fin.rev_last m).symm)))
      (fun h => hj (Fin.rev_inj.mp (h.trans (Fin.rev_zero m).symm)))
  · intro P hp
    obtain ⟨i,rfl⟩ := a.exceptional P hp
    exact ⟨i.rev,congrArg T.E (Fin.rev_rev i)⟩
  · rw [total_reverse];exact a.second
  · rw [second_reverse];exact a.first

omit [IsAlgClosed k] in
private theorem changes (a : InitialMap C T q) (hw : w.succ = o.castSucc)
    (ho : F.v o.castSucc = (J.a,J.b)) :
    QPrincipal (wall F T.E w - wall F T.E o) := by
  have hh : QPrincipal (FanBase.second F T.E + (D.ρ:ℝ) • T.total) := by
    apply pullRelation q D.dlt.1.2.1.1 D.relation
    simpa only [neg_smul,sub_neg_eq_add] using pullsSub q a.second (pullsSmul q a.first (-(D.ρ:ℝ)))
  have h := FanBase.part_left F T.E o.castSucc
  change right F T.E o.castSucc - (F.v o.castSucc).1 • FanBase.second F T.E =
    left F T.E o.castSucc - (F.v o.castSucc).2 • T.total at h
  rw [ho] at h
  have hb : (J.b:ℝ) + (D.ρ:ℝ) * J.a = 0 := by
    have hs := centre_slope J
    unfold slope at hs
    exact_mod_cast hs
  rw [wall_difference T hw]
  convert qpRat hh J.a using 1
  rw [Rat.cast_natCast,smul_add,smul_smul,mul_comm (J.a:ℝ) (D.ρ:ℝ),
    eq_neg_of_add_eq_zero_right hb,neg_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  simp only at h
  rw [sub_eq_iff_eq_add.mp h];abel

private theorem shift {Z : Variety k} (g : Modification Y Z) (v : Modification Z W)
    (hz : IsNormal Z.S) {A : Divisor Z} {M N : Divisor Y} (ha : Ample v.f A)
    (hm : PullsTo g A M) (h : QPrincipal (N-M)) :
    ∃ A' : Divisor Z, Ample v.f A' ∧ PullsTo g A' N := by
  obtain ⟨n,f,hn,hf⟩ := h
  obtain ⟨H,hH,_⟩ := principalExists (g.pull.symm f) ((map_ne_zero _).mpr hf.1)
  have he : PullsTo g H (n • (N-M)) := by
    intro Q
    rw [hf.2]
    have hp := EquationOn.pullCoeff (V := ⊤) ⟨hH.1,fun P _ => hH.2 P⟩ g Q trivial
    rwa [g.pull.apply_symm_apply] at hp
  let E := (-(n:ℝ)⁻¹) • H
  have hE : QPrincipal E := by
    simpa only [Rat.cast_neg,Rat.cast_inv,Rat.cast_natCast] using
      qpRat (show QPrincipal H from ⟨1,_,one_pos,by rw [one_smul];exact hH⟩) (-((n:ℚ)⁻¹))
  refine ⟨A-E,ampleOfRelation v hz ha (c := 1) one_pos ((qpRel hE v.f).symm.congrDiff
    (by rw [one_smul];abel)),?_⟩
  have h' := pullsSub g hm (pullsSmul g he (-(n:ℝ)⁻¹))
  rw [neg_smul (n:ℝ)⁻¹ (n • (N-M)),← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_pos.mpr hn).ne',sub_neg_eq_add,add_sub_cancel] at h'
  exact h'

theorem mirrorWall (a : InitialMap C T q) (hw : w.succ = o.castSucc)
    (ho : F.v o.castSucc = (J.a,J.b)) (A : WallMap T o) :
    ∃ M : Divisor A.V, Ample A.v.f M ∧ PullsTo A.g M (wall (mirror F) (reverse T).E w.rev) ∧
      Ample A.g.f (-(reverse T).total) ∧ Ample A.g.f (-((reverse T).E w.rev.castSucc).divisor) := by
  have h : Ample A.g.f (-(reverse T).total) := by
    rw [total_reverse]
    apply ampleOfRelation A.g a.normal A.negative.1 (c := -(D.ρ:ℝ))
      (neg_pos.mpr (by exact_mod_cast PencilSwap.neg J))
    have hh : QPrincipal (FanBase.second F T.E + (D.ρ:ℝ) • T.total) := by
      apply pullRelation q D.dlt.1.2.1.1 D.relation
      simpa only [neg_smul,sub_neg_eq_add] using pullsSub q a.second (pullsSmul q a.first (-(D.ρ:ℝ)))
    exact (qpRel hh A.g.f).symm.congrDiff (by rw [neg_smul,smul_neg,neg_neg,zero_sub,neg_add,sub_eq_add_neg])
  have he : (reverse T).E w.rev.castSucc = T.E o.castSucc := by
    change T.E w.rev.castSucc.rev = _
    rw [Fin.rev_castSucc,Fin.rev_rev,hw]
  obtain ⟨M,hm,hM⟩ := shift A.g A.v A.proper.2.1.2.1 A.wallClass.1 A.wallClass.2 (changes a hw ho)
  exact ⟨M,hm,by rw [wall_reverse];exact hM,h,by rw [he];exact A.negative.2⟩

end BCHM.Comparison.Sector
end
