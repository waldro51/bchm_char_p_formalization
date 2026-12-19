module

public import BCHM.Session2.WallCoefficients
import BCHM.Session2.Primitive
import BCHM.Session2.LocalOrders
import BCHM.Session2.WallAffine
import BCHM.Session2.ResolutionStalk
import BCHM.Session3.GStepsSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Upper and lower tests for the ample systems after a wall. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R U : FanModel F W} {p : Modification R.Y X}
  {L : Divisor U.Y}

theorem InitialMap.oldNonnegative (a : InitialMap C R p) {l : ℕ} {f : X.F}
    (hf : f ∈ Sections (l • C.P)) (j) : 0 ≤ ord (R.E j) (p.pull f) := by
  have hr : Reg (p.f (R.E j).val) f := by
    apply regOfLocal D.dlt.1.2.1.1
    by_cases hz : f = 0
    · exact .inl hz
    refine .inr fun P hP => ?_
    have he : C.P P = 0 := by
      by_contra h
      exact C.avoids.1 ((hP.trans (a.specializes j)).mem_closed
        (Graphs.support_closed _) (Graphs.support_of_coeff h))
    simpa [he] using sectionAtPrime hf hz P
  obtain ⟨s,hs⟩ := hr
  exact Primitive.nonnegative (show Reg (R.E j).val (p.pull f) from
    ⟨p.f.stalkMap _ s,by rw [← hs,Resolution.stalk_comm]⟩) (specializes_refl _)

namespace OldFrame
variable (a : InitialMap C R p) (tr : Tracks R U) (hl : OldFrame C U L)
include a tr hl

theorem systemTest (i : Fin m) (n l : ℕ) {f : X.F} (hf : f ≠ 0) :
    image U D f ∈ Sections (l • (L+n • wall F U.E i)) ↔
      (∀ P, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f : ℝ) + (l • C.P) P) ∧
      ∀ j, 0 ≤ (ord (R.E j) (p.pull f) : ℝ) + l*(n:ℝ)*wall F U.E i (U.E j) := by
  have hoff (P) (hp : P ∉ Set.range U.E) :
      (l • (L+n • wall F U.E i)) P = ((l : ℤ) • L) P := by
    simp [wallOff U i P hp]
  rw [test a tr hl hoff hf,natCast_zsmul]
  simp only [Finsupp.smul_apply,Finsupp.add_apply,zero a tr hl,nsmul_eq_mul,zero_add,mul_assoc]

theorem oldSection (i : Fin m) (n : ℕ) {l : ℕ} {f : X.F}
    (hf : f ∈ Sections (l • C.P)) : image U D f ∈ Sections (l • (L+n • wall F U.E i)) := by
  by_cases hz : f = 0
  · exact fun _ => .inl (by rw [hz,map_zero])
  apply (systemTest a tr hl i n l hz).mpr
  exact ⟨fun P _ _ => sectionAtPrime hf hz P,fun j =>
    add_nonneg (by exact_mod_cast a.oldNonnegative hf j)
      (mul_nonneg (by positivity) (effective U i (U.E j)))⟩

theorem adjacent {n l : ℕ} {f : X.F} (hf : f ≠ 0)
    (hs : image U D f ∈ Sections (l • (L+n • wall F U.E i))) :
    (∀ P, P ≠ D.S → P ≠ D.A → 0 ≤ (ord P f : ℝ) + ((l:ℤ) • C.P) P) ∧
      0 ≤ ord (R.E i.castSucc) (p.pull f) ∧ 0 ≤ ord (R.E i.succ) (p.pull f) ∧
      ∀ j : Fin m, j.succ = i.castSucc → -((l*n:ℕ):ℤ) ≤ ord (R.E j.castSucc) (p.pull f) := by
  obtain ⟨h,hh⟩ := (systemTest a tr hl i n l hf).mp hs
  have hi : i.castSucc ≤ i.succ := Nat.le_succ _
  refine ⟨by rwa [natCast_zsmul],?_,?_,fun j hj => ?_⟩
  · have h' := hh i.castSucc
    rw [wallZero U i _ le_rfl hi,mul_zero,add_zero] at h'
    exact_mod_cast h'
  · have h' := hh i.succ
    rw [wallZero U i _ hi le_rfl,mul_zero,add_zero] at h'
    exact_mod_cast h'
  have h' := hh j.castSucc
  rw [wallBefore U i j hj,mul_one] at h'
  exact_mod_cast neg_le_iff_add_nonneg.mpr h'

end OldFrame
end BCHM.Comparison.WallChart
end
