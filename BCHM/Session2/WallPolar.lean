module

public import BCHM.Session2.WallValues
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The old polarization on the affine wall chart. The determinant of
two consecutive rays is one. Thus the torus character attached to the
second ray vanishes to order one on the first and has order zero on the
second. Combining this with the old principal relation gives the slope
required in the jet criterion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallChart
variable {k : Type u} [Field k] {X W Y : Variety k} {D : TwoFloors X W} {C : Crossing D}
  {m : ℕ} {F : Fan m} {i : Fin m} {R : FanModel F W} {p : Modification R.Y X}
  {B : View R i Y}

def weight (C : Crossing D) (v : Ray) : ℕ := ((C.h : ℤ) * v.2 + C.l * v.1).toNat

theorem weight_eq (C : Crossing D) (v : Ray) (h : 0 ≤ slope D.ρ v) :
    (weight C v : ℤ) = (C.h:ℤ)*v.2+C.l*v.1 := by
  have hh : 0 < (C.h:ℚ) := Nat.cast_pos.mpr C.positive
  rw [slope,C.slope] at h
  apply Int.toNat_of_nonneg
  have h' : (0:ℚ) ≤ (C.h:ℚ)*v.2+C.l*v.1 := by
    have he := mul_nonneg hh.le h
    rw [mul_add,← mul_assoc (C.h:ℚ) (_ / _),mul_div_cancel₀ _ hh.ne'] at he
    exact he
  exact_mod_cast h'

theorem weight_real (C : Crossing D) (v : Ray) (h : 0 ≤ slope D.ρ v) :
    (weight C v : ℝ) = (C.h:ℝ)*v.2+C.l*v.1 := by
  rw [← Int.cast_natCast,weight_eq C v h]
  push_cast
  rfl

theorem weight_ratioAt (C : Crossing D) (v : Ray) (h : 0 ≤ slope D.ρ v) :
    (weight C v : ℚ) / C.h = slope D.ρ v := by
  have hd : (C.h : ℚ) ≠ 0 := (Nat.cast_pos.mpr C.positive).ne'
  rw [slope,C.slope,← Int.cast_natCast,weight_eq C v h]
  push_cast
  field_simp

theorem positiveAt (C : Crossing D) (v : Ray) (h : 0 < slope D.ρ v) :
    0 < weight C v := by
  have hp := (weight_ratioAt C v h.le).symm ▸ h
  have he := (lt_div_iff₀ (Nat.cast_pos.mpr C.positive : (0:ℚ) < C.h)).mp hp
  rw [zero_mul] at he
  exact Nat.cast_pos.mp he

theorem slopeNext {ρ : ℚ} (F : Fan m) (i : Fin m) (h : 0 ≤ ρ) :
    0 < slope ρ (F.v i.succ) := by
  have hn : 0 < (F.v i.succ).2 := by
    simpa [F.first,det] using FanBase.positive F 0 i.succ (by simp)
  exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hn) (mul_nonneg h (Nat.cast_nonneg _))

theorem slopeNonneg {ρ : ℚ} (v : Ray) (h : 0 ≤ ρ) : 0 ≤ slope ρ v :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg h (Nat.cast_nonneg _))

theorem weight_ratio (C : Crossing D) (h : 0 ≤ D.ρ) (v : Ray) :
    (weight C v : ℚ) / C.h = slope D.ρ v :=
  weight_ratioAt C v (slopeNonneg v h)

structure Polar (B : View R i Y) (C : Crossing D) where
  P : Divisor Y
  Q : Divisor Y
  first : Principal ((F.v i.castSucc).1 • B.E.divisor + (F.v i.succ).1 • B.N.divisor - P)
    (B.move D C.t)
  second : Principal ((F.v i.castSucc).2 • B.E.divisor + (F.v i.succ).2 • B.N.divisor - Q)
    (B.move D C.u)

theorem polar (B : View R i Y) (C : Crossing D) : Nonempty (Polar B C) := by
  obtain ⟨P,hP,_⟩ := principalExists (B.move D C.t) ((map_ne_zero _).mpr C.divt.1)
  obtain ⟨Q,hQ,_⟩ := principalExists (B.move D C.u) ((map_ne_zero _).mpr C.divu.1)
  refine ⟨⟨(F.v i.castSucc).1 • B.E.divisor + (F.v i.succ).1 • B.N.divisor - P,
    (F.v i.castSucc).2 • B.E.divisor + (F.v i.succ).2 • B.N.divisor - Q,?_,?_⟩⟩
  · rw [sub_sub_cancel]; exact hP
  rw [sub_sub_cancel]; exact hQ

namespace Polar
variable (A : Polar B C)

theorem integral : IntegralDiv A.P := by
  intro L
  obtain ⟨a,ha⟩ := primeIntegral B.E L
  obtain ⟨b,hb⟩ := primeIntegral B.N L
  refine ⟨(F.v i.castSucc).1 * a + (F.v i.succ).1 * b - ord L (B.move D C.t),?_⟩
  have h := A.first.2 L
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,ha,hb] at h
  push_cast
  linarith

theorem avoids (a : InitialMap C R p) : A.P B.E = 0 ∧ A.Q B.E = 0 ∧
    A.P B.N = 0 ∧ A.Q B.N = 0 := by
  have h := A.first.2 B.E
  have h' := A.second.2 B.E
  have e := A.first.2 B.N
  have e' := A.second.2 B.N
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Prime.divisor,
    Finsupp.single_apply,if_pos rfl,ite_true,if_neg B.neq,if_neg B.neq.symm,mul_one,mul_zero,
    add_zero,zero_add,B.leftValue a,B.rightValue a,a.firstValue,a.secondValue,
    Int.cast_natCast] at h h' e e'
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem old (a : InitialMap C R p) {L : Prime Y} (he : B.E ≠ L) (hn : B.N ≠ L)
    {S : Prime X} (hs : S ≠ D.S) (ha : S ≠ D.A)
    (hv : ∀ f : X.F, ord L (B.move D f) = ord S f) :
    A.P L = C.P S ∧ A.Q L = C.Q S := by
  have h := A.first.2 L
  have h' := A.second.2 L
  rw [hv,← C.divt.2] at h
  rw [hv,← C.divu.2] at h'
  simp [Prime.divisor,he,hn,hs.symm,ha.symm] at h h'
  exact ⟨h,h'⟩

theorem relation (a : InitialMap C R p) :
    Principal (C.h • A.Q + C.l • A.P) (B.move D C.z) := by
  refine ⟨(map_ne_zero _).mpr C.divz.1,fun L => ?_⟩
  by_cases he : B.E = L
  · rw [← he,B.leftValue a,a.thirdValue]
    simp [(A.avoids a).1,(A.avoids a).2.1]
  by_cases hn : B.N = L
  · rw [← hn,B.rightValue a,a.thirdValue]
    simp [(A.avoids a).2.2.1,(A.avoids a).2.2.2]
  obtain ⟨P,hs,ha,hv⟩ := B.oldValue a L he hn
  rw [hv,← C.divz.2]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,(A.old a he hn hs ha hv).1,
    (A.old a he hn hs ha hv).2]

theorem regradeAt (a : InitialMap C R p) (pos : 0 < slope D.ρ (F.v i.succ)) :
    LinEq (weight C (F.v i.succ) • A.P) (C.h • B.E.divisor) := by
  let t := B.move D C.t
  let u := B.move D C.u
  let z := B.move D C.z
  have ht : t ≠ 0 := A.first.1
  have hu : u ≠ 0 := A.second.1
  have hz : z ≠ 0 := (A.relation a).1
  let r := (F.v i.succ).1
  let s := (F.v i.succ).2
  refine ⟨(u^r/t^s)^C.h * z^r,mul_ne_zero
    (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ ht))) (pow_ne_zero _ hz),
    fun L => ?_⟩
  have hdet := F.regular i
  have hh : (F.v i.castSucc).1 * (s:ℝ) - (F.v i.castSucc).2 * (r:ℝ) = 1 := by
    unfold det at hdet
    exact_mod_cast hdet
  have he := weight_real C _ pos.le
  rw [ord,Scheme.ord_mul (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ ht)))
    (pow_ne_zero _ hz),Scheme.ord_pow,Scheme.ord_pow,Scheme.ord_div _ (pow_ne_zero _ hu)
    (pow_ne_zero _ ht),Scheme.ord_pow,Scheme.ord_pow]
  push_cast
  rw [← show _ = (Y.S.ord t L.val : ℝ) from A.first.2 L,
    ← show _ = (Y.S.ord u L.val : ℝ) from A.second.2 L,
    ← show _ = (Y.S.ord z L.val : ℝ) from (A.relation a).2 L]
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,
    zsmul_eq_mul]
  dsimp [r,s] at *
  linear_combination (C.h:ℝ) * B.E.divisor L * hh + A.P L * he

end Polar
end BCHM.Comparison.WallChart
end
