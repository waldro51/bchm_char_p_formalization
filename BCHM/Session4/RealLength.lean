module

public import BCHM.Session4.Rays
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {K B D G : Divisor X} {α : CurveClass X} {n : ℕ}

theorem coneSmul [IsAlgClosed k] (hx : IsNormal X.S) (hd : RCartier D) (t : ℝ)
    (hα : α ∈ Cone π) : α (t • D) = t * α D := by
  have hz := cone_linear hx realZero realZero 1 hα
  simp only [smul_zero, zero_add, one_mul] at hz
  have hzero : α 0 = 0 := by linarith
  simpa only [zero_add, hzero] using cone_linear hx realZero hd t hα

/-- Minimize the degree on a finite rational presentation of the adjoint.
Only one rational vertex is needed for both length estimates. -/
theorem rationalVertex [IsAlgClosed k] (hx : IsNormal X.S) (hα : α ∈ Cone π)
    (hh : K+B ∈ convexHull ℝ
      {D : Divisor X | ∃ B' : Divisor X, D = K+B' ∧ LC K B' ∧ RationalDiv B' ∧ QCartier D}) :
    ∃ B' : Divisor X, LC K B' ∧ RationalDiv B' ∧ α (K+B') ≤ α (K+B) := by
  by_contra! h
  let T := {G : Divisor X | RCartier G ∧ α (K+B) < α G}
  have hc : Convex ℝ T := by
    rintro A ⟨ha, ha'⟩ D ⟨hd, hd'⟩ a b hab hb hs
    have he := cone_linear hx (realSmul ha a) hd b hα
    rw [coneSmul hx ha a hα] at he
    refine ⟨realAdd (realSmul ha a) (realSmul hd b), ?_⟩
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_left ha'.le hab
    have h₂ := mul_le_mul_of_nonneg_left hd'.le hb
    rcases hab.eq_or_lt with h0 | hpos
    · rw [← h0, zero_add] at hs
      simpa [← h0, hs]
    · linarith [mul_lt_mul_of_pos_left ha' hpos, congrArg (fun t => t * α (K+B)) hs]
  have hm : K+B ∈ T := by
    refine convexHull_min ?_ hc hh
    rintro _ ⟨B', rfl, hlc, hr, _⟩
    exact ⟨hlc.2.1.2.2, h B' hlc hr⟩
  exact (lt_irrefl _ hm.2)

theorem compareLength (hd : RCartier D) (hg : RCartier G) (h : α G ≤ α D)
    (hn : α D < 0) (hgen : RationalGenerator π G n α) : RationalGenerator π D n α := by
  obtain ⟨C, hv, hr, hcls, hpos, hlen⟩ := hgen
  refine ⟨C, hv, hr, hcls, ?_⟩
  obtain ⟨r, hr', he⟩ := hcls
  have hD : degree C D = r * α D := by
    simpa only [Curve.cls, ite_eq_left hd, Pi.smul_apply, smul_eq_mul] using congrFun he D
  have hG : degree C G = r * α G := by
    simpa only [Curve.cls, ite_eq_left hg, Pi.smul_apply, smul_eq_mul] using congrFun he G
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr' fun h0 => ?_
    simp [hG, ← h0] at hpos
  rw [hD]
  rw [hG] at hlen
  exact ⟨neg_pos.mpr (mul_neg_of_pos_of_neg hr0 hn),
    (neg_le_neg (mul_le_mul_of_nonneg_left h hr')).trans hlen⟩

end BCHM.Session4
end
end
