module

public import BCHM.Session2.Subdivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Simultaneously meet the pole bounds for the two central charts
and the length bounds for every later jet. -/
@[expose] public section
universe u
namespace BCHM.Comparison.Sector
variable {k : Type u} [Field k] {X W : Variety k} {D : TwoFloors X W} {C : Crossing D}

theorem subdivision (J : PencilWeights C) (N b : ℕ) :
    ∃ (m : ℕ) (F : Fan m) (o w : Fin m), w.succ = o.castSucc ∧
      F.v o.castSucc = (J.a,J.b) ∧ N ≤ (F.v o.succ).1 ∧ N ≤ (F.v w.castSucc).2 ∧
      ∀ i : Fin m, o < i → 2*(b:ℚ) < ((F.v i.castSucc).1 + (F.v i.castSucc).2 : ℚ) *
        slope D.ρ (F.v i.succ) := by
  have hg : 0 < J.g := Nat.gcd_pos_of_pos_left _ J.pos.1
  have ha : 0 < J.a := Nat.div_pos (Nat.le_of_dvd J.pos.2 (Nat.gcd_dvd_right _ _)) hg
  have hb : 0 < J.b := Nat.div_pos (Nat.le_of_dvd J.pos.1 (Nat.gcd_dvd_left _ _)) hg
  have hc : J.a.Coprime J.b := (Nat.coprime_div_gcd_div_gcd hg).symm
  obtain ⟨m,F,o,w,hw,ho,hr,hl,h⟩ := Subdivision.sectorBoth J.a J.b N (2*b) ha hb hc
  refine ⟨m,F,o,w,hw,ho,hr.le,hl,?_⟩
  have hs : D.ρ = -(J.b:ℚ)/J.a := by
    have h₁ : J.b * J.g = J.m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have h₂ : J.a * J.g = J.l := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    rw [J.slope,← h₁,← h₂,Nat.cast_mul,Nat.cast_mul]
    field_simp
  rw [hs]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

end BCHM.Comparison.Sector
end
