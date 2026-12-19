module

public import BCHM.Session3.GStepsConductor
import BCHM.Session2.Shifts
import BCHM.Session2.AdjunctionRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover a complementary function of exact pole order from a
nonzero lifted conductor section. The balancing coefficient is rational. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Comparison
variable {k : Type u} [Field k] {p n : ℕ} {A : Setup k n} {T : Target A}
    {t : A.X.F} {θ : ℚ} {m : ℕ}

theorem lift_conductor [IsAlgClosed k] [CharP k p] (hp : p.Prime) (hc : FullComparison p T)
    (ht : Principal (A.L.divisor-A.P) t) {C : Divisor T.T}
    (h : KltPair T.K.K C) (hθ : 0 < θ) :
    ∃ (m : ℕ) (f : A.X.F) (M : Divisor A.X) (D : Divisor T.T),
      0 < m ∧ ord A.L f = -(m:ℤ) ∧ 0 ≤ M ∧
      Principal (M + ord A.L f • A.L.divisor) f ∧
      Shifted T M (m:ℚ) D ∧ 0 ≤ D ∧ KltPair T.K.K (C+((θ:ℝ)/m) • D) := by
  obtain ⟨m,s,D,hm,hs,hD,hpos,hk⟩ := conductor_section hp hc h hθ
  obtain ⟨v,⟨u,hu,hv⟩,rfl⟩ := hs
  have hv0 : v ≠ 0 := (map_ne_zero _).mp hD.1
  have hu0 : u ≠ 0 := by
    intro e
    rw [e] at hv
    exact hv0 (restrictUnique hv ⟨0,map_zero _,map_zero (A.ν.ι.stalkMap _).hom⟩)
  have ho := Adjunction.orderOfRestriction A.normalX A.ν.generic hv hv0
  have hsec : u ∈ Sections (m • A.P) := by simpa using hu
  obtain ⟨F,hF,-⟩ := principalExists _ hu0
  let M := F + m • A.P
  have he : 0 ≤ M := by
    intro Q
    unfold M
    rw [Finsupp.zero_apply,Finsupp.add_apply,hF.2]
    exact sectionAtPrime hsec hu0 Q
  have hM : Principal (M - ((m:ℚ):ℝ) • A.P) u := by
    simpa only [M,Rat.cast_natCast,Nat.cast_smul_eq_nsmul,add_sub_cancel_right] using hF
  have hi : IntegralDiv M := by
    intro Q
    obtain ⟨a,ha⟩ := A.integral Q
    exact ⟨ord Q u + (m:ℤ)*a,by simp [M,hF.2,ha,nsmul_eq_mul]⟩
  have hz : M A.L = 0 := by simp [M,hF.2,ho,A.Pavoids]
  let J : Shift A := ⟨M,(m:ℚ),hi,hz,1,u,one_pos,by rwa [one_smul]⟩
  obtain ⟨G,hG,-⟩ := hc.2.1 J
  have hs' : Principal (G - ((m:ℚ):ℝ) • T.H) (T.transport v) :=
    shiftPrincipal T M _ G hG u v hM hv hv0
  rw [Rat.cast_natCast,Nat.cast_smul_eq_nsmul] at hs'
  have hge : G = D := sub_left_inj.mp (show G-m • T.H = D-m • T.H from
    Finsupp.ext fun Q => (hs'.2 Q).trans (hD.2 Q).symm)
  let f := u * t^(-(m:ℤ))
  have hto : ord A.L t = 1 := by
    have ht' := ht.2 A.L
    simpa [A.Pavoids,Prime.divisor] using ht'.symm
  have hf : ord A.L f = -(m:ℤ) := by
    simp only [f,ord,Scheme.ord_mul hu0 (zpow_ne_zero _ ht.1),Scheme.ord_zpow]
    unfold ord at ho hto
    rw [ho,hto,mul_one,zero_add]
  refine ⟨m,f,M,D,hm,hf,he,?_,hge ▸ hG,hpos,hk⟩
  rw [hf]
  have e : M + -(m:ℤ) • A.L.divisor = F + -(m:ℤ) • (A.L.divisor-A.P) := by
    simp only [M,neg_smul,natCast_zsmul,smul_sub]
    abel
  rw [e]
  exact principalMul hF (principalZPow ht _)

end BCHM.Graphs.SystemGap
end
