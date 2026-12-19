module

public import BCHM.Session2.WallDegree
import BCHM.Session2.Coefficients
import BCHM.Session2.Uniform
import BCHM.Session2.Joint
import BCHM.Session2.RestrictedOrders
import BCHM.Session2.Sections
import BCHM.Session4.ExPullback
import BCHM.Divisors
import Mathlib.Tactic.Linarith

/-! Two distinct ample perturbations determine the pullback of the
unperturbed weight. This works even when the second comparison weight
vanishes, as it does at the first step. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.WallCompare
open Session4
variable {k : Type u} [Field k] {Y Z U V F : Variety k} {L : Prime Y}
  {A D : Divisor Y} {B E : Divisor V} {K : Type u} [Field K]

theorem realIndex {D : Divisor Y} (h : QCartier D) : RCartier D := by
  obtain ⟨m,hm,hc⟩ := h
  exact realOfIndex _ _ hm hc

theorem addIndex {D G : Divisor Y} (hd : QCartier D) (hg : QCartier G) :
    QCartier (D+G) := by
  obtain ⟨d,h₁,hD⟩ := hd
  obtain ⟨g,h₂,hG⟩ := hg
  refine ⟨d*g,Nat.mul_pos h₁ h₂,?_⟩
  rw [smul_add,mul_smul,mul_smul,smul_comm d g D]
  exact cartierAdd (cartierNat hD _) (cartierNat hG _)

theorem scaleIndex {D : Divisor Y} (h : QCartier D) (n : ℕ) : QCartier (n • D) := by
  obtain ⟨m,hm,hc⟩ := h
  exact ⟨m,hm,by rw [smul_comm]; exact cartierNat hc n⟩

theorem vary {π : U.S ⟶ Y.S} {H J : Divisor U}
    (h : Restriction π A H) (h' : Restriction π D J) (n : ℕ) :
    Restriction π (A+n • D) (H+n • J) := by
  have hneg : Restriction π (-(n • D)) (-(n • J)) := by
    simpa using restrictionSub (restrictionNat h' 0) (restrictionNat h' n)
  simpa only [sub_neg_eq_add] using restrictionSub h hneg

theorem compareSystems (hy : IsNormal Y.S) (π : Y.S ⟶ Z.S) (hz : IsAffine Z.S)
    (ν : Normalization L U) (hA : QCartier A) (hD : QCartier D) (h0 : A L = 0) (h0' : D L = 0)
    (hv : IsNormal V.S) (hb : QCartier B) (he : QCartier E)
    (c : Modification F V) (d : Modification F U) (hf : IsNormal F.S)
    {σ : K ≃+* U.F} {τ : K ≃+* V.F} (hcd : ∀ t, c.pull (τ t) = d.pull (σ t))
    (h : ∃ N : ℕ, ∀ n ≥ N, Ample π (A+n • D) ∧
      Upper ν σ τ (A+n • D) (B+n • E) ∧ Lower ν σ τ (A+n • D) (B+n • E)) :
    ∃ H J M N, Restriction ν.ι A H ∧ Restriction ν.ι D J ∧ PullsTo d H M ∧ PullsTo c B M ∧
      PullsTo d J N ∧ PullsTo c E N := by
  obtain ⟨H,hr,_,hH⟩ := restrictionExists hy ν hA h0
  obtain ⟨J,hr',_,hJ⟩ := restrictionExists hy ν hD h0'
  obtain ⟨M,hM,_,_⟩ := pullbackExists ν.normal hf d H hH
  obtain ⟨R,hR,_,_⟩ := pullbackExists ν.normal hf d J hJ
  obtain ⟨N,hN⟩ := h
  have hpair (P : Prime F) : PullbackCoeff c B P (M P) ∧ PullbackCoeff c E P (R P) := by
    let x := R P
    have hx := hR P
    obtain ⟨y,hy'⟩ := coeffExists c P (realIndex hb)
    obtain ⟨z,hz'⟩ := coeffExists c P (realIndex he)
    have hh (n : ℕ) (hl : N ≤ n) : M P + n*x = y + n*z := by
      obtain ⟨ha,hu,lo⟩ := hN n hl
      have hx' := coeffSmul hx (n:ℝ)
      have hz'' := coeffSmul hz' (n:ℝ)
      rw [Nat.cast_smul_eq_nsmul] at hx' hz''
      exact coeff hy π hz (addIndex hA (scaleIndex hD n)) ha (by simp [h0,h0'])
        (vary hr hr' n) hv (addIndex hb (scaleIndex he n)) c d hf hcd hu lo P
        (coeffAdd (hM P) hx') (coeffAdd hy' hz'')
    have h₁ := hh N le_rfl
    have h₂ := hh (N+1) (Nat.le_succ _)
    rw [Nat.cast_add,Nat.cast_one] at h₂
    have heq : x = z := by linarith only [h₁,h₂]
    rw [heq] at h₁
    rw [add_right_cancel h₁]
    exact ⟨hy',show PullbackCoeff c E P x by rw [heq]; exact hz'⟩
  exact ⟨H,J,M,R,hr,hr',hM,fun P => (hpair P).1,hR,fun P => (hpair P).2⟩

theorem fromSystems [IsAlgClosed k] (hy : IsNormal Y.S) (π : Y.S ⟶ Z.S) (hz : IsAffine Z.S)
    (ν : Normalization L U) (hA : QCartier A) (hD : QCartier D) (h0 : A L = 0) (h0' : D L = 0)
    (hv : IsNormal V.S) (hb : QCartier B) (he : QCartier E)
    (hn : ∀ C : Curve V, 0 ≤ degree C B)
    (c : Modification F V) (d : Modification F U) (hf : IsNormal F.S)
    {σ : K ≃+* U.F} {τ : K ≃+* V.F} (hcd : ∀ t, c.pull (τ t) = d.pull (σ t))
    (h : ∃ N : ℕ, ∀ n ≥ N, Ample π (A+n • D) ∧
      Upper ν σ τ (A+n • D) (B+n • E) ∧ Lower ν σ τ (A+n • D) (B+n • E))
    (C : Curve Y) (hc : Set.range (⇑C.f) ⊆ L.locus) : 0 ≤ degree C A := by
  obtain ⟨H,_,M,_,hr,_,hM,hM',_⟩ := compareSystems hy π hz ν hA hD h0 h0' hv hb he c d hf hcd h
  refine onPrime hy h0 hr d hf hM (fun Q => ?_) C hc
  by_cases hnc : ∃ x y, c.f (Q.f x) ≠ c.f (Q.f y)
  · rw [degreePullNonconstant c hv hf Q hnc (realIndex hb) hM']
    exact hn _
  push Not at hnc
  exact (degreePullConstant c hv hf Q hnc (realIndex hb) hM').ge

end BCHM.Comparison.WallCompare
end
