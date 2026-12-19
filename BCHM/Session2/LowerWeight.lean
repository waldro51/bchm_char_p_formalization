module
public import BCHM.Session2.LowerMargins
import BCHM.Session2.AmbientWeight
import BCHM.Session1.Linear
import BCHM.Divisors
import BCHM.Adjunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Restriction of the shifted weight and the estimate on the final
ambient modification. All divisors involving the still real polarization
are pulled back before using any rounding. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.ShiftTest
open Session1
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n}
  {M : Envelope A} {D : Divisor M.V}

set_option maxHeartbeats 800000 in
theorem chartTwist [IsAlgClosed k] (S : ShiftTest M) (V : Chart M D) {P : Divisor A.S}
    {P' R H₀ E W : Divisor V.Y} {C Ξ : Divisor M.T} {i : ℕ} (η : ℚ)
    (hp : Restriction A.ν.ι A.P P) (hp' : PullsTo V.r P P')
    (hr : PullsTo V.π (S.V₀ - C + Ξ - S.Λ) R)
    (hh : PullsTo V.π (S.K.K + Ξ) H₀) (he : PullsTo V.π (S.U i) E)
    (hw : PullsTo V.π (S.C i + C) W) :
    ∃ (L : Divisor A.S) (Z : Divisor V.Y), ProperRestriction A.ν.ι (S.twist η) L ∧
      RCartier L ∧ PullsTo V.r L Z ∧
      R + E - (η:ℝ) • (P'-V.H) = Z + (S.slope η i:ℝ) • V.H - (W-H₀) := by
  obtain ⟨L₁,Z₁,h₁,hl₁,hz₁,ht₁⟩ := V.correction S.eq
  obtain ⟨L₂,Z₂,h₂,hl₂,hz₂,ht₂⟩ := V.correction S.target
  have hP : RCartier P := by
    obtain ⟨d,hd,_,hc,_⟩ := hp
    exact Ambient.realIndex ⟨d,hd,hc⟩
  refine ⟨L₁-L₂-(η:ℝ) • P,Z₁-Z₂-(η:ℝ) • P',?_,
    realSub (realSub hl₁ hl₂) (realSmul hP _),?_,?_⟩
  · simpa only [twist,sub_eq_add_neg,neg_smul] using
      Adjunction.properLinear (Adjunction.properSub h₁ h₂) (rationalProper hp) (-(η:ℝ))
  · intro Q
    rw [Finsupp.sub_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
    exact coeffSub (coeffSub (hz₁ Q) (hz₂ Q)) (coeffSmul (hp' Q) _)
  have hid : S.V₀ - C + Ξ - S.Λ + S.U i =
      (S.G - (S.J.θ:ℝ) • M.H) - (S.K.K + S.Λ - (S.c:ℝ) • M.H) +
        ((S.slope η i:ℝ) - (η:ℝ)) • M.H - ((S.C i+C)-(S.K.K+Ξ)) := by
    rw [← sub_eq_iff_eq_add'.mpr (S.error i),← Nat.cast_smul_eq_nsmul ℝ]
    simp only [slope,Rat.cast_add,Rat.cast_sub,Rat.cast_natCast]
    module
  ext Q
  have hc := coeffAdd (hr Q) (he Q)
  rw [hid] at hc
  have hk := hc.unique (coeffSub (coeffAdd (coeffSub (ht₁ Q) (ht₂ Q))
    (coeffSmul (V.pull.2 Q) _)) (coeffSub (hw Q) (hh Q))) M.normal
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [hk]
  ring

theorem shiftedIntegral (S : ShiftTest M) (i : ℕ) : IntegralDiv (S.m i • A.P + S.J.J) := by
  intro Q
  obtain ⟨a,ha⟩ := A.integral Q
  obtain ⟨b,hb⟩ := S.J.integral Q
  exact ⟨S.m i * a + b,by simp [ha,hb,nsmul_eq_mul]⟩

set_option maxHeartbeats 1200000 in
theorem finalWeight [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (S : ShiftTest M) (V : Chart M D) (ha : Approximable A V.r V.B V.H)
    {i : ℕ} {η : ℚ} (hη : 0 < η) (hb : 0 < S.slope η i)
    {c : ℝ} (hc : 0 < c) {Z W H R : Divisor V.Y} (hr : 0 ≤ R)
    {L : Divisor A.S} (hl : ProperRestriction A.ν.ι (S.twist η) L)
    (hlr : RCartier L) (hz : PullsTo V.r L Z)
    (h : (4*c) • (V.B + R) ≤ Z + (S.slope η i:ℝ) • V.H - (W-H)) :
    ∃ (l : ℕ) (U : Ambient.Model V.ambient l) (F : Divisor U.Y)
        (G W' H' R' : Divisor U.Z),
      Ample (U.g.f ≫ A.smallMap.f) F ∧ F U.L = 0 ∧ Restriction U.ν.ι F G ∧
      PushesTo U.g (U.K.K + U.L.divisor + RoundUp F) (S.m i • A.P + S.J.J) ∧
      PullsTo U.h W W' ∧ PullsTo U.h H H' ∧ PullsTo U.h R R' ∧ 0 ≤ R' ∧
      c • (U.B + R') ≤ G - (W'-H') := by
  let b := S.slope η i
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  let ε := c/(b:ℝ)
  have hε : 0 < ε := div_pos hc hb'
  obtain ⟨l,hl',hlo⟩ := ha ε hε
  let r : ℚ := b/l
  have hrl : (r:ℝ)*l = b := by simp [r,div_mul_cancel₀ _ (Nat.cast_pos.mpr hl'.1 : (0:ℝ) < l).ne']
  have hpos : 0 < r := div_pos hb (Nat.cast_pos.mpr hl'.1)
  obtain ⟨U⟩ := Ambient.model hp V.ambient l
  obtain ⟨Z',hZ,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real Z)
  obtain ⟨W',hW,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real W)
  obtain ⟨H',hH,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real H)
  obtain ⟨R',hR,_⟩ := pullbackExists V.normal U.ν.normal U.h _ (V.real R)
  have hr' := effectivePullback U.h V.normal U.ν.normal R R' (V.real R) hr hR
  have hL := PullsTo.compose U.eq.2.2.symm A.ν.normal V.normal hz hZ hlr
  obtain ⟨hamp,hq,h0⟩ := S.ample hη
  have hsum : (r:ℝ) • l • A.P + S.twist η =
      S.m i • A.P + S.J.J - (A.K.K + A.L.divisor + S.B) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ l,smul_smul,hrl,← Nat.cast_smul_eq_nsmul ℝ]
    simp only [twist,b,slope,Rat.cast_add,Rat.cast_sub,Rat.cast_natCast]
    module
  obtain ⟨F,G,hF,hFL,hG,hpush,hm⟩ := U.weight r hpos hamp hq h0 (S.shiftedIntegral i)
    S.lowered.1 (fun Q => (S.lowered.2.1 Q).trans_lt (A.Bsmall Q)) hsum hl hL c hc
  refine ⟨l,U,F,G,W',H',R',hF,hFL,hG,hpush,hW,hH,hR,hr',fun Q => ?_⟩
  obtain ⟨a,ha'⟩ := coeffExists U.h Q (V.real V.H)
  have hlb := V.lowerAt U hlo Q (coeffSub ha' (coeffSmul (U.bad.1 Q) ε))
  have hlow := mul_le_mul_of_nonneg_left hlb (show 0 ≤ (r:ℝ) by exact_mod_cast hpos.le)
  rw [← mul_assoc,hrl,mul_sub,← mul_assoc,show (b:ℝ)*ε = c from mul_div_cancel₀ _ hb'.ne'] at hlow
  have hcmp := (coeffSub (coeffSub (coeffAdd (hZ Q) (coeffSmul ha' (b:ℝ)))
    (coeffSub (hW Q) (hH Q))) (coeffSmul (coeffAdd (U.bad.1 Q) (hR Q)) (4*c))).nonneg
    V.normal (sub_nonneg.mpr h)
  have haux := hm Q
  change (c • (U.B + R')) Q ≤ (G - (W'-H')) Q
  simp only [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at haux ⊢
  linarith only [hlow,haux,hcmp,mul_nonneg hc.le (show 0 ≤ U.B Q from U.bad.2.2 Q),
    mul_nonneg hc.le (show 0 ≤ R' Q from hr' Q)]

end BCHM.Comparison.ShiftTest
end
