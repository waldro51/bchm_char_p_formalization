module

public import BCHM.Session2.AmbientAmple
import BCHM.Session1.Linear
import BCHM.Session5.Principal
import BCHM.Numerical
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Choose one ample weight with specified restriction and rounded
pushforward. In the shifted comparison the unrounded ambient target
is allowed to contain any integral Weil divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Comparison.Ambient
open Session1
variable {k : Type u} [Field k] {X Y W : Variety k} {n : ℕ} {A : Setup k n}
  {V : Input A X} {l : ℕ}

theorem realIndex {D : Divisor X} (h : QCartier D) : RCartier D := by
  obtain ⟨m,hm,hc⟩ := h
  have hm' : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hr := realSmul (realCartier hc) (m:ℝ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hm',one_smul] at hr

theorem negative [IsAlgClosed k] (A : Setup k n) :
    Ample A.smallMap.f (-(A.K.K + A.L.divisor + A.B)) := by
  let D := A.K.K + A.L.divisor + A.B - (A.coeff:ℝ) • A.P
  obtain ⟨m,t,hm,ht⟩ := A.relation
  have h : RelLinEq A.smallMap.f (-D) 0 := by
    refine ⟨1,fun _ => -(m:ℝ)⁻¹,fun _ => m • D,fun _ => Session5.principalTwist ht _,?_⟩
    rw [sub_zero,Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,neg_smul,smul_smul,
      inv_mul_cancel₀ (Nat.cast_pos.mpr hm).ne',one_smul]
  have hn := numericalOfLinear _ A.smallMap.projective A.normalX _ _ h
  have hr : RCartier (-D) := by simpa using hn.1
  have hnef := (nefCurveCriterion _ A.smallMap.projective A.normalX _ hr).mpr
    fun C h => le_of_eq (by simpa using (hn.2 C h).symm)
  have hc : 0 < (A.coeff:ℝ) := by exact_mod_cast A.positive
  have he := ampleAddNef _ A.smallMap.projective A.normalX _ _ (scaleAmple A.ample hc) hnef
  rw [smul_neg] at he
  unfold D at he
  rwa [neg_sub,← add_sub_assoc,neg_add_cancel,zero_sub] at he

theorem round (a b c d : ℝ) (ha : ∃ i : ℤ, a = i) (hb : ∃ i : ℤ, b = i)
    (hc : 0 ≤ c) (hc' : c < 1) (h : d = a - (b+c)) : b + (⌈d⌉:ℝ) = a := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  have he : ⌈d⌉ = i-j := by
    apply le_antisymm
    · apply Int.ceil_le.mpr
      rw [Int.cast_sub]
      linarith
    · have ht : i-j < ⌈d⌉+1 := by
        rw [← Int.cast_lt (R := ℝ),Int.cast_sub,Int.cast_add,Int.cast_one]
        linarith [Int.le_ceil d]
      omega
  rw [he,Int.cast_sub]
  abel

theorem Model.roundPush (U : Model V l) {F : Divisor U.Y} {D B : Divisor A.X}
    (hd : IntegralDiv D) (hb : 0 ≤ B) (hb' : ∀ Q, B Q < 1)
    (h : PushesTo U.g F (D-(A.K.K+A.L.divisor+B))) :
    PushesTo U.g (U.K.K + U.L.divisor + RoundUp F) D := by
  intro P Q he
  have hL : U.L.divisor Q = A.L.divisor P := by
    have hq : U.L = Q ↔ A.L = P := by
      constructor
      · intro hh
        exact Subtype.ext (U.eq.1.symm.trans (hh.symm ▸ he))
      rintro rfl
      exact (U.g.primeOver A.normalX A.L).unique U.eq.1 he
    simp [Prime.divisor,Finsupp.single_apply,hq]
  rw [Finsupp.add_apply,Finsupp.add_apply,U.push P Q he,hL,RoundUp,Finsupp.mapRange_apply]
  refine round _ _ (B P) _ (hd P) ?_ (hb P) (hb' P) ?_
  · obtain ⟨i,hi,_⟩ := A.K.coeff P
    obtain ⟨j,hj⟩ := primeIntegral A.L P
    exact ⟨i+j,by rw [Int.cast_add,hi,hj]⟩
  · simpa only [Finsupp.sub_apply,Finsupp.add_apply] using h P Q he

theorem Model.weight [IsAlgClosed k] (U : Model V l) {D B J : Divisor A.X}
    {L : Divisor U.Z} (r : ℚ) (hr : 0 < r) (hd : Ample A.smallMap.f D)
    (hq : QCartier D) (hz : D A.L = 0) (hj : IntegralDiv J)
    (hb : 0 ≤ B) (hb' : ∀ Q, B Q < 1)
    (he : (r:ℝ) • l • A.P + D = J-(A.K.K+A.L.divisor+B))
    {H : Divisor A.S} (hres : ProperRestriction A.ν.ι D H) (hL : PullsTo U.a H L)
    (c : ℝ) (hc : 0 < c) :
    ∃ (F : Divisor U.Y) (G : Divisor U.Z), Ample (U.g.f ≫ A.smallMap.f) F ∧
      F U.L = 0 ∧ Restriction U.ν.ι F G ∧
      PushesTo U.g (U.K.K + U.L.divisor + RoundUp F) J ∧
      (r:ℝ) • U.N + L - c • U.B ≤ G := by
  obtain ⟨M,hM,_,hm⟩ := pullbackExists A.normalX U.normal U.g D (ampleReal hd)
  obtain ⟨δ,hδ,hcost,ha,hi⟩ := U.perturb hM hd hq r hr c hc
  let F := (r:ℝ) • U.H + M - (δ:ℝ) • U.E
  have hf : PushesTo U.g F (J-(A.K.K+A.L.divisor+B)) := by
    rw [← he]
    intro P Q h
    have hQ : U.E Q = 0 := Classical.byContradiction fun hn =>
      (U.exceptional.2.2.2 Q).mp hn (by rw [h,P.property])
    simp only [F,Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,
      U.moving.2.2 P Q h,hm P Q h,hQ,smul_zero,sub_zero]
  have h0 : F U.L = 0 := by
    have hE : U.E U.L = 0 := Classical.byContradiction fun hn =>
      (U.exceptional.2.2.2 U.L).mp hn (by rw [U.eq.1,A.L.property])
    unfold F
    rw [Finsupp.sub_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
      hE,hm _ _ U.eq.1,hz,U.moving.2.2 _ _ U.eq.1]
    simp [A.Pavoids]
  obtain ⟨G,hg,_,_⟩ := restrictionExists U.normal U.ν hi h0
  have hm' := properPull A.ν U.g U.a U.eq.2.1 A.normalX hres hz (ampleReal hd) hM hL
  have hp := Adjunction.properLinear
    (Adjunction.properLinear hm' (rationalProper U.resH) (r:ℝ))
    (rationalProper U.resE) (-(δ:ℝ))
  rw [neg_smul,neg_smul,← sub_eq_add_neg,← sub_eq_add_neg,add_comm M,add_comm L] at hp
  refine ⟨F,G,ha,h0,hg,U.roundPush hj hb hb' hf,?_⟩
  rw [Adjunction.properUnique U.normal (rationalProper hg) hp]
  exact sub_le_sub_left hcost _

end BCHM.Comparison.Ambient
end
