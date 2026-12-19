module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsFibreDegree
public import BCHM.Session1.SystemsAlpha
import BCHM.Session1.SystemsLimit
import BCHM.Session1.SystemsTerminal
import BCHM.Session1.SystemsDouble
import BCHM.Session1.SystemsMix
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsCodes
import BCHM.Session1.SystemsPlace
import BCHM.Session1.SystemsHorizontal
import BCHM.Session1.SystemsPrimitive
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.WellQuasiOrder

/-! The alpha estimate in dimension d+1 assumes only horizontal
finiteness in dimensions at most d. No discrepancy bound is needed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Alpha
open Marked
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K B G C D F A : Divisor X}
    {p d : ℕ} [CharP k p] {I : Set ℚ} {t s : ℚ} {g : ℝ}

private def Recorded (p d : ℕ) (I : Set ℚ) (s : ℚ) : Prop :=
  0 < s ∧ s < 1 ∧ ∃ a ∈ I, 0 < a ∧
  ∀ J : Set ℚ, DCC J → 1 ∈ J → (∀ b ∈ I, s*b ∈ J) →
    Reduces J {w | HorizontalValue.{u} p d (BranchCodes J) w} (s*a)

private theorem recordedGap (ih : ∀ I : Set ℚ, DCC I →
    Set.Finite {v | HorizontalValue.{u} p d I v}) (hi : DCC I) :
    ∃ z : ℚ, z < 1 ∧ ∀ s, Recorded.{u} p d I s → s ≤ z := by
  by_contra! hn
  obtain ⟨s,hs,_,hm⟩ := increasingLimit (S := {s | Recorded.{u} p d I s})
    (fun s h => ⟨h.1,h.2.1⟩) (fun x hx => hn x hx)
  have hj := Gap.scaledDCC hi hs (fun i => ⟨(hm i).1,(hm i).2.1⟩)
  choose a ha hpos hr using fun i => (hm i).2.2
  have hI : I.IsPWO := Set.isPWO_iff_isWF.mpr (Set.isWF_iff_no_descending_seq.mpr
    fun f hf hm => hi.2 f hm hf)
  obtain ⟨r,hr'⟩ := hI.exists_monotone_subseq (f := a) ha
  have hmono : StrictMono (fun i => s (r i)*a (r i)) := by
    intro i j hij
    exact (mul_lt_mul_of_pos_right (hs (r.strictMono hij)) (hpos _)).trans_le
      (mul_le_mul_of_nonneg_left (hr' hij.le) (hm _).1.le)
  exact noIncreasing hj (ih _ (branchDCC hj)) hmono
    fun i => hr (r i) _ hj (Or.inl rfl) (fun b hb => Or.inr ⟨r i,b,hb,rfl⟩)

set_option maxHeartbeats 1400000 in
private theorem record (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (hlt : topologicalKrullDim U.S < topologicalKrullDim X.S)
    (hgap : RoundGap.{u} p (d+1) I g) (htg : (t:ℝ) < g)
    (hf : Contraction π) (hq : QFactorial X) (hR : RankOne π)
    (hk : KltPair K G) (hg : RationalDiv G) (ha : Ample π (-(K+G)))
    (hc : LC K C) (h : LowerSection I t s π K F A C) :
    Recorded.{u} p d I s := by
  obtain ⟨hs0,hs1,hA,hn,hAr,hrel,hF,hFr,⟨P,hP⟩,hm,hC⟩ := h
  have ht1 : t < 1 := by exact_mod_cast (htg.trans hgap.2.1)
  have hs := (sub_pos.mpr ht1).trans_le hs0
  have h0 : KltPair K 0 := bareWitness (π := π) ⟨K,G,hk,hg,ha⟩ hq hk.1.2.1
  have hup : LC K (F+A) := by
    refine hgap.2.2 k X K _ hd hq h0 (fun Q hQ => ?_)
      (Computing.lowerLC hc hq (smul_nonneg (sub_nonneg.mpr hgap.2.1.le)
        (add_nonneg hF hn)) (le_trans ?_ hC))
    · rw [Finsupp.add_apply] at hQ ⊢
      rcases hm Q with ⟨e,f⟩|⟨e,f⟩
      · exact ⟨1,Or.inl rfl,by simp [e,f]⟩
      rw [e,zero_add] at hQ ⊢
      obtain ⟨b,hb,he⟩ := f hQ
      exact ⟨b,Or.inr hb,he⟩
    rw [smul_add]
    exact add_le_add (smul_le_of_le_one_left hF (sub_le_self _ hgap.1.le))
      (smul_le_smul_of_nonneg_right (sub_le_sub_left htg.le _) hn)
  let H := F + (s:ℝ) • A
  have hcomp : Completion π K H := by
    refine ⟨fun Q => ?_,Computing.lowerLC hup hq
      (add_nonneg hF (smul_nonneg (Rat.cast_nonneg.mpr hs.le) hn))
      (add_le_add le_rfl (smul_le_of_le_one_left hn (by exact_mod_cast hs1.le))),hrel⟩
    obtain ⟨a,ha'⟩ := hAr Q
    obtain ⟨f,hf'⟩ := hFr Q
    exact ⟨f+s*a,by simp [H,Finsupp.smul_apply,ha',hf']⟩
  have hex : ∃ Q, 0 < A Q ∧
      ((topologicalKrullDim X.S = topologicalKrullDim U.S + 1 ∧ Horizontal π Q) ∨
        (topologicalKrullDim U.S + 1 < topologicalKrullDim X.S ∧ Ample π Q.divisor)) := by
    by_cases hdim : topologicalKrullDim X.S = topologicalKrullDim U.S + 1
    · obtain ⟨Q,hQ,ha'⟩ := horizontalOfAmple hk.1.1 hf hlt hn hA one_pos (by
        change _ ∈ rationalTwists π
        rw [one_smul,sub_self]
        exact (rationalTwists _).zero_mem)
      exact ⟨Q,ha',Or.inl ⟨hdim,hQ⟩⟩
    have hrel : topologicalKrullDim U.S + 1 < topologicalKrullDim X.S := by
      obtain ⟨a,ha⟩ := Session4.dimensionNatural X
      obtain ⟨b,hb⟩ := Session4.dimensionNatural U
      rw [ha,hb] at hlt hdim ⊢
      have h1 : b < a := by exact_mod_cast hlt
      have h2 : a ≠ b + 1 := by exact_mod_cast hdim
      exact_mod_cast (show b + 1 < a by omega)
    obtain ⟨D⟩ := chooseDegree hk.1.1 hf hq hR hA
    have hpos := (D.ample A).mpr hA
    rw [sumPrime] at hpos
    by_contra h'
    apply hpos.not_ge
    apply Finset.sum_nonpos
    intro Q hQ
    apply mul_nonpos_of_nonneg_of_nonpos (hn Q)
    exact le_of_not_gt fun hq => h' ⟨Q,lt_of_le_of_ne (hn Q) (Ne.symm
      (Finsupp.mem_support_iff.mp hQ)),Or.inr ⟨hrel,(D.ample _).mp hq⟩⟩
  obtain ⟨Q,ha',hQ⟩ := hex
  obtain ⟨hFQ,hAQ⟩ := (hm Q).resolve_left (fun e => ha'.ne' e.2)
  obtain ⟨a,hIa,hQa⟩ := hAQ ha'.ne'
  have hapos : 0 < a := Rat.cast_pos.mp (hQa ▸ ha')
  have hHQ : H Q = ((s*a:ℚ):ℝ) := by simp [H,hFQ,hQa,Finsupp.smul_apply]
  have hAP := ((hm P).resolve_right (fun e => one_ne_zero (hP.symm.trans e.1))).2
  refine ⟨hs,hs1,a,hIa,hapos,fun J hJ h1 hscale => ?_⟩
  have hcoef : Coefficients H J := by
    intro R hR
    rcases hm R with ⟨e,f⟩|⟨e,f⟩
    · exact ⟨1,h1,by simp [H,e,f]⟩
    obtain ⟨b,hb,he⟩ := f (fun hn => hR (by simp [H,e,hn]))
    exact ⟨s*b,hscale b hb,by simp [H,e,he,Finsupp.smul_apply]⟩
  rcases hQ with ⟨hdim,hQ⟩|⟨hrel,ham⟩
  · exact curveCode hf hdim hcomp hcoef hQ (mul_pos hs hapos) hHQ
  refine unitCode hp hr (fun _ => id) hJ (mul_pos hs hapos) hd hq hf hcomp hcoef
    (P := P) (by simp [H,hP,hAP]) (D := Q.divisor) ?_ (hq _ (integralPrime Q)) ?_
    ?_ (Or.inl ⟨hrel,ham⟩)
  · intro R
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  · have hne : Q ≠ P := by rintro rfl; exact ha'.ne' hAP
    simp [Prime.divisor,hne]
  intro R hR
  have e : R = Q := by simpa [Prime.divisor] using hR
  rw [e,hHQ]


set_option maxHeartbeats 1000000 in
theorem uniformAlphaStep (hp : p.Prime) (hr : max 5 (d+1) < p) (pr : Through.{u} p (d+1))
    (ih : ∀ J : Set ℚ, DCC J → Set.Finite {v | HorizontalValue.{u} p d J v})
    (diff : ∀ J, DCC J → DCC (differentCoefficients J))
    (I : Set ℚ) (hi : DCC I) :
    ∃ x : ℝ, 0 < x ∧ ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
      (X U : Variety k) (π : X.S ⟶ U.S) (K B D : Divisor X),
      topologicalKrullDim X.S ≤ ↑(d+1 : ℕ) →
      RankOneCompletion π K B I → 0 ≤ D → RationalDiv D → QRel π D (-K) → LC K (x • D) := by
  obtain ⟨z,hz,hgap⟩ := recordedGap ih hi
  obtain ⟨g,hg,hg',hlog⟩ := Gap.ofLower hp hr pr (fun _ J hJ => by simpa using ih J hJ)
    diff (unitDCC hi)
  have hgap' : RoundGap.{u} p (d+1) I g := ⟨hg,hg',hlog⟩
  have hz' : (z:ℝ) < 1 := by exact_mod_cast hz
  let x := min g (1-(z:ℝ))
  have hx : 0 < x := lt_min hg (sub_pos.mpr hz')
  refine ⟨x,hx,?_⟩
  intro k hk halg hchar X U π K B D hd h hnn hrat ht
  by_contra hn
  have hX : InRange p X := ⟨(max_lt_iff.mp hr).1,
    hd.trans_lt (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
  obtain ⟨t,Y,Z,f,L,G,F,M,ht0,htx,hY,hlt,hq,hR,hklt,ha,htr⟩ :=
    witness hp hX pr hd h hnn hrat ht hx ((min_le_left _ _).trans_lt hg') hn
  have hrY : InRange p Y := ⟨hX.1,hY.trans_lt hX.2⟩
  have ht1 : t < 1 := by exact_mod_cast (htx.trans ((min_le_left _ _).trans_lt hg'))
  obtain ⟨s,W,A,hsec⟩ := interpolateTraces hp hrY pr (hY.le.trans hd) ht0 ht1 hq hR hklt ha hlt htr
  have hrec := record hp hrY (hY.le.trans hd) hlt hgap' (htx.trans_le (min_le_left _ _))
    htr.1 hq hR hklt htr.rational.2.1 ha htr.2.1.2.1 hsec
  have hst := hsec.1.trans (hgap _ hrec)
  have he : 1-(t:ℝ) ≤ z := by exact_mod_cast hst
  linarith [(lt_min_iff.mp htx).2]

end BCHM.Bounded.Alpha
end
