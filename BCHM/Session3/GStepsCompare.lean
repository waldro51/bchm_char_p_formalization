module

public import BCHM.Session3.GStepsResidualSystem
import BCHM.Session2.DilutionDescent
import BCHM.Session2.Shifts
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The change in discrepancies in the comparison program is the
weighted order error times a single effective graph divisor. At exact
balance both pullbacks coincide. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Graphs.SystemGap
open Session1 Inversion Comparison
variable {k : Type u} [Field k] {n : ℕ} {A : Setup k n} {T : Target A}
    {G H : Divisor A.S} {D E : Divisor T.T} {r t : ℝ}

/-- Pullback equation over the common comparison graph. -/
def Related (T : Target A) (G : Divisor A.S) (D : Divisor T.T) (r : ℝ) : Prop :=
  ∃ F : Divisor T.V, PullsTo T.r G F ∧ PullsTo T.π D (F-r • T.F)

theorem proper_of_restriction {X Y : Variety k} {ν : Y.S ⟶ X.S}
    {B : Divisor X} {C : Divisor Y} (h : Restriction ν B C) :
    ProperRestriction ν B C := by
  obtain ⟨m,hm,hc,_,h⟩ := h
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  refine ⟨1,fun _ => (m:ℝ)⁻¹,fun _ => m • B,fun _ => hc,?_,fun Q => ?_⟩
  · simp only [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hm']
  · obtain ⟨a,b,ha,hb,hb',he⟩ := h Q
    exact ⟨fun _ => a,fun _ => b,fun _ => ⟨ha,hb,hb'⟩,by
      rw [Fin.sum_univ_one,← he,inv_mul_cancel_left₀ hm']⟩

theorem Related.shift {M : Divisor A.X} {q : ℚ} (hs : Shifted T M q D)
    (hr : ProperRestriction A.ν.ι M G) : Related T G D q := by
  obtain ⟨_,G',F,F',hr',hF,hF',rfl,_⟩ := hs
  have e := proper_unique A.normalX hr (proper_of_restriction hr')
  exact ⟨F,e.symm ▸ hF,hF'⟩

theorem Related.add_smul (h : Related T G D r) (h' : Related T H E t) (b : ℝ) :
    Related T (G+b • H) (D+b • E) (r+b*t) := by
  obtain ⟨R,hR,hd⟩ := h
  obtain ⟨S,hS,he⟩ := h'
  refine ⟨R+b • S,pullbackLinear T.r _ _ _ _ hR hS b,?_⟩
  rw [show R+b • S-(r+b*t) • T.F = R-r • T.F+b • (S-t • T.F) by module]
  exact pullbackLinear T.π _ _ _ _ hd he b

theorem Related.zero (T : Target A) : Related T 0 0 0 := by
  refine ⟨0,fun E => Bounded.coeffZero T.r E,?_⟩
  rw [zero_smul,sub_zero]
  exact fun E => Bounded.coeffZero T.π E

theorem Related.smul (h : Related T G D r) (a : ℝ) :
    Related T (a • G) (a • D) (a*r) := by
  simpa using (Related.zero T).add_smul h a

theorem Related.sum {ι : Type*} {G : ι → Divisor A.S} {D : ι → Divisor T.T} {r : ι → ℝ}
    (s : Finset ι) (h : ∀ i, Related T (G i) (D i) (r i)) :
    Related T (∑ i ∈ s, G i) (∑ i ∈ s, D i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Related.zero T
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    simpa using (h i).add_smul ih 1

private theorem related_klt [IsAlgClosed k] {X Y W : Variety k}
    {K B : Divisor X} {L C : Divisor Y} (g : Modification W X) (f : Modification W Y)
    {M R S : Divisor W}
    (hw : IsNormal W.S) (hM : IsCanonical M)
    (hK : PushesTo g M K) (hL : PushesTo f M L)
    (h : SubPair K B) (h' : SubPair L C)
    (hR : PullsTo g (K+B) R) (hS : PullsTo f (L+C) S)
    (hle : S ≤ R) (hk : Klt K B) : Klt L C := by
  have hrc {U : Variety k} (a : Modification W U) {D : Divisor U} {F : Divisor W}
      (hu : IsNormal U.S) (hc : RCartier D) (hp : PullsTo a D F) : RCartier F := by
    obtain ⟨F',hp',hF',-⟩ := pullbackExists hu hw a D hc
    exact (show F' = F from Finsupp.ext fun E => (hp' E).unique (hp E) hu) ▸ hF'
  have hW : SubPair M (R-M) :=
    ⟨hw,hM,by rw [add_sub_cancel]; exact hrc g h.1 h.2.2 hR⟩
  have hW' : SubPair M (S-M) :=
    ⟨hw,hM,by rw [add_sub_cancel]; exact hrc f h'.1 h'.2.2 hS⟩
  have hR' : PullsTo g (K+B) (M+(R-M)) := by rwa [add_sub_cancel]
  have hS' : PullsTo f (L+C) (M+(S-M)) := by rwa [add_sub_cancel]
  have hkW := (Dilution.kltCrepant g h hW hK hR').mp hk
  refine (Dilution.kltCrepant f h' hW' hL hS').mpr ?_
  intro V hv a
  obtain ⟨J,hJ,hj,hd⟩ := hkW V hv a
  obtain ⟨A,ha,_⟩ := pullbackExists hw hv a _ hW'.2.2
  refine ⟨J,hJ,hj,fun E => ?_⟩
  obtain ⟨d,hd,hlt⟩ := hd E
  have hnon := (hd.add_smul (ha E) (-1)).nonneg hw
    (by rw [neg_one_smul,← sub_eq_add_neg,add_sub_cancel,add_sub_cancel,sub_nonneg]; exact hle)
  exact ⟨A E,ha E,by linarith⟩

theorem Related.to_target [IsAlgClosed k] {B : Divisor A.S} {C : Divisor T.T}
    (h : Related T (A.R.K+B) (T.K.K+C) r) (hr : 0 ≤ r)
    (hB : KltPair A.R.K B) (hC : SubPair T.K.K C) (hpos : 0 ≤ C) : KltPair T.K.K C := by
  obtain ⟨M,hM,hK,hL⟩ := T.sameFrame
  obtain ⟨R,hR,hS⟩ := h
  exact ⟨hC,hpos,related_klt T.r T.π T.normalV hM hK hL hB.1 hC hR hS
    (sub_le_self _ (smul_nonneg hr T.effective)) hB.2.2⟩

theorem Related.balanced [IsAlgClosed k] {B : Divisor A.S} {C : Divisor T.T}
    (h : Related T (A.R.K+B) (T.K.K+C) 0)
    (hB : SubPair A.R.K B) (he : 0 ≤ B) (hC : KltPair T.K.K C) : KltPair A.R.K B := by
  obtain ⟨M,hM,hK,hL⟩ := T.sameFrame
  obtain ⟨R,hR,hS⟩ := h
  rw [zero_smul,sub_zero] at hS
  exact ⟨hB,he,related_klt T.π T.r T.normalV hM hL hK hC.1 hB hS hR le_rfl hC.2.2⟩

end BCHM.Graphs.SystemGap
end
