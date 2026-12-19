module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsDouble
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsCodes
import BCHM.Session1.SystemsHorizontal
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.SystemsCoefficient
import BCHM.Session1.SystemsPlace
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsTwists
import BCHM.Session4.FibreDimensions
import BCHM.Session5.Ample
import BCHM.Numerical
import BCHM.Session4.StageDescend
import BCHM.Session4.StagePoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Round up the prime of smaller primitive degree and compensate on the
other marked prime. Numerical descent gives the rational linear relation
needed for this change of boundary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] [IsAlgClosed k] {U X : Variety k}
    {π : X.S ⟶ U.S} {K B C : Divisor X} {P Q : Prime X}
    {p d : ℕ} [CharP k p] {v y : ℚ} {I : Set ℚ}

/-- A code detected by the induction hypothesis, allowing enlargements of
the coefficient set so that the new marked coefficient can be included. -/
def Detected (p d : ℕ) (I : Set ℚ) (q : ℚ) : Prop :=
  ∀ J : Set ℚ, DCC J → I ⊆ J → 1 ∈ J → q ∈ J →
    Reduces J {w | HorizontalValue.{u} p d (BranchCodes J) w} q

private theorem degreeRatio {w : Divisor X →ₗ[ℝ] ℝ} (hw : PrimitiveDegree π w)
    (hp : 0 < w P.divisor) (hle : w P.divisor ≤ w Q.divisor) :
    ∃ r : ℚ, 0 < r ∧ r ≤ 1 ∧ w P.divisor = (r : ℝ)*w Q.divisor := by
  obtain ⟨a,ha⟩ := hw.1 _ (integralPrime P)
  obtain ⟨b,hb⟩ := hw.1 _ (integralPrime Q)
  have hb' := (hp.trans_le hle).ne'
  refine ⟨a/b,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < (a:ℝ)/b by rw [← ha,← hb];exact div_pos hp (hp.trans_le hle))
  · exact_mod_cast (show (a:ℝ)/b ≤ 1 by
      rw [← ha,← hb];exact (div_le_one (hp.trans_le hle)).mpr hle)
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,← ha,← hb,div_mul_cancel₀ _ hb']

private theorem primeAmple (hx : IsNormal X.S) (hf : Contraction π)
    (hq : QFactorial X) (ha : Ample π (-K)) {w : Divisor X →ₗ[ℝ] ℝ}
    (hw : PrimitiveDegree π w) (hQ : 0 < w Q.divisor) : Ample π Q.divisor := by
  have hn := hw.2.2.2 _ ha
  refine lowerAmple hx hf.1 (scale ha (div_pos hQ hn)) (realCartierOfFactorial hq _) ?_
  have he := (hw.2.2.1 ((w Q.divisor / w (-K)) • (-K) - Q.divisor)).mp
    (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne',sub_self])
  simpa [NumEq] using he

private theorem descendDegree (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (hz : IsIso U.toSpec) (hf : Contraction π) (hq : QFactorial X)
    (hk : KltPair K B) (ha : Ample π (-(K+B)))
    {w : Divisor X →ₗ[ℝ] ℝ} (hw : PrimitiveDegree π w) {D : Divisor X}
    (hD : RationalDiv D) (h0 : w D = 0) : D ∈ rationalTwists π := by
  have hx := hk.1.1
  have hn := (hw.2.2.1 D).mp h0
  have hnef : Nef π D := by
    refine (nefCurveCriterion _ hf.1 hx D (realCartierOfFactorial hq _)).mpr fun T hT => ?_
    exact (show degree T D = 0 by simpa using hn.2 T hT).ge
  have hamp := ampleAddNef π hf.1 hx _ _ ha hnef
  rw [add_comm,← sub_eq_add_neg] at hamp
  have hm : BPF.Margin π K B D := ⟨hk,Gap.qWeil hq hD,hnef,1,one_pos,
    by rw [one_smul];exact Session5.nefOfAmple hamp,
    by rw [one_smul];exact ⟨_,hamp,le_rfl⟩⟩
  obtain ⟨n,hdim,_⟩ := hk.1.2.1
  have hle : n ≤ n₀ := Nat.cast_le.mp (hdim.symm.trans_le hd₀)
  obtain ⟨R,_,hR⟩ := ((pr k n hle).bpf π hf.1 hdim K B D hm).2 hf hn
  obtain ⟨m,t,hmt,ht,he⟩ := BPF.genericTrivialOfQPull hf hR
  refine ⟨m,hmt,Meeting.twistOfLocal hf hx fun _ => ⟨⊤,t,trivial,ht,fun P _ => ?_⟩⟩
  rw [Finsupp.smul_apply,nsmul_eq_mul]
  exact he P (U.toSpec.homeomorph.injective (Subsingleton.elim _ _))


set_option maxHeartbeats 1200000 in
private theorem roundedCode (hp : p.Prime) (hr : InRange p X)
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (hrel : topologicalKrullDim U.S + 1 < topologicalKrullDim X.S)
    (hf : Contraction π) (hq : QFactorial X)
    (hc : Completion π K C) (hi : Coefficients C I)
    (hl : LC K (roundUp B C)) (hup : C ≤ roundUp B C)
    (hne : P ≠ Q) (hP : C P = (v : ℝ)) (hQ : C Q = (y : ℝ))
    (hP' : roundUp B C P = 1) (hv : (1:ℝ)/2 < v) (hy : (1:ℝ)/2 < y)
    (hv1 : v < 1) (hy1 : y < 1)
    (ha : Ample π Q.divisor) {r : ℚ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (ht : P.divisor - (r:ℝ) • Q.divisor ∈ rationalTwists π) :
    ∃ q : ℚ, 0 < q ∧ q < 1 ∧ v+y-1 ≤ q ∧ Detected.{u} p d I q := by
  let q := y-r*(1-v)
  have hle : v+y-1 ≤ q := by
    unfold q
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr hv1.le) hr1]
  have hq0 : 0 < q := lt_of_lt_of_le (by
    exact_mod_cast (show (0:ℝ) < (v:ℝ)+y-1 by linarith)) hle
  have hq1 : q < y := sub_lt_self _ (mul_pos hr0 (sub_pos.mpr hv1))
  let A := C + (1-(v:ℝ)) • (P.divisor - (r:ℝ) • Q.divisor)
  have hAP : A P = 1 := by simp [A,Prime.divisor,hne.symm,hP]
  have hAQ : A Q = (q : ℝ) := by simp [A,Prime.divisor,hne,hQ,q];ring
  have hother (R : Prime X) (h : P ≠ R) (h' : Q ≠ R) : A R = C R := by
    simp [A,Prime.divisor,h,h']
  have hA : 0 ≤ A := by
    intro R
    by_cases hp : P = R
    · rw [← hp,hAP,Finsupp.zero_apply];exact zero_le_one
    by_cases hq : Q = R
    · rw [← hq,hAQ,Finsupp.zero_apply];exact Rat.cast_nonneg.mpr hq0.le
    rw [hother R hp hq];exact hc.2.1.1 R
  have hleA : A ≤ roundUp B C := by
    intro R
    by_cases hp : P = R
    · rw [← hp,hAP,hP']
    by_cases hq : Q = R
    · rw [← hq,hAQ]
      apply le_trans _ (hup Q)
      rw [hQ]
      exact Rat.cast_le.mpr hq1.le
    rw [hother R hp hq];exact hup R
  refine ⟨q,hq0,hq1.trans hy1,hle,fun J hJ hIJ h1 hmem => ?_⟩
  have hI : Coefficients A J := by
    intro R hR
    by_cases hp : P = R
    · exact ⟨1,h1,by rw [← hp,hAP,Rat.cast_one]⟩
    by_cases hq : Q = R
    · exact ⟨q,hmem,by rw [← hq,hAQ]⟩
    rw [hother R hp hq] at hR ⊢
    obtain ⟨x,hx,he⟩ := hi R hR
    exact ⟨x,hIJ hx,he⟩
  have hc' : Completion π K A := by
    refine ⟨fun R => ?_,Computing.lowerLC hl hq hA hleA,?_⟩
    · by_cases h : A R = 0
      · exact ⟨0,by simp [h]⟩
      obtain ⟨x,_,e⟩ := hI R h
      exact ⟨x,e⟩
    have ht' : K+C-0 ∈ rationalTwists π := hc.2.2
    have h := (rationalTwists π).add_mem ht' (rationalScale (s := 1-v) ht)
    change _ ∈ rationalTwists π
    simpa [A,add_assoc] using h
  refine unitCode hp hr (fun _ => id) hJ hq0 hd hq hf hc' hI hAP
    (D := Q.divisor) ?_ (hq _ (integralPrime Q)) ?_ ?_ (Or.inl ⟨hrel,ha⟩)
  · intro R
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  · simp [Prime.divisor,hne.symm]
  intro R hR
  have e : R = Q := by simpa [Prime.divisor] using hR
  rw [e,hAQ]


set_option maxHeartbeats 1400000 in
theorem twoCode (hp : p.Prime) (hr : InRange p X) (pr : Through.{u} p (d+1))
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (hlt : topologicalKrullDim U.S < topologicalKrullDim X.S)
    (hq : QFactorial X) (hk : KltPair K B) (hR : RankOne π)
    (ha : Ample π (-(K+B))) (h : TwoMarks I v y π K B C)
    (hrnd : LC K (roundUp B C)) (hv : (1:ℝ)/2 < v) (hy : (1:ℝ)/2 < y)
    (hs : 0 < topologicalKrullDim U.S → SingleVertical π C) :
    ∃ q : ℚ, 0 < q ∧ q < 1 ∧ v+y-1 ≤ q ∧ Detected.{u} p d I q := by
  obtain ⟨hn,_,hb⟩ := twoEffect h
  obtain ⟨hf,hc,hi,hbnd,hm,P,Q,hne,hP,hQ,hP',hQ'⟩ := h
  have hx := hk.1.1
  have hv1 : v < 1 := by exact_mod_cast (show (v:ℝ) < 1 by rw [← hP];exact hbnd P)
  have hy1 : y < 1 := by exact_mod_cast (show (y:ℝ) < 1 by rw [← hQ];exact hbnd Q)
  obtain ⟨R,hhor,hpos⟩ := horizontalOfAmple hx hf hlt hn ha one_pos
    (by rw [one_smul];exact classLowered hc)
  obtain ⟨z,hz,hzpos,hzlt,hzle⟩ : ∃ z : ℚ, C R = (z:ℝ) ∧ 0 < z ∧ z < 1 ∧ v+y-1 ≤ z := by
    rcases ((hm R).resolve_left (fun e => by simp [e] at hpos)).1 with he|he
    · exact ⟨v,he,by exact_mod_cast (show (0:ℝ) < v by linarith),hv1,by linarith⟩
    exact ⟨y,he,by exact_mod_cast (show (0:ℝ) < y by linarith),hy1,by linarith⟩
  have hI {J} (he : I ⊆ J) : Coefficients C J := by
    intro A hA
    obtain ⟨a,ha',he'⟩ := hi A hA
    exact ⟨a,he ha',he'⟩
  by_cases hdim : topologicalKrullDim X.S = topologicalKrullDim U.S + 1
  · exact ⟨z,hzpos,hzlt,hzle,fun J _ he _ _ => curveCode hf hdim hc (hI he) hhor hzpos hz⟩
  by_cases hu : 0 < topologicalKrullDim U.S
  · exact ⟨z,hzpos,hzlt,hzle,fun J hJ he h1 _ =>
      verticalCode hp hr (fun _ => id) hJ h1 hzpos hd hlt hc (hI he) hhor hz (hs hu)⟩
  have hiso : IsIso U.toSpec := by
    apply BPF.pointStructureIso
    obtain ⟨b,hb⟩ := Session4.dimensionNatural U
    exact le_antisymm (le_of_not_gt hu) (by rw [hb];exact Nat.cast_nonneg _)
  have hrel : topologicalKrullDim U.S + 1 < topologicalKrullDim X.S := by
    obtain ⟨a,ha⟩ := Session4.dimensionNatural X
    obtain ⟨b,hb⟩ := Session4.dimensionNatural U
    rw [ha,hb] at hlt hdim ⊢
    have h1 : b < a := by exact_mod_cast hlt
    have h2 : a ≠ b + 1 := by exact_mod_cast hdim
    exact_mod_cast (show b + 1 < a by omega)
  have hK := bareAmple hx hiso hf hq hR ha hk.2.1 hb
  obtain ⟨w,hw,hpr⟩ := primitiveLogFano hp hiso hf hR hq hK hx hk.1.2.1
  have ht {A D : Prime X} {r : ℚ} (he : w A.divisor = (r:ℝ)*w D.divisor) :
      A.divisor - (r:ℝ) • D.divisor ∈ rationalTwists π := by
    refine descendDegree hp hr pr hd hiso hf hq hk ha hw ?_ ?_
    · intro T
      obtain ⟨a,ha⟩ := integralPrime A T
      obtain ⟨b,hb⟩ := integralPrime D T
      exact ⟨a-r*b,by simp [Finsupp.smul_apply,ha,hb]⟩
    rw [map_sub,map_smul,smul_eq_mul,he,sub_self]
  have hup : C ≤ roundUp B C := le_add_of_nonneg_right hn
  rcases le_total (w P.divisor) (w Q.divisor) with he|he
  · obtain ⟨r,h0,h1,he'⟩ := degreeRatio hw (hpr _) he
    exact roundedCode hp hr hd hrel hf hq hc hi hrnd hup hne hP hQ hP' hv hy hv1 hy1
      (primeAmple hx hf hq hK hw (hpr Q)) h0 h1 (ht he')
  obtain ⟨r,h0,h1,he'⟩ := degreeRatio hw (hpr _) he
  rw [add_comm v y]
  exact roundedCode hp hr hd hrel hf hq hc hi hrnd hup hne.symm hQ hP hQ' hy hv hy1 hv1
    (primeAmple hx hf hq hK hw (hpr P)) h0 h1 (ht he')

end BCHM.Bounded.Marked
end
