module

import BCHM.Session1.SystemsScalingStep
public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsCodes
public import BCHM.Session1.SystemsMori
public import BCHM.Session1.SystemsPush
import BCHM.Session1.SystemsNegative
import BCHM.Session1.SystemsExtract
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.SystemsHorizontal
import BCHM.Session1.SystemsCoefficient
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsPlace
import BCHM.Session1.SystemsGap
import BCHM.Session4.ExFloorWall
import BCHM.Session4.DirRepresentative
import BCHM.Session4.FibreDimensions
import BCHM.Session4.StagePoint
import BCHM.Session5.MovContractions
import BCHM.Steps
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Retention of two marked primes. Run the program for the boundary
obtained by reflecting the simultaneous rounding in the completed boundary.
At a lost marked prime, negativity would force the transformed rounded
pair to have negative log discrepancy. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] [IsAlgClosed k] {U X : Variety k}
    {π : X.S ⟶ U.S} {K B C : Divisor X}
    {p d : ℕ} [CharP k p] {v y : ℚ} {I : Set ℚ}

def roundUp {Y : Variety k} (B C : Divisor Y) := C + (C-B)

theorem roundUp_apply (P : Prime X) :
    roundUp B C P = C P + (C P - B P) := rfl

private theorem roundUpLinear : K + roundUp B C =
    (2 : ℝ) • (K+C) + (-1 : ℝ) • (K+B) := by
  rw [neg_one_smul,two_smul]
  unfold roundUp
  abel

set_option maxHeartbeats 1000000 in
private theorem notLost (φ : BirationalContraction π) {L G F : Divisor φ.Y}
    (hc : Completion π K C) (hB : RCartier (K+B)) (hf : Contraction π) (hL : IsCanonical L)
    (hcan : ∃ M, IsCanonical M ∧ PushesTo φ.a M K ∧ PushesTo φ.b M L)
    (hC : TransformsTo φ C F) (hn : Negative φ (K+B) (L+G))
    (hl : LC L (roundUp G F))
    (P : Prime X) (he : roundUp B C P = 1) :
    ∃ (E : Prime φ.W) (Q : Prime φ.Y), φ.a.f E.val = P.val ∧ φ.b.f E.val = Q.val := by
  have hx := hc.2.1.2.1.1
  obtain ⟨E,hE⟩ := (φ.a.primeOver hx P).exists
  suffices h : Order.coheight (φ.b.f E.val) = 1 from ⟨E,⟨_,h⟩,hE,rfl⟩
  by_contra h
  obtain ⟨d,e,hd,he',helt⟩ := hn.2 E (by rw [hE,P.property]) h
  obtain ⟨M,hM,hP,hQ⟩ := hcan
  have ht : K+C ∈ rationalTwists π := by
    have h' : K+C-0 ∈ rationalTwists π := hc.2.2
    rwa [sub_zero] at h'
  have htr : TransformsTo φ (K+C) (L+F) := by
    intro R A D ha hb
    rw [Finsupp.add_apply,Finsupp.add_apply,hC R A D ha hb,← hP A R ha,← hQ D R hb]
  obtain ⟨_,R,_,ha,hb⟩ := transportedTwist φ hx hf htr ht
  have heq := coeffSource hx φ.normalW hc.2.1.2.1.2.2 (ha E) P hE
  have hd' := coeffSource hx φ.normalW hB hd P hE
  obtain ⟨r,⟨M',hM',hQ',hr⟩,hr'⟩ := hl.2.2 φ.W φ.normalW φ.b E
  obtain ⟨_,_,hu⟩ := canonicalLift φ.b φ.normal φ.normalW L hL
  have eq : M' = M := (hu M' ⟨hM',hQ'⟩).trans (hu M ⟨hM,hQ⟩).symm
  rw [eq,hP P E hE,roundUpLinear] at hr
  have hcoef := hr.unique (coeffAdd (coeffSmul (hb E) (2:ℝ)) (coeffSmul he' (-1))) φ.normal
  rw [Finsupp.add_apply] at heq hd'
  rw [roundUp_apply] at he
  linarith


/-- An absolute completion with two specified near-unit primes. -/
def TwoMarks (I : Set ℚ) (v y : ℚ) (π : X.S ⟶ U.S) (K B C : Divisor X) :=
  Contraction π ∧ Completion π K C ∧ Coefficients C I ∧ (∀ R, C R < 1) ∧
  (∀ R, C R = B R ∨ (C R = (v : ℝ) ∨ C R = (y : ℝ)) ∧ roundUp B C R = 1) ∧
  ∃ P Q, P ≠ Q ∧ C P = (v : ℝ) ∧ C Q = (y : ℝ) ∧
    roundUp B C P = 1 ∧ roundUp B C Q = 1

def RoundGap (p d : ℕ) (I : Set ℚ) (g : ℝ) : Prop :=
  0 < g ∧ g < 1 ∧
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k) (K C : Divisor X),
    topologicalKrullDim X.S ≤ d → QFactorial X → KltPair K 0 →
    Coefficients C (insert 1 I) → LC K ((1-g) • C) → LC K C

variable {g : ℝ}

private theorem roundLC (hgap : RoundGap.{u} p d I g) (hv : 1-g ≤ (v : ℝ))
    (hy : 1-g ≤ (y : ℝ)) (hd : topologicalKrullDim X.S ≤ d)
    (hq : QFactorial X) (hk : KltPair K 0)
    (hl : LC K C) (hI : Coefficients C I)
    (hmark : ∀ R, C R = B R ∨ (C R = (v : ℝ) ∨ C R = (y : ℝ)) ∧ roundUp B C R = 1) :
    LC K (roundUp B C) := by
  refine hgap.2.2 k X K _ hd hq hk ?_ (Computing.lowerLC hl hq ?_ ?_)
  · intro R hR
    rcases hmark R with he|⟨_,h1⟩
    · have hR' : roundUp B C R = C R := by simp [roundUp_apply,he]
      rw [hR'] at hR ⊢
      obtain ⟨r,hr,hr'⟩ := hI R hR
      exact ⟨r,Or.inr hr,hr'⟩
    exact ⟨1,Or.inl rfl,by simpa⟩
  · apply smul_nonneg (sub_nonneg.mpr hgap.2.1.le)
    intro R
    rcases hmark R with he|⟨_,h1⟩
    · simpa [roundUp_apply,←he] using hl.1 R
    rw [h1,Finsupp.zero_apply]
    exact zero_le_one
  intro R
  rw [Finsupp.smul_apply,smul_eq_mul]
  rcases hmark R with he|⟨hv'|hy',h1⟩
  · simpa [roundUp_apply,←he] using mul_le_of_le_one_left (hl.1 R)
      (sub_le_self 1 hgap.1.le)
  · rw [h1,mul_one,hv'];exact hv
  rw [h1,mul_one,hy'];exact hy

private theorem trackBoth (φ : BirationalContraction π) {L G F : Divisor φ.Y}
    (hgap : RoundGap.{u} p d I g) (hv : 1-g ≤ (v : ℝ)) (hy : 1-g ≤ (y : ℝ))
    (hd : topologicalKrullDim φ.Y.S ≤ d) (hq : QFactorial φ.Y)
    (hk : KltPair L 0) (hB : RCartier (K+B))
    (hcan : ∃ M, IsCanonical M ∧ PushesTo φ.a M K ∧ PushesTo φ.b M L)
    (hC : TransformsTo φ C F) (hb : TransformsTo φ B G)
    (hn : Negative φ (K+B) (L+G)) (h : TwoMarks I v y π K B C) :
    TwoMarks I v y φ.ρ L G F := by
  obtain ⟨hf,hc,hI,hlt,hr,P,Q,hne,hP,hQ,hP',hQ'⟩ := h
  have hc' := transportedCompletion φ hf hq hk.1.2.1 hcan hC hc
  have hI' : Coefficients F I := by
    intro A
    obtain ⟨E,R,hE,hR⟩ := lifted φ A
    rw [hC E R A hE hR]
    exact hI R
  have hlt' (A) : F A < 1 := by
    obtain ⟨E,R,hE,hR⟩ := lifted φ A
    rw [hC E R A hE hR]
    exact hlt R
  have ht : TransformsTo φ (roundUp B C) (roundUp G F) := by
    intro E R A hE hR
    rw [roundUp_apply,roundUp_apply,hC E R A hE hR,hb E R A hE hR]
  have hr' (A) : F A = G A ∨ (F A = (v : ℝ) ∨ F A = (y : ℝ)) ∧ roundUp G F A = 1 := by
    obtain ⟨E,R,hE,hR⟩ := lifted φ A
    rw [ht E R A hE hR,hC E R A hE hR,hb E R A hE hR]
    exact hr R
  have hround := roundLC hgap hv hy hd hq hk hc'.2.1 hI' hr'
  have keep := notLost φ hc hB hf hk.1.2.1 hcan hC hn hround
  obtain ⟨E,P',he,he'⟩ := keep P hP'
  obtain ⟨D,Q',hd,hd'⟩ := keep Q hQ'
  refine ⟨transportedContraction φ hc.2.1.2.1.1 hf,hc',hI',hlt',hr',P',Q',?_,
    (hC E P P' he he').trans hP,(hC D Q Q' hd hd').trans hQ,
    (ht E P P' he he').trans hP',(ht D Q Q' hd hd').trans hQ'⟩
  rintro rfl
  have e := (φ.b.primeOver φ.normal P').unique he' hd'
  exact hne (Subtype.ext (he.symm.trans ((congrArg (fun R : Prime φ.W => φ.a.f R.val) e).trans hd)))


theorem kltCoeff (hk : KltPair K C) (P : Prime X) : C P < 1 := by
  obtain ⟨d,hd,h⟩ := discPositive hk hk.1.1 (Modification.identity X) P
  rw [onSource hk.1 hk.1.1 h P rfl]
  exact sub_lt_self _ hd

theorem twoEffect (h : TwoMarks I v y π K B C) :
    0 ≤ C-B ∧ RationalDiv (C-B) ∧ RationalDiv B := by
  obtain ⟨_,hc,_,hlt,hr,_⟩ := h
  have hrat : RationalDiv B := by
    intro R
    obtain ⟨q,hq⟩ := hc.1 R
    rcases hr R with e|⟨_,e⟩
    · exact ⟨q,e.symm.trans hq⟩
    rw [roundUp_apply] at e
    exact ⟨q+q-1,by push_cast;linarith⟩
  refine ⟨fun R => ?_,fun R => ?_,hrat⟩
  · rw [Finsupp.zero_apply,Finsupp.sub_apply]
    rcases hr R with e|⟨_,e⟩
    · rw [e,sub_self]
    rw [roundUp_apply] at e
    linarith [hlt R]
  obtain ⟨a,ha⟩ := hc.1 R
  obtain ⟨b,hb⟩ := hrat R
  exact ⟨a-b,by simp [ha,hb]⟩

theorem lowerTwo (hv : (1:ℝ)/2 < v) (hy : (1:ℝ)/2 < y)
    (hz : IsIso U.toSpec) (hq : QFactorial X) (hf : Contraction π)
    (hk : KltPair K C) (hc : Completion π K C) (hi : Coefficients C I)
    {P Q : Prime X} (hne : P ≠ Q) (hP : C P = (v : ℝ)) (hQ : C Q = (y : ℝ)) :
    ∃ B, Dlt K B ∧ TwoMarks I v y π K B C ∧ ¬ PseudoEffective π (K+B) := by
  let B := C - ((1-(v:ℝ)) • P.divisor + (1-(y:ℝ)) • Q.divisor)
  have heP : B P = C P - (1-C P) := by simp [B,Prime.divisor,hne.symm,hP]
  have heQ : B Q = C Q - (1-C Q) := by simp [B,Prime.divisor,hne,hQ]
  have hother (R) (h : R ≠ P) (h' : R ≠ Q) : C R = B R := by
    simp [B,Prime.divisor,h.symm,h'.symm]
  have hrP : roundUp B C P = 1 := by rw [roundUp_apply,heP];ring
  have hrQ : roundUp B C Q = 1 := by rw [roundUp_apply,heQ];ring
  have h : TwoMarks I v y π K B C := by
    refine ⟨hf,hc,hi,kltCoeff hk,fun R => ?_,P,Q,hne,hP,hQ,hrP,hrQ⟩
    by_cases hp : R = P
    · subst R;exact Or.inr ⟨Or.inl hP,hrP⟩
    by_cases hq' : R = Q
    · subst R;exact Or.inr ⟨Or.inr hQ,hrQ⟩
    exact Or.inl (hother R hp hq')
  obtain ⟨hn,hr,_⟩ := twoEffect h
  have hb : 0 ≤ B := by
    intro R
    rw [Finsupp.zero_apply]
    by_cases hp : R = P
    · rw [hp,heP,hP];linarith
    by_cases hq' : R = Q
    · rw [hq',heQ,hQ];linarith
    rw [← hother R hp hq']
    exact hk.2.1 R
  refine ⟨B,Directed.dlt_lower (MarkedScaling.dltOfKlt hk)
      (realCartierOfFactorial hq _) hb (sub_nonneg.mp hn),h,?_⟩
  have ht : C-B-(-(K+B)) ∈ rationalTwists π := classLowered hc
  have ht' := (rationalTwists π).neg_mem ht
  rw [neg_sub] at ht'
  exact antiHorizontal hk.1.1 hf hr hn ht' (P := P)
    (U.toSpec.homeomorph.injective (Subsingleton.elim _ _))
    (by rw [Finsupp.sub_apply,heP,sub_sub_cancel]; exact sub_pos.mpr (kltCoeff hk P))

set_option maxHeartbeats 1300000 in
theorem twoMori (hp : p.Prime) (hr : InRange p X) (pr : Through.{u} p d)
    (hgap : RoundGap.{u} p d I g) (hv : 1-g ≤ (v : ℝ)) (hy : 1-g ≤ (y : ℝ))
    (hd : topologicalKrullDim X.S ≤ d) (hq : QFactorial X)
    (hdlt : Dlt K B) (h : TwoMarks I v y π K B C)
    (hn : ¬ PseudoEffective π (K+B)) :
    ∃ (Y Z : Variety k) (f : Y.S ⟶ Z.S) (J G F : Divisor Y),
      topologicalKrullDim Y.S = topologicalKrullDim X.S ∧
      topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      QFactorial Y ∧ KltPair J G ∧ RankOne f ∧ Ample f (-(J+G)) ∧
      TwoMarks I v y f J G F ∧ LC J (roundUp G F) := by
  let A (Y : Variety k) (ρ : Y.S ⟶ U.S) (J G : Divisor Y) :=
    topologicalKrullDim Y.S = topologicalKrullDim X.S ∧ ∃ F, TwoMarks I v y ρ J G F
  have hi : A X π K B := ⟨rfl,C,h⟩
  have bare {Y : Variety k} {J G : Divisor Y} (hq : QFactorial Y) (hdlt : Dlt J G) :
      KltPair J 0 :=
    Directed.klt_empty_floor hp (Directed.dlt_lower hdlt (realCartierOfFactorial hq _)
      le_rfl hdlt.1.1) (fun _ => zero_ne_one)
  have step {s t : Stage U} {u : ℝ} (w : Wall s t u) (hu : 0 < u)
      (hs : Dlt s.K (s.B-s.C)) (ht : Dlt t.K (t.B-t.C))
      (hh : A s.X s.π s.K (s.B-s.C)) : A t.X t.π t.K (t.B-t.C) := by
    obtain ⟨hds,S,hS⟩ := hh
    have hdt : topologicalKrullDim t.X.S = topologicalKrullDim X.S := by
      rw [← Meeting.modificationDim w.b,Meeting.modificationDim w.a,hds]
    obtain ⟨T,hT,_⟩ := transformUnique hs.1.2.1.1 (wallMap w) S
    have hneg : Negative (wallMap w) (s.K+(s.B-s.C)) (t.K+(t.B-t.C)) := by
      simpa only [Stage.D,neg_one_smul,add_assoc,sub_eq_add_neg] using
        Session4.negativeBelowWall w hu (-1) (by linarith)
    refine ⟨hdt,T,trackBoth (wallMap w) hgap hv hy (hdt.le.trans hd) t.fac
      (bare t.fac ht) hs.1.2.1.2.2 w.canonical hT ?_ hneg hS⟩
    intro E P Q hp hq
    rw [Finsupp.sub_apply,Finsupp.sub_apply,w.boundary E P Q hp hq,w.scaling E P Q hp hq]
  obtain ⟨Y,Z,ρ,f,q,J,G,hf,hR,_,heq,hlt,ha,hY,hJ,hdY,F,hS⟩ :=
    moriProgram hp hr pr hd h.1.1 hq hdlt hn A hi step
  have hle := sub_nonneg.mp (twoEffect hS).1
  have hk := Directed.klt_empty_floor hp hJ
    (fun R => ((hle R).trans_lt (hS.2.2.2.1 R)).ne)
  obtain ⟨_,hc,hi',hlt',hm,hPQ⟩ := hS
  exact ⟨Y,Z,f,J,G,F,hdY,hlt,hY,hk,hR,ha,
    ⟨hf,⟨hc.1,hc.2.1,twistOverFactor hk.1.1 hf heq hc.2.2⟩,hi',hlt',hm,hPQ⟩,
    roundLC hgap hv hy (hdY.le.trans hd) hY (bare hY hJ) hc.2.1 hi' hm⟩

end BCHM.Bounded.Marked
end
