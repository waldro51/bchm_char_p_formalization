module

import BCHM.Session1.SystemsScalingStep
public import BCHM.Session1.SystemsProgram
import BCHM.Session1.SystemsModification
public import BCHM.SystemsSteps
public import BCHM.Session1.SystemsGap
public import BCHM.Session1.SystemsDouble
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsMix
import BCHM.Session1.SystemsShift
import BCHM.Session1.SystemsTwists
import BCHM.Session1.SystemsPlace
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.SystemsPush
import BCHM.Session1.SystemsExtract
import BCHM.Session1.SystemsNegative
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsCoefficient
import BCHM.Session4.DirRepresentative
import BCHM.Session5.MovContractions
import BCHM.Steps
import BCHM.Divisors
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolation from a klt completion to an effective anticanonical
divisor. The first non-klt point on the segment is rational, and all
extracted coefficients on its crepant dlt modification are one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Alpha
open Marked
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K B C D : Divisor X}
    {p : ℕ} [CharP k p] {I : Set ℚ} {t : ℚ}

/-- A finite family of rational affine inequalities strictly satisfied
at zero determines a rational first equality. -/
private theorem firstEquality {ι : Type u} [Fintype ι] (δ a b : ι → ℚ)
    (h0 : ∀ i, b i < δ i) {x : ℝ} (hx : 0 < x)
    (hn : ¬∀ i, x * (a i : ℝ) + (1-x) * b i ≤ δ i) :
    ∃ t : ℚ, 0 < t ∧ (t:ℝ) < x ∧
      (∀ i, (t:ℝ) * a i + (1-(t:ℝ)) * b i ≤ δ i) ∧
      ∃ i, (t:ℝ) * a i + (1-(t:ℝ)) * b i = δ i := by
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let S := Finset.univ.filter (fun j => b j < a j)
  let r := fun j => (δ j-b j)/(a j-b j)
  have h0' (j) : (b j : ℝ) < δ j := by exact_mod_cast h0 j
  have hg : (b i:ℝ) < a i :=
    lt_of_sub_pos (pos_of_mul_pos_left (show 0 < ((a i:ℝ)-b i)*x by
      linarith [h0' i]) hx.le)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast hg⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S r ⟨i,hiS⟩
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨r j,div_pos (sub_pos.mpr (h0 j)) (sub_pos.mpr hj'),?_,?_,j,?_⟩
  · refine lt_of_le_of_lt (Rat.cast_le.mpr (hmin i hiS)) ?_
    simp only [r,Rat.cast_div,Rat.cast_sub]
    exact (div_lt_iff₀ (sub_pos.mpr hg)).mpr (by linarith)
  · intro l
    have hq : r j*(a l-b l) ≤ δ l-b l := by
      by_cases hl : b l < a l
      · exact (le_div_iff₀ (sub_pos.mpr hl)).mp
          (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩))
      exact (mul_nonpos_of_nonneg_of_nonpos
        (div_pos (sub_pos.mpr (h0 j)) (sub_pos.mpr hj')).le
        (sub_nonpos.mpr (le_of_not_gt hl))).trans (sub_nonneg.mpr (h0 l).le)
    exact_mod_cast (show r j*a l+(1-r j)*b l ≤ δ l by linarith)
  have he : r j*(a j-b j) = δ j-b j := div_mul_cancel₀ _ (sub_pos.mpr hj').ne'
  exact_mod_cast (show r j*a j+(1-r j)*b j = δ j by linarith)

set_option maxHeartbeats 1400000 in
private theorem segment (hp : p.Prime) (hq : QFactorial X) (h : RationalPair K 0)
    (hk : KltPair K B) (hb : QCartier B) (hd : 0 ≤ D) (hD : QCartier D)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (hn : ¬ LC K (x • D)) :
    ∃ t : ℚ, 0 < t ∧ (t:ℝ) < x ∧
      LC K ((t:ℝ) • D + (1-(t:ℝ)) • B) ∧ ¬ KltPair K ((t:ℝ) • D + (1-(t:ℝ)) • B) := by
  let R : Fin 2 → Divisor X := Fin.cons D (fun _ => B)
  let w (u : ℝ) : Fin 2 → ℝ := Fin.cons u (fun _ => 1-u)
  have hR (i : Fin 2) : 0 ≤ R i ∧ QCartier (R i) := by
    cases i using Fin.cases
    · exact ⟨hd,hD⟩
    exact ⟨hk.2.1,hb⟩
  let M := fun i => divisorMark (hR i)
  obtain ⟨Y,a,S,hy,hs⟩ := finiteSystemTest hp K 0 h M
  have hY : IsNormal Y.S := isNormal_of_isRegular _ (isRegular_of_smooth_over_field Y.toSpec)
  have htest {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
      LC K (u • D + (1-u) • B) ↔ TestSystems K 0 M (w u) false := by
    have hn (i : Fin 2) : 0 ≤ w u i := by
      cases i using Fin.cases
      · exact hu
      exact sub_nonneg.mpr hu'
    simpa [R,w,Fin.sum_univ_two] using lcDivisorTest h hR hn
  have hstrict {u : ℝ} (hc : KltPair K (u • D + (1-u) • B)) :
      TestSystems K 0 M (w u) true := by
    intro T ht b E
    obtain ⟨z,_,hz⟩ := discPositive h.1 ht b E
    choose v hv using fun i =>
      (pullbackCoeffUnique hk.1.1 ht b E (R i) (qCartierReal (hR i).2)).exists
    refine ⟨z,v,hz,fun i => divisorOrder hk.1.1 ht (hR i) (hv i),?_⟩
    have hd' := discSub hz (coeffAdd (coeffSmul (hv 0) u) (coeffSmul (hv 1) (1-u)))
    rw [zero_add,show R 0 = D from rfl,show R 1 = B from rfl] at hd'
    obtain ⟨z',hz',he⟩ := discPositive hc ht b E
    rw [discUnique hc.1 ht he hd'] at hz'
    simpa [w,Fin.sum_univ_two] using sub_pos.mp hz'
  have h0 := hstrict (u := 0) (by simpa using hk)
  have hex (E : S) : ∃ (d : ℚ) (v : Fin 2 → ℚ),
      LogDiscrepancy a K 0 E.val d ∧ (∀ i, MarkOrder a E.val (M i) (v i)) ∧ v 1 < d := by
    obtain ⟨δ,z,hδ,hz,hlt⟩ := h0 Y hY a E.val
    obtain ⟨d,rfl⟩ := rationalDisc h hY hδ
    choose v hv using fun i => (hz i).rational h.1.1.1 hY
    refine ⟨d,v,hδ,fun i => (hv i) ▸ hz i,?_⟩
    have he : z 1 < d := by simpa [w,Fin.sum_univ_two] using hlt
    rw [hv] at he
    exact_mod_cast he
  choose δ v hδ hv h0' using hex
  have hall {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
      (hh : ∀ i, u*(v i 0:ℝ)+(1-u)*(v i 1:ℝ) ≤ δ i) :
      LC K (u • D + (1-u) • B) := by
    apply (htest hu hu').mpr
    have hn (i : Fin 2) : 0 ≤ w u i := by
      cases i using Fin.cases
      · exact hu
      exact sub_nonneg.mpr hu'
    apply (hs _ hn false).mpr
    intro E hE
    let i : S := ⟨E,hE⟩
    exact ⟨δ i,fun j => (v i j:ℝ),hδ i,hv i,by simpa [w,Fin.sum_univ_two] using hh i⟩
  have hbad : ¬∀ i, x*(v i 0:ℝ)+(1-x)*(v i 1:ℝ) ≤ δ i := by
    intro hall'
    apply hn
    exact Computing.lowerLC (hall hx.le hx1.le hall') hq (smul_nonneg hx.le hd)
      (le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr hx1.le) hk.2.1))
  obtain ⟨t,ht,ht',hh,i,hi⟩ := firstEquality δ (fun i => v i 0) (fun i => v i 1) h0' hx hbad
  refine ⟨t,ht,ht',hall (Rat.cast_nonneg.mpr ht.le) (ht'.trans hx1).le hh,fun he => ?_⟩
  obtain ⟨d,z,hd,hz,hlt⟩ := hstrict he Y hY a i.val
  have eq : z = fun j => (v i j:ℝ) := funext fun j => (hz j).unique hk.1.1 hY (hv i j)
  rw [eq,discUnique h.1.1 hY hd (hδ i)] at hlt
  exact (lt_irrefl (δ i:ℝ)) (by simpa [w,Fin.sum_univ_two,hi] using hlt)


/-- The completion, its fractional part, and the crepant trace of the
original boundary. The trace need not be effective at extracted units. -/
def Traces (I : Set ℚ) (t : ℚ) (π : X.S ⟶ U.S) (K G C M : Divisor X) : Prop :=
  Contraction π ∧ Completion π K C ∧ QRel π (K+M) 0 ∧
  ∀ R, (C R = 1 ∧ G R = 0 ∧ M R < 1) ∨
    (C R < 1 ∧ G R = C R ∧ 0 ≤ M R ∧ (M R ≠ 0 → ∃ b ∈ I, M R = (b:ℝ)) ∧
      (1-(t:ℝ))*M R ≤ C R)

theorem Traces.rational {G M : Divisor X} (h : Traces I t π K G C M) :
    RationalDiv (C-G) ∧ RationalDiv G ∧ RationalDiv M := by
  have hr : RationalDiv G := by
    intro P
    rcases h.2.2.2 P with ⟨_,e,_⟩|⟨_,e,_⟩
    · exact ⟨0,by simp [e]⟩
    rw [e]
    exact h.2.1.1 P
  refine ⟨fun P => ?_,hr,Computing.rationalBoundary h.2.1.2.1.2.1.2.1 ?_⟩
  · obtain ⟨a,ha⟩ := h.2.1.1 P
    obtain ⟨b,hb⟩ := hr P
    exact ⟨a-b,by simp [ha,hb]⟩
  obtain ⟨n,hn,hc,_⟩ := h.2.2.1
  exact ⟨n,hn,by rwa [sub_zero] at hc⟩

theorem Traces.floor {G M : Divisor X} (h : Traces I t π K G C M) : 0 ≤ C-G := by
  intro R
  rw [Finsupp.sub_apply,Finsupp.zero_apply]
  rcases h.2.2.2 R with ⟨e,f,_⟩|⟨_,e,_⟩
  · simp [e,f]
  simp [e]

private theorem carry {s r : Stage U} {u : ℝ} (w : Wall s r u)
    {G C M : Divisor s.X} {B : Divisor r.X} (hb : SameTransform w.a w.b G B)
    (h : Traces I t s.π s.K G C M) :
    ∃ F T, Traces I t r.π r.K B F T := by
  let φ := wallMap w
  have hx := s.pair.1.2.1.1
  obtain ⟨F,hF,_⟩ := transformUnique hx φ C
  obtain ⟨T,hT,_⟩ := transformUnique hx φ M
  refine ⟨F,T,transportedContraction φ hx h.1,transportedCompletion φ h.1 r.fac
    r.pair.1.2.1.2.1 w.canonical hF h.2.1,?_,fun Q => ?_⟩
  · obtain ⟨L,_,ha,hb'⟩ := w.canonical
    have ht : TransformsTo φ (s.K+M-0) (r.K+T-0) := by
      intro E P Q hp hq
      rw [sub_zero,sub_zero,Finsupp.add_apply,Finsupp.add_apply,hT E P Q hp hq,
        ← ha P E hp,← hb' Q E hq]
    exact (transportedTwist φ hx h.1 ht h.2.2.1).1
  obtain ⟨E,P,hp,hq⟩ := lifted φ Q
  rw [hF E P Q hp hq,hT E P Q hp hq,hb E P Q hp hq]
  exact h.2.2.2 P

private theorem shiftedCompletion (hk : KltPair K B) (hb : QRel π (K+B) 0) (hD : QRel π D (-K))
    (hc : LC K ((t:ℝ) • D + (1-(t:ℝ)) • B)) :
    Completion π K ((t:ℝ) • D + (1-(t:ℝ)) • B) := by
  have ht : K+B-0 ∈ rationalTwists π := hb
  have hz : D-(-K) ∈ rationalTwists π := hD
  have hr := (rationalTwists π).add_mem (rationalScale (s := t) hz)
    (rationalScale (s := 1-t) ht)
  rw [sub_zero,sub_neg_eq_add,add_comm D,Rat.cast_sub,Rat.cast_one,smul_add,smul_add,
    add_add_add_comm,← add_smul,add_sub_cancel,one_smul] at hr
  refine ⟨Computing.rationalBoundary hk.1.2.1 ?_,hc,?_⟩
  · obtain ⟨n,hn,hc,_⟩ := hr
    exact ⟨n,hn,hc⟩
  change _ ∈ rationalTwists π
  rwa [sub_zero]

set_option maxHeartbeats 1300000 in
private theorem traceModification (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (hz : IsIso U.toSpec) (hf : Contraction π) (hk : KltPair K B)
    (hb : QRel π (K+B) 0) (hi : Coefficients B I)
    (hc : Completion π K C) (hn : ¬ KltPair K C)
    (hle : (1-(t:ℝ)) • B ≤ C) :
    ∃ (W : Variety k) (a : Modification W X) (J G F M : Divisor W),
      QFactorial W ∧ Dlt J G ∧ Traces I t (a.f ≫ π) J G F M ∧
      ¬ PseudoEffective (a.f ≫ π) (J+G) := by
  have hl := hc.2.1
  have hq : QCartier (K+C) := by
    obtain ⟨n,hn,ht,_⟩ := hc.2.2
    exact ⟨n,hn,by rwa [sub_zero] at ht⟩
  obtain ⟨W,a,J,F,hqW,hg,hJ,hb',hE,hpull⟩ :=
    markedModification hp hr pr hd₀ hl hc.1 hq
  have hx := hk.1.1
  have hw := hg.1.2.1.1
  have hρ := NV.contractionComp (NV.contractionOfModification a hx) hf
  have hc' : Completion (a.f ≫ π) J F := by
    have ht := absolutePull hz hc.2.2 hx hpull
    refine ⟨Computing.rationalBoundary hg.1.2.1.2.1 ?_,hg.1,ht⟩
    obtain ⟨n,hn,ht,_⟩ := ht
    exact ⟨n,hn,by rwa [sub_zero] at ht⟩
  obtain ⟨D,hD,_,hB⟩ := pullbackExists hx hw a (K+B) hk.1.2.2
  let M := D-J
  have hM : PullsTo a (K+B) (J+M) := by rwa [show J+M = D from add_sub_cancel ..]
  have hlt := Klt.bound hk.1 hk.2.2 a hw J M hg.1.2.1.2.1 hJ hM
  let G := F.filter (fun P => F P ≠ 1)
  have htr : Traces I t (a.f ≫ π) J G F M := by
    refine ⟨hρ,hc',absolutePull hz hb hx hM,fun R => ?_⟩
    by_cases h : F R = 1
    · exact Or.inl ⟨h,by simp [G,h],hlt R⟩
    have hR : Order.coheight (a.f R.val) = 1 := Classical.byContradiction fun hR => h (hE R hR)
    let P : Prime X := ⟨_,hR⟩
    have hm : M R = B P := by simp [M,hB P R rfl,hJ P R rfl]
    refine Or.inr ⟨(hg.1.2.bound R).lt_of_ne h,by simp [G,h],?_⟩
    rw [hm,hb' P R rfl]
    exact ⟨hk.2.1 P,hi P,hle P⟩
  have hnG : 0 ≤ G := by
    intro R
    rcases htr.2.2.2 R with ⟨_,e,_⟩ | ⟨_,e,_⟩
    · rw [e,Finsupp.zero_apply]
    rw [e];exact hg.1.1 R
  refine ⟨W,a,J,G,F,M,hqW,Directed.dlt_lower hg (realCartierOfFactorial hqW _)
    hnG (sub_nonneg.mp htr.floor),htr,?_⟩
  have hex : ∃ P, F P = 1 := by
    by_contra h'
    have hh := Directed.klt_empty_floor hp hg (not_exists.mp h')
    exact hn ⟨hl.2.1,hl.1,Klt.descends hl.2.1 a hw hJ hpull hh.2.2⟩
  obtain ⟨P,hP⟩ := hex
  have ht : F-G-(-(J+G)) ∈ rationalTwists (a.f ≫ π) := classLowered hc'
  have ht' := (rationalTwists _).neg_mem ht
  rw [neg_sub] at ht'
  exact antiHorizontal hw hρ htr.rational.1 htr.floor ht' (P := P)
    (U.toSpec.homeomorph.injective (Subsingleton.elim _ _)) (by simp [G,hP])


set_option maxHeartbeats 1300000 in
theorem witness (hp : p.Prime) (hr : InRange p X)
    {n₀ : ℕ} (pr : Through.{u} p n₀) (hd₀ : topologicalKrullDim X.S ≤ n₀)
    (h : RankOneCompletion π K B I)
    (hnn : 0 ≤ D) (hrat : RationalDiv D) (ht : QRel π D (-K))
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (hn : ¬ LC K (x • D)) :
    ∃ (t : ℚ) (Y Z : Variety k) (f : Y.S ⟶ Z.S) (L G F M : Divisor Y),
      0 < t ∧ (t:ℝ) < x ∧ topologicalKrullDim Y.S = topologicalKrullDim X.S ∧
      topologicalKrullDim Z.S < topologicalKrullDim Y.S ∧
      QFactorial Y ∧ RankOne f ∧ KltPair L G ∧ Ample f (-(L+G)) ∧ Traces I t f L G F M := by
  obtain ⟨hz,hf,_,hq,ha,hk,hi,hb⟩ := h
  have h0 : RationalPair K 0 := by
    have hb0 := Directed.dlt_lower (MarkedScaling.dltOfKlt hk)
      (realCartierOfFactorial hq (K+0)) (le_refl 0) hk.2.1
    refine ⟨Directed.klt_empty_floor hp hb0 (fun _ => zero_ne_one),fun _ => ⟨0,by simp⟩,?_⟩
    rw [add_zero]
    exact hq K (integralCanonical hk.1.2.1)
  obtain ⟨t,ht0,htx,hc,hne⟩ := segment hp hq h0 hk
    (Gap.qWeil hq (completionRational hk hb).1) hnn (Gap.qWeil hq hrat) hx hx1 hn
  have hc' := shiftedCompletion (t := t) hk hb ht hc
  obtain ⟨W,a,J,G,C,M,hqW,hg,htr,hneg⟩ := traceModification hp hr pr hd₀ hz hf hk hb hi hc' hne
    (le_add_of_nonneg_left (smul_nonneg (Rat.cast_pos.mpr ht0).le hnn))
  have hW := Meeting.modificationDim a
  have hrW : InRange p W := ⟨hr.1,hW.trans_lt hr.2⟩
  let A (Y : Variety k) (ρ : Y.S ⟶ U.S) (L G : Divisor Y) :=
    topologicalKrullDim Y.S = topologicalKrullDim X.S ∧ ∃ F T, Traces I t ρ L G F T
  have hi' : A W (a.f ≫ π) J G := ⟨hW,C,M,htr⟩
  have step {s r : Stage U} {u : ℝ} (w : Wall s r u) (_ : 0 < u)
      (_ : Dlt s.K (s.B-s.C)) (_ : Dlt r.K (r.B-r.C))
      (hh : A s.X s.π s.K (s.B-s.C)) : A r.X r.π r.K (r.B-r.C) := by
    obtain ⟨hd,S,T,hS⟩ := hh
    refine ⟨?_,carry w ?_ hS⟩
    · rw [← Meeting.modificationDim w.b,Meeting.modificationDim w.a]
      exact hd
    intro E P Q hp hq
    rw [Finsupp.sub_apply,Finsupp.sub_apply,w.boundary E P Q hp hq,w.scaling E P Q hp hq]
  obtain ⟨Y,Z,ρ,f,q,L,H,hf,hR,_,heq,hlt,ha,hY,hL,hd,F,T,hS⟩ :=
    moriProgram hp hrW pr (hW.le.trans hd₀) htr.1.1 hqW hg hneg A hi' step
  have hy := hL.1.2.1.1
  refine ⟨t,Y,Z,f,L,H,F,T,ht0,htx,hd,hlt,hY,hR,Directed.klt_empty_floor hp hL ?_,
    ha,hf,⟨hS.2.1.1,hS.2.1.2.1,twistOverFactor hy hf heq hS.2.1.2.2⟩,
    twistOverFactor hy hf heq hS.2.2.1,hS.2.2.2⟩
  intro R
  rcases hS.2.2.2 R with ⟨_,he,_⟩|⟨hlt,he,_⟩
  · rw [he];exact zero_ne_one
  rw [he];exact hlt.ne

end BCHM.Bounded.Alpha
end
