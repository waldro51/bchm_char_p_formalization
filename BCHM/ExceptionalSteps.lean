module

public import BCHM.Types.Effective
import BCHM.Session4.ExGraph
import BCHM.Session4.ExResolvedBoundary
import BCHM.Session4.ExRationalLC
import BCHM.Session1.ProjectiveAmple
import BCHM.Session2.DilutionRegular
import BCHM.Session3.AmpleModels
import BCHM.Session4.DirAmple
import BCHM.Session4.Mobile
import BCHM.Session4.StageEquivalence
import BCHM.Dilution
import BCHM.Session5.Ample
import BCHM.Session5.Relative
import Mathlib.Basic.Real.Pointwise

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical Pointwise
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

namespace ExceptionalSteps

/-- The signed exceptional difference for a boundary carrying every
exceptional divisor with coefficient one. -/
structure FullFloor (a : Modification Y X) (K B : Divisor X) where
  L : Divisor Y
  G : Divisor Y
  dlt : Dlt L G
  fac : QFactorial Y
  canonical : PushesTo a L K
  boundary : PushesTo a G B
  floor : ∀ P, Exceptional a P → G P = 1
  D : Divisor Y
  pull : PullsTo a (K+B) D

abbrev FullFloor.error {a : Modification Y X} {K B : Divisor X} (R : FullFloor a K B) :=
  R.L + R.G - R.D

variable {a : Modification Y X} {K B : Divisor X}

-- @supports step:mod
-- @proof mod:discrepancy | 8616 | standard
/-- The error is exceptional. At each exceptional prime its coefficient
is exactly the log discrepancy on the original pair. -/
theorem fullCoefficients (h : SubPair K B) (R : FullFloor a K B) :
    (∀ P ∈ R.error.support, Exceptional a P) ∧
    ∀ P, Exceptional a P → LogDiscrepancy a K B P (R.error P) := by
  have hw : IsNormal Y.S := R.dlt.1.2.1.1
  obtain ⟨L, hL, hL'⟩ := pullbackExists h.1 hw a (K+B) h.2.2
  have hd (P : Prime Y) : R.D P = L P := by
    obtain ⟨q, _, hu⟩ := pullbackCoeffUnique h.1 hw a P (K+B) h.2.2
    exact (hu _ (R.pull P)).trans (hu _ (hL P)).symm
  constructor
  · intro P hP hne
    have hc : Order.coheight (a.f P.val) = 1 := by
      simpa [Exceptional] using hne
    let Q : Prime X := ⟨a.f P.val, hc⟩
    have hzero : R.error P = 0 := by
      simp [FullFloor.error, hd P, hL'.2 Q P rfl, R.canonical Q P rfl, R.boundary Q P rfl]
    exact (Finsupp.mem_support_iff.mp hP) hzero
  · intro P hP
    refine ⟨R.L, R.dlt.1.2.1.2.1, R.canonical, ?_⟩
    have he : 1 + R.L P - R.error P = R.D P := by
      simp [FullFloor.error, R.floor P hP]
      ring
    rw [he]
    exact R.pull P

private theorem zeroOnPulledDivisor [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D : Divisor X} {G : Divisor Y} (hD : RCartier D) (hp : PullsTo a D G)
    (α : CurveClass Y) (hα : α ∈ Cone a.f) : α G = 0 := by
  have hv (C : Curve Y) (hc : C.Vertical a.f) : degree C G = degree C 0 := by
    rw [Session4.degreePullConstant a hx hy C hc hD hp, Session4.degreeZero hy C]
  have hzero : α 0 = 0 := by
    simpa using (Session1.cone_linear hy (Session1.realZero (X := Y))
      Session1.realZero 1 hα).symm
  exact (Session1.cone_eq (Session4.pullRCartier a hx hy hD hp) Session1.realZero hv hα).trans
    hzero

private theorem negativeEffectivePrime [IsAlgClosed k] (hy : IsNormal Y.S) (hfac : QFactorial Y)
    {D : Divisor Y} (heff : 0 ≤ D) (hex : ∀ P ∈ D.support, Exceptional a P)
    (α : CurveClass Y) (hα : α ∈ Cone a.f) (hneg : α D < 0) :
    ∃ P, Exceptional a P ∧ α P.divisor < 0 := by
  by_contra! hp
  have hs : ∀ F : Finset (Prime Y), F ⊆ D.support →
      0 ≤ α (∑ P ∈ F, D P • P.divisor) := by
    intro F hF
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have hz := Session1.cone_linear hy (Session1.realZero (X := Y)) Session1.realZero 1 hα
      have hzero : α 0 = 0 := by simpa using hz.symm
      rw [hzero]
    | @insert P F hP ih =>
      rw [Finset.sum_insert hP, add_comm]
      rw [Session1.cone_linear hy (realCartierOfFactorial hfac _)
        (realCartierOfFactorial hfac _) (D P) hα]
      exact add_nonneg (ih (fun Q hQ => hF (Finset.mem_insert_of_mem hQ)))
        (mul_nonneg (heff P) (hp P (hex P (hF (Finset.mem_insert_self P F)))))
  have hsum : ∑ P ∈ D.support, D P • P.divisor = D := by
    simpa only [Finsupp.sum, Prime.divisor, Finsupp.smul_single_one] using Finsupp.sum_single D
  exact (not_lt_of_ge (hsum ▸ hs _ (fun _ hP => hP))) hneg

/-- A full-floor comparison error is nonnegative when the original pair
is log canonical. -/
theorem fullErrorNonnegativeOfLC [IsAlgClosed k] (h : SubPair K B) (hlc : LC K B)
    (R : FullFloor a K B) : 0 ≤ R.error := by
  have hy := R.dlt.1.2.1.1
  obtain ⟨hex, _⟩ := fullCoefficients h R
  intro P
  by_cases hP : P ∈ R.error.support
  · obtain ⟨d, ⟨L, hL, hpush, hcoef⟩, hd⟩ := hlc.2.2 Y hy a P
    have hL' : L = R.L := (canonicalLift a h.1 hy K h.2.1).unique
      ⟨hL, hpush⟩ ⟨R.dlt.1.2.1.2.1, R.canonical⟩
    rw [hL'] at hcoef
    have hEq := (pullbackCoeffUnique h.1 hy a P (K+B) h.2.2).unique hcoef (R.pull P)
    change 0 ≤ R.error P
    simp only [FullFloor.error, Finsupp.sub_apply, Finsupp.add_apply, R.floor P (hex P hP)]
    linarith
  · change 0 ≤ R.error P
    rw [Finsupp.notMem_support_iff.mp hP]

/-- A non-nef marked full floor over an lc pair must retain a positive
comparison coefficient. -/
theorem positiveFullErrorOfLCNonNef [IsAlgClosed k] (h : SubPair K B) (hlc : LC K B)
    (R : FullFloor a K B) (hn : ¬ Nef a.f (R.L+R.G)) : ∃ P, 0 < R.error P := by
  by_contra! hnonpos
  have he : R.error = 0 := le_antisymm hnonpos (fullErrorNonnegativeOfLC h hlc R)
  have hEq : R.L+R.G = R.D := sub_eq_zero.mp he
  apply hn
  rw [hEq]
  have hy := R.dlt.1.2.1.1
  apply (nefCurveCriterion _ a.projective hy _ (Session4.pullRCartier a h.1 hy h.2.2 R.pull)).mpr
  intro C hC
  rw [Session4.degreePullConstant a h.1 hy C hC h.2.2 R.pull]

/-- Over a rationally factorial target, every extremal ray is negative on
some exceptional prime, independent of the boundary. -/
theorem negativeExceptionalPrime [IsAlgClosed k] (a : Modification Y X)
    (hx : IsNormal X.S) (hy : IsNormal Y.S) (hfac : QFactorial X) (hyfac : QFactorial Y)
    (α : CurveClass Y) (he : Extremal a.f α) :
    ∃ P, Exceptional a P ∧ α P.divisor < 0 := by
  obtain ⟨H, hH, _⟩ := Session1.effectiveAmple hy a.projective
  obtain ⟨T, hT, _⟩ := pushforwardUnique a hx hy H
  have hTr := realCartierOfFactorial hfac T
  obtain ⟨M, hM, hMr, hMpush⟩ := pullbackExists hx hy a T hTr
  have hHample := Session1.ampleOfCartier hH
  have hHnef := Session5.nefOfAmple hHample
  have hHM : Nef a.f (H-M) :=
    (nefCurveCriterion a.f a.projective hy _ (Session1.realSub hHnef.1 hMr)).mpr <| by
      intro C hc
      rw [Session4.degreeSub hy C hHnef.1 hMr,
        Session4.degreePullConstant a hx hy C hc hTr hM, sub_zero]
      exact (nefCurveCriterion a.f a.projective hy _ hHnef.1).mp hHnef C hc
  have hpush : PushesTo a (M-H) 0 := by
    intro Q P hp
    simp [hMpush Q P hp, hT Q P hp]
  have heff : 0 ≤ M-H :=
    negativity a hx hy _ 0 (by simpa only [neg_sub] using hHM) hpush le_rfl
  have hex (P : Prime Y) (hp : P ∈ (M-H).support) : Exceptional a P := by
    intro hc
    have hco : Order.coheight (a.f P.val) = 1 := by simpa [Exceptional] using hc
    exact Finsupp.mem_support_iff.mp hp (hpush ⟨_, hco⟩ P rfl)
  have hHpos := (ampleConeCriterion a.f a.projective hy _ hHnef.1).mp hHample α he.1 he.2.1
  have hMz := zeroOnPulledDivisor hx hy hTr hM α he.1
  have hneg : α (M-H) < 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ H,
      Session1.cone_linear hy hMr hHnef.1 (-1) he.1, hMz, zero_add, neg_one_mul]
    exact neg_neg_of_pos hHpos
  exact negativeEffectivePrime hy hyfac heff hex α he.1 hneg

-- @supports step:mod
-- @proof mod:negative | 8619 | hard
/-- On a rationally factorial base, or for log canonical input, every
negative ray has negative intersection with an exceptional unit prime. -/
theorem floorRay [IsAlgClosed k] (h : SubPair K B) (hf : QFactorial X ∨ LC K B)
    (R : FullFloor a K B) (α : CurveClass Y) (he : Extremal a.f α)
    (hn : α (R.L+R.G) < 0) : ∃ P, Exceptional a P ∧ α P.divisor < 0 := by
  have hy := R.dlt.1.2.1.1
  rcases hf with hfac | hlc
  · exact negativeExceptionalPrime a h.1 hy hfac R.fac α he
  · obtain ⟨hex, _⟩ := fullCoefficients h R
    have heff := fullErrorNonnegativeOfLC h hlc R
    have hDrc := Session4.pullRCartier a h.1 hy h.2.2 R.pull
    have hDz := zeroOnPulledDivisor h.1 hy h.2.2 R.pull α he.1
    have hEr := realCartierOfFactorial R.fac R.error
    have herr : α R.error < 0 := by
      have hadd : R.L+R.G = R.D+R.error := by dsimp [FullFloor.error]; abel
      rw [hadd, ← one_smul ℝ R.error, Session1.cone_linear hy hDrc hEr 1 he.1,
        hDz, one_mul, zero_add] at hn
      exact hn
    exact negativeEffectivePrime hy R.fac heff hex α he.1 herr

private theorem nefPullDifferenceSign [IsAlgClosed k] (hx : IsNormal X.S) (hy : IsNormal Y.S)
    {D₀ : Divisor X} {A M : Divisor Y} (hD₀ : RCartier D₀) (hp : PullsTo a D₀ M)
    (hn : Nef a.f A) (hz : PushesTo a (-(A-M)) 0) : A-M ≤ 0 := by
  have hm := Session4.pullRCartier a hx hy hD₀ hp
  have hr : RCartier (A-M) := Session1.realSub hn.1 hm
  have hnef : Nef a.f (A-M) := (nefCurveCriterion a.f a.projective hy _ hr).mpr <| by
    intro C hc
    have hC := (nefCurveCriterion a.f a.projective hy _ hn.1).mp hn C hc
    simpa only [Session4.degreeSub hy C hn.1 hm,
      Session4.degreePullConstant a hx hy C hc hD₀ hp, sub_zero] using hC
  have hneg : Nef a.f (-(-(A-M))) := by simpa only [neg_neg] using hnef
  exact neg_nonneg.mp (negativity a hx hy _ _ hneg hz le_rfl)

-- @supports mod:endpoint
-- @proof mod:sign | 8629 | hard
/-- Negativity applied to a relatively nef exceptional expression rules
out survival of a prime with positive discrepancy. -/
theorem nefSign [IsAlgClosed k] (h : SubPair K B) (R : FullFloor a K B)
    (hn : Nef a.f (R.L+R.G)) : R.error ≤ 0 := by
  have hy : IsNormal Y.S := R.dlt.1.2.1.1
  have hp : PushesTo a (-R.error) 0 := by
    intro P E he
    have hE : ¬ Exceptional a E := by simp [Exceptional, he, P.property]
    have hzero : R.error E = 0 :=
      Finsupp.notMem_support_iff.mp (fun hm => hE ((fullCoefficients h R).1 E hm))
    simp only [Finsupp.neg_apply, Finsupp.zero_apply, hzero, neg_zero]
  exact nefPullDifferenceSign h.1 hy h.2.2 R.pull hn hp

/-- A nef wall bounds the marked error after subtracting the exceptional
scaling divisor. The exceptional coefficients of the boundary may vary. -/
theorem shiftedMarkedErrorSign [IsAlgClosed k] (h : SubPair K B) (hy : IsNormal Y.S)
    (hfac : QFactorial Y) (L G D : Divisor Y) (hL : PushesTo a L K)
    (hG : PushesTo a G B) (hD : PullsTo a (K+B) D) (J C : Divisor Y)
    (hJ : ∀ Q, J Q ≠ 0 → Exceptional a Q) (hC : RelLinEq a.f C (-J))
    (s : ℝ) (hn : Nef a.f (L+G+s • C)) : L+G-D-s • J ≤ 0 := by
  let A := L+G+s • (-J)
  have hA : RCartier A := realCartierOfFactorial hfac A
  have hLin : RelLinEq a.f (L+G+s • C) A := (RelLinEq.refl a.f (L+G)).add (hC.smul s)
  have hnum := numericalOfLinear a.f a.projective hy _ _ hLin
  have hnef : Nef a.f A := (nefCurveCriterion a.f a.projective hy _ hA).mpr <| by
    intro Z hZ
    rw [← Session1.degree_eq hy hn.1 hA hnum hZ]
    exact (nefCurveCriterion a.f a.projective hy _ hn.1).mp hn Z hZ
  have heq : A-D = L+G-D-s • J := by
    dsimp [A]
    rw [smul_neg]
    abel
  rw [← heq]
  apply nefPullDifferenceSign h.1 hy h.2.2 hD hnef
  intro P Q hp
  have hnQ : ¬ Exceptional a Q := by simp [Exceptional,hp,P.property]
  have hJ₀ : J Q = 0 := not_not.mp fun hQ => hnQ (hJ Q hQ)
  have hDp := hD.pushesTo h.1 hy
  simp only [heq,Finsupp.neg_apply,Finsupp.zero_apply,Finsupp.sub_apply,Finsupp.add_apply,
    Finsupp.smul_apply,hL P Q hp,hG P Q hp,hDp P Q hp,hJ₀,sub_self,smul_zero,neg_zero]

/-- Specialize the marked wall sign to a boundary carrying the full floor. -/
theorem shiftedErrorSign [IsAlgClosed k] (h : SubPair K B) (R : FullFloor a K B)
    (J C : Divisor Y) (hJ : ∀ Q, J Q ≠ 0 → Exceptional a Q)
    (hC : RelLinEq a.f C (-J)) (s : ℝ) (hn : Nef a.f (R.L+R.G+s • C)) :
    R.error-s • J ≤ 0 :=
  shiftedMarkedErrorSign h R.dlt.1.2.1.1 R.fac R.L R.G R.D R.canonical R.boundary R.pull J C hJ hC s hn

-- @supports mod:run
-- @proof mod:reserve | 8638 | standard
/-- All nef walls retaining a positive discrepancy admit the same strictly
positive reserve, by taking half the least positive ratio on the original list. -/
theorem reserve {ι : Type u} [Fintype ι] (d g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Set ι) (s : ℝ), (∃ i ∈ J, 0 < d i) →
      (∀ i ∈ J, d i-s*g i ≤ 0) → δ < s := by
  classical
  let J₀ := Finset.univ.filter fun i => 0 < d i
  by_cases hJ₀ : J₀.Nonempty
  · let m := J₀.inf' hJ₀ (fun i => d i / g i)
    have hm : 0 < m := (Finset.lt_inf'_iff hJ₀).mpr fun i hi =>
      div_pos (Finset.mem_filter.mp hi).2 (hg i)
    refine ⟨m/2, by positivity, ?_⟩
    rintro J s ⟨i, hi, hd⟩ hs
    have hmi : m ≤ d i / g i := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩)
    have his : d i / g i ≤ s := (div_le_iff₀ (hg i)).mpr (by linarith [hs i hi])
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro J s ⟨i, _, hi⟩ _
    exact (hJ₀ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim

/-- Resolve the original pair while putting every exceptional prime on the floor. -/
theorem initialFullFloor [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (hb : IsBoundary B) (hrat : RationalDiv B) :
    ∃ (T : Variety k) (a : Modification T X) (R : FullFloor a K B) (J : Divisor T),
      Cartier J ∧ 0 ≤ J ∧ Ample a.f (-J) ∧ (∀ Q, J Q ≠ 0 ↔ Exceptional a Q) ∧
      RationalDiv R.G ∧ (∀ x, SNCAt R.G x) := by
  let Z : Closeds X.S := ⟨support B, Session4.supportClosed B⟩
  have hZ : Z ≠ ⊤ := by
    intro he
    have hm : genericPoint X.S ∈ Z := by rw [he]; trivial
    exact Session4.genericNotMemSupport B hm
  let marks : Markings X :=
    ⟨{Z}, fun T hT => (Finset.mem_singleton.mp hT).symm ▸ hZ, ∅, by simp, ∅, ∅, by simp⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hFrob : (frobenius k p).Finite :=
    RingHom.Finite.of_surjective _ (surjective_frobenius k p)
  obtain ⟨W, a, _, hw, _, _, _, ⟨T, hT, hTex, hStrict⟩, ⟨J, hJ, hJe, hJa, hJSupp⟩⟩ :=
    simultaneousResolution hFrob h.1 marks ⊥ (by simp [Markings.GoodOn, marks])
  obtain ⟨L, ⟨hL, hLp⟩, _⟩ := canonicalLift a h.1 hw K h.2.1
  obtain ⟨P, hP, _, hPp⟩ := pullbackExists h.1 hw a (K+B) h.2.2
  have hM : marks.closedUnion = Z := by simp [marks, Markings.closedUnion]
  obtain ⟨G, E, _, hGp, _, hGex, hSNC⟩ :=
    Session4.adjustedBoundary a hw hLp hPp hJSupp T
      (fun x hx => hT (show x ∈ marks.closedUnion.preimage a.f.continuous from by rwa [hM]))
      hTex hStrict (fun _ => 1)
  have hcoeff (Q : Prime W) : 0 ≤ G Q ∧ G Q ≤ 1 ∧ ∃ m : ℚ, G Q = (m : ℝ) := by
    by_cases hQ : Exceptional a Q
    · rw [hGex Q hQ]
      exact ⟨zero_le_one, le_rfl, 1, by norm_num⟩
    · have hco : Order.coheight (a.f Q.val) = 1 := by simpa [Exceptional] using hQ
      let P' : Prime X := ⟨a.f Q.val, hco⟩
      rw [hGp P' Q rfl]
      exact ⟨hb.1 P', hb.2 P', hrat P'⟩
  have hReal := Dilution.realCartierOnRegular hw (fun x => (hSNC x).1)
  have hfac : QFactorial W := fun D hD => Session4.rationalCartierOfReal (hReal D) <| by
    intro Q
    obtain ⟨m, hm⟩ := hD Q
    exact ⟨m, by exact_mod_cast hm⟩
  have hSub : SubPair L G := ⟨hw, hL, hReal _⟩
  have hLC : LC L G := ⟨fun Q => (hcoeff Q).1,
    (sncSubLC L G hSub hSNC).mpr (fun Q => (hcoeff Q).2.1)⟩
  have hDlt : Dlt L G := ⟨hLC, ⊤, fun x _ => hSNC x, by intros; trivial⟩
  let R : FullFloor a K B := ⟨L, G, hDlt, hfac, hLp, hGp, hGex, P, hP⟩
  exact ⟨W, a, R, J, hJ, hJe, hJa, hJSupp, fun Q => (hcoeff Q).2.2, hSNC⟩

/-- Dilute a relatively ample exceptional direction while keeping the unit primes. -/
theorem dltFloorScaling [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (L G : Divisor Y) (hPair : Dlt L G) (hFac : QFactorial Y) (J : Divisor Y) (hJ : Cartier J) (hJa : Ample a.f (-J)) :
    ∃ (C : Divisor Y) (m : ℕ) (v : ℚ), 0 < m ∧ 0 < v ∧ 0 ≤ C ∧
      Ample a.f C ∧ RelLinEq a.f C (m • (-J)) ∧ Ample a.f (L+G+(v : ℝ) • C) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ v → Dlt L (G+t • C) ∧
        ∀ Q, (G+t • C) Q = 1 ↔ G Q = 1 := by
  have hy := hPair.1.2.1.1
  have hD := hPair.1.2.1.2.2
  have hrat : RationalDiv (-J) := by
    intro Q
    obtain ⟨z, hz⟩ := Comparison.integralOfCartier hJ Q
    exact ⟨-(z : ℚ), by simp [Finsupp.neg_apply, hz]⟩
  obtain ⟨m, hm, ham⟩ := Session3.Models.ampleMultiple hrat hJa
  let A := m • (-J)
  have hA : Ample a.f A := Session1.ampleOfCartier ham
  have hAs : Semiample a.f A := Directed.semiample_of_ample hy _ hA
  obtain ⟨ε, hε, hopen⟩ := ampleOpen a.f a.projective hy A (L+G) hA hD
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hnR : 0 < (n : ℝ) := (inv_pos.mpr hε).trans hn
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast hnR
  have hsmall : |(n : ℝ)⁻¹| < ε := by
    rw [abs_of_pos (inv_pos.mpr hnR)]
    exact (inv_lt_comm₀ hnR hε).mpr hn
  have hupper : Ample a.f (L+G+(n : ℝ) • A) := by
    simpa only [smul_add, smul_smul, mul_inv_cancel₀ hnR.ne', one_smul, add_comm] using
      Session4.ampleScale (hopen _ hsmall) hnR
  obtain ⟨C, hC, hLin, _, _, hDlt⟩ :=
    Dilution.dltPerturbation hp a.f a.projective L G A hPair hAs (n : ℚ) hnQ
  have hCA := BPF.ampleOfRealEquivalent hy a.projective
    (realCartierOfFactorial hFac C) hA hLin
  have hCL : RelLinEq a.f (L+G+(n : ℝ) • C) (L+G+(n : ℝ) • A) :=
    (RelLinEq.refl a.f (L+G)).add (hLin.smul _)
  have hCA' := BPF.ampleOfRealEquivalent hy a.projective
    (realCartierOfFactorial hFac (L+G+(n : ℝ) • C)) hupper hCL
  refine ⟨C, m, n, hm, hnQ, hC, hCA, hLin, ?_, fun t ht huv => ?_⟩
  · simpa only [Rat.cast_natCast] using hCA'
  · exact ⟨(hDlt t ht huv).1, (hDlt t ht huv).2.2⟩

private theorem initialFloorScaling [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (R : FullFloor a K B) (J : Divisor Y) (hJ : Cartier J) (hJa : Ample a.f (-J)) :
    ∃ (C : Divisor Y) (m : ℕ) (v : ℚ), 0 < m ∧ 0 < v ∧ 0 ≤ C ∧
      Ample a.f C ∧ RelLinEq a.f C (m • (-J)) ∧ Ample a.f (R.L+R.G+(v : ℝ) • C) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ v → Dlt R.L (R.G+t • C) ∧
        ∀ Q, (R.G+t • C) Q = 1 ↔ R.G Q = 1 :=
  dltFloorScaling hp R.L R.G R.dlt R.fac J hJ hJa

/-- Once a positive piece of the nonnegative scaling direction is put into
the boundary, it remains in its fractional part throughout the interval
on which dilution preserves the floor. -/
theorem shiftedFraction (G C : Divisor Y) (hG : 0 ≤ G) (hC : 0 ≤ C) {δ t : ℝ}
    (hδ : 0 < δ) (hδt : δ ≤ t) (hfloor : ∀ Q, (G+t • C) Q = 1 ↔ G Q = 1) :
    δ • C ≤ Fraction (G+t • C) := by
  intro Q
  by_cases hQ : (G+t • C) Q = 1
  · have hGQ := (hfloor Q).mp hQ
    have htC : t * C Q = 0 := by
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hGQ] at hQ
      linarith only [hQ]
    have hz : C Q = 0 := (mul_eq_zero.mp htC).resolve_left (hδ.trans_le hδt).ne'
    rw [Fraction,Finsupp.filter_apply,ite_eq_right (not_not.mpr hQ),Finsupp.smul_apply,hz,smul_zero]
  · rw [Fraction,Finsupp.filter_apply,ite_eq_left hQ]
    simp only [Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hδt (hC Q)).trans (le_add_of_nonneg_left (hG Q))

theorem shiftedAmpleFraction {f : Y.S ⟶ W.S} (G C : Divisor Y) (hG : 0 ≤ G)
    (hC : 0 ≤ C) (ha : Ample f C) {δ t : ℝ} (hδ : 0 < δ) (hδt : δ ≤ t)
    (hfloor : ∀ Q, (G+t • C) Q = 1 ↔ G Q = 1) : AmpleFraction f (G+t • C) :=
  ⟨δ • C, smul_nonneg hδ.le hC, Session4.ampleScale ha hδ, shiftedFraction G C hG hC hδ hδt hfloor⟩

/-- A ray negative after paying the reserve is also negative before it.
The higher nef endpoint gives the sign along the scaling direction. -/
theorem shiftedFloorRay [IsAlgClosed k] (h : SubPair K B) (hf : QFactorial X ∨ LC K B)
    (R : FullFloor a K B) (C : Divisor Y) {δ v : ℝ} (hδ : 0 ≤ δ) (hv : δ < v)
    (hUpper : Nef a.f (R.L+R.G+v • C))
    (hfloor : ∀ Q, R.G Q = 1 → (R.G+δ • C) Q = 1)
    (α : CurveClass Y) (hα : Extremal a.f α) (hn : α (R.L+R.G+δ • C) < 0) :
    ∃ P, (R.G+δ • C) P = 1 ∧ α P.divisor < 0 := by
  have hy := R.dlt.1.2.1.1
  have hreal := realCartierOfFactorial R.fac
  rw [Session1.cone_linear hy (hreal _) (hreal C) δ hα.1] at hn
  have hup := Session1.cone_nonneg hUpper.1
    ((nefCurveCriterion _ a.projective hy _ hUpper.1).mp hUpper) hα.1
  rw [Session1.cone_linear hy (hreal _) (hreal C) v hα.1] at hup
  have hC : 0 < α C := by
    by_contra! hC
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv.le) hC
    linarith only [hm, hup, hn]
  have hn' := lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hδ hC.le)) hn
  obtain ⟨P, hP, hneg⟩ := floorRay h hf R α hα hn'
  exact ⟨P, hfloor P (R.floor P hP), hneg⟩

/-- A positive exceptional discrepancy leaves room to reserve a positive
piece of the diluted scaling direction while keeping the adjoint non-nef. -/
theorem preparePositiveFloorScaling [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : SubPair K B) (R : FullFloor a K B) (J : Divisor Y) (hJ : Cartier J)
    (hJe : 0 ≤ J) (hJa : Ample a.f (-J)) (hJEx : ∀ Q, J Q ≠ 0 ↔ Exceptional a Q)
    (hPositive : ∃ Q, 0 < R.error Q) :
    ∃ (C : Divisor Y) (m : ℕ) (δ v : ℚ), 0 < m ∧ 0 < δ ∧ δ < v ∧
      0 ≤ C ∧ RelLinEq a.f C (m • (-J)) ∧
      Ample a.f (R.L+R.G+(v : ℝ) • C) ∧ ¬ Nef a.f (R.L+R.G+(δ : ℝ) • C) ∧
      (δ : ℝ) • C ≤ Fraction (R.G+(δ : ℝ) • C) ∧
      (∀ Q, 0 < R.error Q → (δ : ℝ) * (m • J) Q < R.error Q) ∧
      ∀ t ∈ Set.Icc (δ : ℝ) (v : ℝ), Dlt R.L (R.G+t • C) ∧ AmpleFraction a.f (R.G+t • C) := by
  obtain ⟨C, m, v, hm, hv, hC, hCa, hLin, hUpper, hDlt⟩ :=
    initialFloorScaling hp R J hJ hJa
  let J' := m • J
  let ι := {Q : Prime Y // Q ∈ J.support}
  let d (i : ι) := R.error i.val
  let g (i : ι) := J' i.val
  have hg (i : ι) : 0 < g i := by
    have hi : 0 < J i.val :=
      (hJe i.val).lt_of_ne (Finsupp.mem_support_iff.mp i.property).symm
    change 0 < (m • J) i.val
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hm) hi
  obtain ⟨b, hb, hb'⟩ := reserve d g hg
  have hvR : 0 < (v : ℝ) := Rat.cast_pos.mpr hv
  obtain ⟨δ, hδ, hδbv⟩ := exists_rat_btwn (lt_min hb hvR)
  have hδb := hδbv.trans_le (min_le_left _ _)
  have hδv := hδbv.trans_le (min_le_right _ _)
  have hJ' (Q : Prime Y) (hQ : J' Q ≠ 0) : Exceptional a Q := by
    by_contra hne
    have hz : J Q = 0 := not_not.mp fun h => hne ((hJEx Q).mp h)
    exact hQ (by simp [J', hz])
  have hLin' : RelLinEq a.f C (-J') := by simpa only [J', smul_neg] using hLin
  have hReserve (Q : Prime Y) (hQ : 0 < R.error Q) : (δ : ℝ) * J' Q < R.error Q := by
    have hEx : Exceptional a Q :=
      (fullCoefficients h R).1 Q (Finsupp.mem_support_iff.mpr hQ.ne')
    let j : ι := ⟨Q, Finsupp.mem_support_iff.mpr ((hJEx Q).mpr hEx)⟩
    have hb₀ : b < d j / g j := hb' {j} _ ⟨j, Set.mem_singleton _, hQ⟩ <| by
      intro i hi
      rw [Set.mem_singleton_iff] at hi
      subst i
      rw [div_mul_cancel₀ _ (hg j).ne', sub_self]
    exact (lt_div_iff₀ (hg j)).mp (hδb.trans hb₀)
  obtain ⟨Q, hQ⟩ := hPositive
  have hEx : Exceptional a Q :=
    (fullCoefficients h R).1 Q (Finsupp.mem_support_iff.mpr hQ.ne')
  let i : ι := ⟨Q, Finsupp.mem_support_iff.mpr ((hJEx Q).mpr hEx)⟩
  have hnot : ¬ Nef a.f (R.L+R.G+(δ : ℝ) • C) := by
    intro hn
    have hs := shiftedErrorSign h R J' C hJ' hLin' (δ : ℝ) hn
    have hcoeff (j : ι) (_ : j ∈ (Set.univ : Set ι)) : d j-(δ : ℝ)*g j ≤ 0 := by
      simpa only [d, g, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] using hs j.val
    exact (not_lt_of_ge hδb.le) (hb' Set.univ (δ : ℝ) ⟨i, trivial, hQ⟩ hcoeff)
  refine ⟨C, m, δ, v, hm, Rat.cast_pos.mp hδ, Rat.cast_lt.mp hδv, hC, hLin, hUpper,
    hnot, shiftedFraction R.G C R.dlt.1.1 hC hδ le_rfl (hDlt δ hδ.le hδv.le).2, hReserve, ?_⟩
  intro t ht
  obtain ⟨hd, hF⟩ := hDlt t (hδ.le.trans ht.1) ht.2
  exact ⟨hd, shiftedAmpleFraction R.G C R.dlt.1.1 hC hCa hδ ht.1 hF⟩

-- The absolute run assertion is in Session4.ExFloorConclusions.
-- The induction uses Session4.infiniteRunOfThrough.

private theorem finishFloorSupport (h : SubPair K B) (R : FullFloor a K B) (hs : R.error ≤ 0) :
    0 ≤ -R.error ∧ a.f '' support (-R.error) ⊆ NonLocus K B := by
  obtain ⟨hex, hdis⟩ := fullCoefficients h R
  have hw := R.dlt.1.2.1.1
  refine ⟨neg_nonneg.mpr hs, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  simp only [support, Set.mem_iUnion] at hx
  obtain ⟨P, hP, hx⟩ := hx
  have hP' : P ∈ R.error.support := by
    apply Finsupp.mem_support_iff.mpr
    intro hzero
    exact (Finsupp.mem_support_iff.mp hP) (by simp only [Finsupp.neg_apply, hzero, neg_zero])
  have hd : R.error P < 0 :=
    lt_of_le_of_ne (hs P) (Finsupp.mem_support_iff.mp hP')
  let v : Place X := ⟨Y, hw, a, P⟩
  refine ⟨v, R.error P, hdis P (hex P hP'), hd, ?_⟩
  exact map_mem_closure a.f.continuous hx fun z hz =>
    (Set.mem_singleton_iff.mpr (congrArg a.f (Set.mem_singleton_iff.mp hz)))

-- @supports step:mod
-- @proof mod:endpoint | 8646 | standard
/-- Over a perfect field uniqueness of the canonical trace forces
the exceptional error to vanish on lc pairs. In general its negative
is effective and supported over the non-lc locus. -/
theorem finishFloor [PerfectField k] (h : SubPair K B) (R : FullFloor a K B)
    (hs : R.error ≤ 0) :
    0 ≤ -R.error ∧ a.f '' support (-R.error) ⊆ NonLocus K B ∧ (LC K B → R.error = 0) := by
  obtain ⟨hpos, hlocus⟩ := finishFloorSupport h R hs
  refine ⟨hpos, hlocus, ?_⟩
  have hex := (fullCoefficients h R).1
  have hw := R.dlt.1.2.1.1
  intro hlc
  ext P
  change R.error P = 0
  by_contra hp
  obtain ⟨d, ⟨L, hL, hpush, hcoef⟩, hd⟩ := hlc.2.2 Y hw a P
  obtain ⟨L₀, _, huniq⟩ := canonicalLift a h.1 hw K h.2.1
  have heL : L = R.L :=
    (huniq _ ⟨hL, hpush⟩).trans (huniq _ ⟨R.dlt.1.2.1.2.1, R.canonical⟩).symm
  subst L
  obtain ⟨c, _, huc⟩ := pullbackCoeffUnique h.1 hw a P (K+B) h.2.2
  have hde : 1 + R.L P - d = R.D P := (huc _ hcoef).trans (huc _ (R.pull P)).symm
  have hRe : 1 + R.L P - R.error P = R.D P := by
    simp [FullFloor.error, R.floor P (hex P (Finsupp.mem_support_iff.mpr hp))]
    ring
  exact hp (le_antisymm (hs P) (by linarith))

variable {π : X.S ⟶ U.S}

private theorem numerical_smul (D G : Divisor X) (hn : NumEq π D G) (r : ℝ) (hr : 0 < r) :
    NumEq π (r • D) (r • G) := by
  rw [NumEq, ← smul_sub]
  obtain ⟨⟨n, c, A, hc, hA⟩, hn⟩ := hn
  constructor
  · refine ⟨n, fun i => r*c i, A, hc, ?_⟩
    simp_rw [hA, Finset.smul_sum, mul_smul]
  · intro C hC
    have scale (D' : Divisor X) (G' : Divisor C.T) (t : ℝ) (h : Restricts C.f D' G') :
        Restricts C.f (t • D') (t • G') := by
      obtain ⟨N, d, L, M, hd, hL, hM⟩ := h
      refine ⟨N, fun i => t*d i, L, M, hd, ?_, ?_⟩
      · simp_rw [hL, Finset.smul_sum, mul_smul]
      · simp_rw [hM, Finset.smul_sum, mul_smul]
    have hsum (G' : Divisor C.T) (t : ℝ) :
        (t • G').sum (fun _ x => x) = t * G'.sum (fun _ x => x) := by
      rw [Finsupp.sum_smul_index' (fun _ => rfl)]
      simp [Finsupp.sum, Finset.mul_sum]
    have hset :
        {d | ∃ G' : Divisor C.T, Restricts C.f (r • (D-G)) G' ∧ d = G'.sum (fun _ x => x)} =
        (r * ·) '' {d | ∃ G' : Divisor C.T, Restricts C.f (D-G) G' ∧ d = G'.sum (fun _ x => x)} := by
      ext d
      constructor
      · rintro ⟨G', hg, rfl⟩
        refine ⟨(r⁻¹ • G').sum (fun _ x => x), ⟨r⁻¹ • G', ?_, rfl⟩, ?_⟩
        · simpa [smul_smul, inv_mul_cancel₀ hr.ne'] using scale _ _ r⁻¹ hg
        · rw [hsum]
          dsimp only
          rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      · rintro ⟨d, ⟨G', hg, rfl⟩, rfl⟩
        exact ⟨r • G', scale _ _ r hg, (hsum G' r).symm⟩
    have hscale (s : Set ℝ) : sInf ((r * ·) '' s) = r * sInf s :=
      Real.sInf_smul_of_nonneg hr.le s
    rw [degree, hset, hscale, ← degree, hn C hC, mul_zero]

-- @supports eff:smooth
-- @proof eff:relation | 9129 | standard
/-- Interpolate the lower adjoint between the upper parameter and the
effective floor direction using the explicit numerical coefficients. -/
theorem floorInterpolation (D N C F : Divisor X) (α u s : ℝ)
    (ha : 0 < α) (hu : 0 ≤ u) (hs : u < s) (hn : NumEq π D N) (hc : α • N = C+F) :
    NumEq π (D+u • C) (((1+α*u)/(1+α*s)) • (D+s • C) + ((s-u)/(1+α*s)) • F) := by
  let l := (1+α*u)/(1+α*s)
  let m := (s-u)/(1+α*s)
  have hden : 0 < 1+α*s := by have := hu.trans_lt hs; positivity
  have h1 : 1-l = α*m := by dsimp [l, m]; field_simp; ring
  have h2 : u - l*s = -m := by dsimp [l, m]; field_simp; ring
  have hm : 0 < m := div_pos (sub_pos.mpr hs) hden
  have hl : 0 < 1-l := h1 ▸ mul_pos ha hm
  have heq :
      D+u • C - (l • (D+s • C) + m • F) = (1-l) • (D-N) := by
    have hc' : F = α • N-C := by rw [hc]; abel
    calc
      _ = (1-l) • D + (u - l*s + m) • C - (m*α) • N := by rw [hc']; module
      _ = _ := by rw [h2, neg_add_cancel, zero_smul, add_zero, mul_comm m α, ← h1, smul_sub]
  have ht := numerical_smul D N hn (1-l) hl
  change NumEq π (D+u • C) (l • (D+s • C) + m • F)
  simp only [NumEq, ← smul_sub] at ht ⊢
  rwa [heq]

-- @supports eff:smooth
-- @proof eff:affine | 9151 | hard
/-- On a fixed graph the difference for an entire line of divisors is
computed from the two differences for the constant and linear terms. -/
theorem affineDifference (hx : IsNormal X.S) (hf : QFactorial X)
    (φ : BirationalContraction π) (hy : QFactorial φ.Y) (D C : Divisor X)
    (E F : Divisor φ.W) (he : GraphDifference φ D E) (hf' : GraphDifference φ C F) (t : ℝ) :
    GraphDifference φ (D+t • C) (E+t • F) := by
  exact Session4.graphAffine φ D C E F he hf' t

-- @supports eff:smooth
-- @proof eff:firstZero | 9168 | standard
/-- In a finite family of affine coefficients positive at the upper end,
find the first zero when moving left, or reach the lower endpoint. -/
theorem firstZero {ι : Type u} [Fintype ι] (a b : ι → ℝ) (s t : ℝ) (h : s < t)
    (ht : ∀ i, 0 < a i + t*b i) :
    ∃ w ∈ Set.Ico s t, (∀ i, 0 ≤ a i + w*b i) ∧
      (∀ u ∈ Set.Ioc w t, ∀ i, 0 < a i + u*b i) ∧
      (w = s ∨ ∃ i, a i + w*b i = 0) := by
  classical
  let J := Finset.univ.filter fun i => 0 < b i
  let S := insert s (J.image fun i => -a i / b i)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  let w := S.max' hS
  have hwmem : w ∈ S := Finset.max'_mem S hS
  have hst : s ≤ w := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hwt : w < t := by
    rcases Finset.mem_insert.mp hwmem with hws | hi
    · linarith
    · obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hi
      have hbi := (Finset.mem_filter.mp hi).2
      rw [← hwi, div_lt_iff₀ hbi]
      linarith [ht i]
  have hleft (u : ℝ) (hu : w ≤ u) (hut : u ≤ t) (i : ι) : 0 ≤ a i + u*b i := by
    by_cases hbi : 0 < b i
    · have hrmem : -a i / b i ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩, rfl⟩)
      have hroot : -a i / b i ≤ w := Finset.le_max' S _ hrmem
      have hmul := (div_le_iff₀ hbi).mp (hroot.trans hu)
      linarith
    · have hmul := mul_le_mul_of_nonpos_right hut (le_of_not_gt hbi)
      linarith [ht i]
  refine ⟨w, ⟨hst, hwt⟩, hleft w le_rfl hwt.le, ?_, ?_⟩
  · intro u hu i
    by_cases hbi : 0 < b i
    · have hm := mul_lt_mul_of_pos_right hu.1 hbi
      linarith [hleft w le_rfl hwt.le i]
    · linarith [mul_le_mul_of_nonpos_right hu.2 (le_of_not_gt hbi), ht i]
  · rcases Finset.mem_insert.mp hwmem with hws | hi
    · exact Or.inl hws
    · obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hi
      have hbi := (Finset.mem_filter.mp hi).2
      exact Or.inr ⟨i, by rw [← hwi, div_mul_cancel₀ _ hbi.ne']; ring⟩

-- @supports eff:smooth
-- @proof eff:slope | 9176 | standard
/-- A zero hit from above has positive slope. The subtraction of an
effective pullback forces the restored prime to occur in the scaling part. -/
theorem restoredPrime (C : Divisor X) (P : Prime X) (a b s t : ℝ)
    (hb : 0 ≤ b) (hst : s < t) (hz : a + s * (C P-b) = 0)
    (hp : 0 < a + t * (C P-b)) : P ∈ C.support := by
  by_contra hP
  have hzero := Finsupp.notMem_support_iff.mp hP
  have hm := mul_le_mul_of_nonpos_right hst.le (show C P-b ≤ 0 by linarith)
  linarith

theorem avoidingSegment (D G H : Divisor X) (P : Prime X) (t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hd : Avoidable π D H P) (hg : Avoidable π G H P) :
    Avoidable π ((1-t) • D+t • G) H P := by
  intro ε hε
  obtain ⟨L, hL, ⟨r, c, A, hc, hA⟩, hLP⟩ := hd ε hε
  obtain ⟨M, hM, ⟨s, d, B, hd, hB⟩, hMP⟩ := hg ε hε
  refine ⟨(1-t) • L+t • M, add_nonneg (smul_nonneg (sub_nonneg.mpr hu) hL) (smul_nonneg ht hM),
    ?_, by simp [hLP, hMP]⟩
  refine ⟨r+s, Fin.addCases (fun i => (1-t)*c i) (fun i => t*d i),
    Fin.addCases A B, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hc j
    · simpa using hd j
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, mul_smul, ← Finset.smul_sum, ← hA, ← hB]
  module

-- @supports eff:noReturn
-- @proof eff:interval | 9252 | standard
/-- Two avoiding parameters for the same prime give avoidance everywhere
between them by convex interpolation with the same ample perturbation. -/
theorem avoidBetween [IsAlgClosed k] (hπ : ProjectiveOver π)
    (D C H : Divisor X) (P : Prime X) (s t u : ℝ) (hst : s < t) (htu : t < u)
    (hs : Avoidable π (D+s • C) H P) (hu : Avoidable π (D+u • C) H P) :
    Avoidable π (D+t • C) H P := by
  let w := (t-s)/(u-s)
  have hden : 0 < u-s := sub_pos.mpr (hst.trans htu)
  have hw : 0 ≤ w := (div_pos (sub_pos.mpr hst) hden).le
  have hw' : w ≤ 1 := (div_le_one hden).mpr (by linarith)
  have ht : (1-w)*s+w*u = t := by dsimp [w]; field_simp; ring
  have hcomb : (1-w) • (D+s • C)+w • (D+u • C) = D+t • C := by
    rw [← ht]
    module
  simpa only [hcomb] using avoidingSegment _ _ H P w hw hw' hs hu

-- @supports eff:smooth
-- @proof eff:noReturn | 9250 | hard
/-- Strict positivity of an intermediate coefficient rules out two
restorations of the same prime, even on different models. -/
theorem noSecondRestoration [IsAlgClosed k] (hπ : ProjectiveOver π)
    (hx : IsNormal X.S) (hf : QFactorial X) (φ : BirationalContraction π)
    (hy : QFactorial φ.Y) (D C H : Divisor X) (ha : Ample π H) (P : Prime X)
    (s t u : ℝ) (hst : s < t) (htu : t < u)
    (hs : Avoidable π (D+s • C) H P) (hu : Avoidable π (D+u • C) H P)
    (G : Divisor φ.W) (hg : GraphDifference φ (D+t • C) G) (he : 0 ≤ G)
    (hn : NefOn φ (D+t • C)) (E : Prime φ.W) (hp : φ.a.f E.val = P.val) :
    G E = 0 := by
  exact Session4.avoidableCoefficient hπ hx hf φ hy (D+t • C) H G hg he P E hp
    (avoidBetween hπ D C H P s t u hst htu hs hu)

-- @supports eff:smooth
-- @proof eff:finite | 9256 | routine
/-- Once repetitions are excluded there cannot be an infinite sequence
of restored primes in the fixed support of the scaling divisor. -/
theorem finiteRestorations (C : Divisor X) (P : ℕ → Prime X)
    (h : ∀ i, P i ∈ C.support) (hi : ∀ i j, i < j → P i ≠ P j) : False := by
  let f : ℕ → {Q // Q ∈ C.support} := fun i => ⟨P i, h i⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg Subtype.val hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hi i j hlt he).elim
    · exact heq
    · exact (hi j i hgt he.symm).elim
  let : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

end ExceptionalSteps

end BCHM
end
end

