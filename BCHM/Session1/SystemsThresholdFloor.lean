module

public import BCHM.Session1.SystemsOrdinary
public import BCHM.Session1.SystemsCodes
public import BCHM.Session1.SystemsMeeting
public import BCHM.ExceptionalSteps
import BCHM.Session1.SystemsFraction
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsResolution
import BCHM.Session1.SystemsShift
import BCHM.Session1.SystemsWeights
import BCHM.Session1.Linear
import BCHM.Divisors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Order.WellQuasiOrder
/-! For ordinary thresholds the rational approximation preserves the fact
that each mark is a single divisor. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.OrdinaryMarks
variable {k : Type u} [Field k] {X : Variety k} {K B : Divisor X}
    {n p l d : ℕ}

theorem rationalRows (hp : p.Prime)
    (a : ℕ → Fin n → ℝ) (ha : ∀ i j, 0 < a i j)
    (hm : ∀ j, Monotone (fun i => a i j)) (s : ℕ → ℝ) (hs : StrictMono s)
    (ht : ∀ i, Row.{u} p l (a i) (s i)) :
    ∃ (b : ℕ → Fin n → ℚ) (t : ℕ → ℚ), (∀ i j, 0 < b i j ∧ (b i j : ℝ) ≤ a i j) ∧
      (∀ j, Monotone (fun i => b i j)) ∧ (∀ i, s i ≤ t i ∧ (t i : ℝ) < s (i+1)) ∧
      ∀ i, Row.{u} p l (fun j => (b i j : ℝ)) (t i) := by
  have approx (i : ℕ) :
      ∃ b : Fin n → ℚ, (∀ j, 0 < b j ∧ (b j : ℝ) ≤ a i j) ∧
        ∀ c : Fin n → ℚ, b ≤ c → (∀ j, (c j : ℝ) ≤ a i j) →
          ∃ t : ℚ, (s i ≤ t ∧ (t : ℝ) < s (i+1)) ∧
            Row.{u} p l (fun j => (c j : ℝ)) t := by
    obtain ⟨k, _, _, _, X, K, B, R, hR, hd, h, hf, h0, ht⟩ := ht i
    let M := fun j => divisorMark (hR j)
    obtain ⟨ι, _, d, v, hv, htest⟩ := thresholdEquations hp h h0
    have hs0 := ht.1.1
    have hs1 := hs (Nat.lt_succ_self i)
    have hfail : ¬ TestSystems K B M (Fin.cons (s (i+1)) (a i)) false :=
      fun hc => hs1.not_ge (ht.2 ⟨hs0.trans hs1.le, hc⟩)
    rw [htest _ (fun j => (ha i j).le) _ (hs0.trans hs1.le)] at hfail
    obtain ⟨r, hr⟩ := not_forall.mp hfail
    have hlt := lt_of_not_ge hr
    obtain ⟨b, hb, happrox⟩ := lowerApproximation (a i) (ha i)
      (fun j => (v r j.succ : ℝ)) (fun j => Rat.cast_nonneg.mpr (hv r _))
      ((d r : ℝ) - s (i+1) * v r 0) (by linarith)
    refine ⟨b, hb, fun c hc hca => ?_⟩
    let w := fun j => (c j : ℝ)
    have hw (j) : 0 ≤ w j := Rat.cast_nonneg.mpr ((hb j).1.le.trans (hc j))
    have hw' (x : ℝ) : (Fin.cons x w : Fin (n+1) → ℝ) ≤ Fin.cons x (a i) := by
      intro j
      cases j using Fin.cases
      · simp
      · rename_i j
        simpa [w] using hca j
    have hith := (htest w hw _ hs0).mp (ht.1.2.decrease h.1.1.1 (hw' _))
    obtain ⟨t, hst, hts, ht'⟩ := rationalEndpoint d v hv c _ hs0 hith (s (i+1))
      ⟨r, by linarith [happrox c hc]⟩
    refine ⟨t, ⟨hst, hts⟩, k, inferInstance, inferInstance, inferInstance, X, K, B, R, hR,
      hd, h, hf, h0.decrease h.1.1.1 (hw' 0), ?_⟩
    exact ⟨⟨ht'.1.1, (htest w hw _ ht'.1.1).mpr ht'.1.2⟩, fun x hx =>
      ht'.2 ⟨hx.1, (htest w hw _ hx.1).mp hx.2⟩⟩
  choose b hb happrox using approx
  let I := fun i => Finset.range (i+1)
  have hmem (i) : i ∈ I i := Finset.mem_range.mpr (Nat.lt_succ_self i)
  let c := fun i j => (I i).sup' ⟨i, hmem i⟩ fun l => b l j
  have hbc (i) : b i ≤ c i := fun j => Finset.le_sup' (fun l => b l j) (hmem i)
  have hca (i j) : (c i j : ℝ) ≤ a i j := by
    obtain ⟨l, hl, he⟩ := Finset.exists_mem_eq_sup' (s := I i) ⟨i, hmem i⟩ fun l => b l j
    rw [show c i j = b l j from he]
    exact (hb l j).2.trans (hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
  choose t ht hth using fun i => happrox i _ (hbc i) (hca i)
  refine ⟨c, t, fun i j => ⟨(hb i j).1.trans_le (hbc i j), hca i j⟩, ?_, ht, hth⟩
  intro j i l hil
  apply Finset.sup'_le
  intro r hr
  exact Finset.le_sup' (fun x => b x j)
    (Finset.range_mono (Nat.succ_le_succ hil) hr)

/-- The marked horizontal coefficient obtained by adjunction on a floor. -/
def MarkedFloor (C D : Divisor X) : Prop :=
    ∃ (Y T Z : Variety k) (π : T.S ⟶ Z.S) (J Θ : Divisor T) (Q : Prime T)
      (B : Divisor Y) (F : Prime Y) (P : Prime X),
      topologicalKrullDim X.S = topologicalKrullDim T.S + 1 ∧ Contraction π ∧
      LC J Θ ∧ QRel π (J+Θ) 0 ∧ Horizontal π Q ∧
      (∀ R ∈ B.support, B R = 1 ∨ ∃ P : Prime X, B R = C P) ∧
      F ∈ B.support ∧ B F = C P ∧ D P ≠ 0 ∧
      ∀ R : Prime T, ∃ (m : ℕ) (l : Prime Y → ℕ), 0 < m ∧ (R = Q → 0 < l F) ∧
        Θ R = 1 - (1 - ∑ A ∈ B.support, (l A : ℝ) * B A) / m

/-- The geometric obstruction in dimension equal to the characteristic.
The lc pair is rational and has no unit component on the source. The
specified effective rational Cartier mark makes the pair klt upon removal. -/
def FloorFailure (p : ℕ) : Prop :=
  ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
    (X : Variety k) (K C D : Divisor X),
    topologicalKrullDim X.S = p ∧ LC K C ∧ RationalDiv C ∧ QCartier (K+C) ∧
    (∀ P, C P < 1) ∧ 0 ≤ D ∧ QCartier D ∧ KltPair K (C-D) ∧
    (∃ (W : Variety k) (_ : IsNormal W.S) (a : Modification W X)
      (E : Prime W), LogDiscrepancy a K C E 0) ∧ ¬ MarkedFloor C D

/-- In the remaining dimension an obstruction to threshold ACC would
require failure of crepant dlt modification itself. In fact every
rationally factorial dlt model with full exceptional floor would have
a strictly positive discrepancy on some exceptional component.
Negativity then rules out nefness on every such model. -/
theorem FloorFailure.noCrepantModel (hp : p.Prime) (h : FloorFailure.{u} p) :
    ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
      (X : Variety k) (K C D : Divisor X),
      topologicalKrullDim X.S = p ∧ LC K C ∧ RationalDiv C ∧ QCartier (K+C) ∧
      (∀ P, C P < 1) ∧ 0 ≤ D ∧ QCartier D ∧ KltPair K (C-D) ∧
      (∃ (W : Variety k) (_ : IsNormal W.S) (a : Modification W X)
        (E : Prime W), LogDiscrepancy a K C E 0) ∧
      ∀ (Y : Variety k) (a : Modification Y X) (R : ExceptionalSteps.FullFloor a K C),
        ¬ Nef a.f (R.L+R.G) ∧ ∃ E, Exceptional a E ∧ 0 < R.error E := by
  obtain ⟨k,hk,ha,hp',X,K,C,D,hd,hc,hr,hq,hlt,hD,hQD,hklt,hw,hn⟩ := h
  refine ⟨k,hk,ha,hp',X,K,C,D,hd,hc,hr,hq,hlt,hD,hQD,hklt,hw,?_⟩
  obtain ⟨W,hW,b,E,he⟩ := hw
  intro Y a R
  have hs (P : Prime X) (h : D P ≠ 0) : C P ≠ 0 := by
    have hle : D P ≤ C P := sub_nonneg.mp (show 0 ≤ C P - D P from hklt.2.1 P)
    exact ((lt_of_le_of_ne (hD P) (Ne.symm h)).trans_le hle).ne'
  have herr := ExceptionalSteps.fullErrorNonnegativeOfLC hc.2.1 hc R
  suffices hpos : ∃ E, Exceptional a E ∧ 0 < R.error E by
    refine ⟨?_,hpos⟩
    obtain ⟨Q,_,hQ⟩ := hpos
    exact fun hnef => hQ.not_ge (ExceptionalSteps.nefSign hc.2.1 R hnef Q)
  by_contra! hn'
  have hz : R.L+R.G = R.D := by
    apply sub_eq_zero.mp
    refine le_antisymm (fun Q => ?_) herr
    by_cases h : Q ∈ R.error.support
    · exact hn' Q ((ExceptionalSteps.fullCoefficients hc.2.1 R).1 Q h)
    exact (Finsupp.notMem_support_iff.mp h).le
  apply hn
  exact Meeting.lowerOfExtraction hp (.inr ⟨hD,hQD⟩) hc hklt hs hlt hq hW b E he
    R.fac R.dlt R.canonical R.boundary R.floor (by rw [hz]; exact R.pull)

private theorem coeffOfOrder {W : Variety k} {a : Modification W X} {E : Prime W}
    {D : Divisor X} {z : ℝ} (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hd : 0 ≤ D ∧ QCartier D) (h : MarkOrder a E (divisorMark hd) z) :
    PullbackCoeff a D E z := by
  obtain ⟨t,ht⟩ := (pullbackCoeffUnique hx hw a E D (qCartierReal hd.2)).exists
  rw [h.unique hx hw (divisorOrder hx hw hd ht)]
  exact ht

theorem kltOfTest [IsAlgClosed k] (h : RationalPair K B) {D : Fin n → Divisor X}
    (hD : ∀ i, 0 ≤ D i ∧ QCartier (D i)) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ht : TestSystems K B (fun i => divisorMark (hD i)) w true) :
    KltPair K (B + ∑ i, w i • D i) := by
  have hx := h.1.1.1
  refine ⟨⟨hx,h.1.1.2.1,?_⟩,add_nonneg h.1.2.1 (Finset.sum_nonneg fun i _ =>
    smul_nonneg (hw i) (hD i).1),fun W hw a => ?_⟩
  · rw [← add_assoc]
    exact Session1.realAdd h.1.1.2.2 (Session1.realSum _ _ fun i =>
      Session1.realSmul (qCartierReal (hD i).2) _)
  obtain ⟨L,⟨hL,hl⟩,hu⟩ := canonicalLift a hx hw K h.1.1.2.1
  refine ⟨L,hL,hl,fun E => ?_⟩
  obtain ⟨d,v,hd,hv,hle⟩ := ht W hw a E
  obtain ⟨L',hL',hl',hdisc⟩ := discSub hd
    (coeffSum Finset.univ fun i => coeffSmul (coeffOfOrder hx hw (hD i) (hv i)) (w i))
  obtain rfl := hu L' ⟨hL',hl'⟩
  exact ⟨_,hdisc,sub_lt_self _ (sub_pos.mpr hle)⟩

private theorem place [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K B) {R : Fin (n+1) → Divisor X}
    (hR : ∀ i, 0 ≤ R i ∧ QCartier (R i)) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (h0 : TestSystems K B (fun i => divisorMark (hR i)) (Fin.cons 0 w) true)
    (ht : IsGreatest {s : ℝ | 0 ≤ s ∧ TestSystems K B (fun i => divisorMark (hR i))
      (Fin.cons s w) false} t) :
    ∃ (W : Variety k) (_ : IsNormal W.S) (a : Modification W X)
      (E : Prime W), LogDiscrepancy a K (B+∑ i, (Fin.cons t w : Fin (n+1) → ℝ) i • R i) E 0 := by
  obtain ⟨W,hW,a,E,q,v,hq,hv,_,_,he⟩ := thresholdWitness hp h hw ht h0
  have hh := discSub hq (coeffSum Finset.univ fun i => coeffSmul
    (coeffOfOrder h.1.1.1 hW (hR i) (hv i)) ((Fin.cons t w : Fin (n+1) → ℝ) i))
  exact ⟨W,hW,a,E,by rwa [he,sub_self] at hh⟩

set_option maxHeartbeats 1600000 in
theorem rowCode (hp : p.Prime) (hd : p = d+1)
    (hn : ¬ FloorFailure.{u} p) {w : ℕ → Fin (n+1) → ℚ} (hi : DCC (codes w))
    (j : ℕ) (hw : ∀ i, 0 < w j i)
    (h : Row.{u} p p (fun i => (w j i.succ : ℝ)) (w j 0))
    {J : Set ℚ} (h1 : 1 ∈ J)
    (hJ : {q | HorizontalValue.{u} p d (Marked.BranchCodes (codes w)) q} ⊆ J) :
    ∃ (r : ℕ) (m : Fin (n+1) → ℕ), 0 < r ∧ 0 < m 0 ∧ rowTotal (w j) m ≤ 1 ∧
      Marked.Reduces (codes w) J (code (w j) r m) := by
  obtain ⟨k,hk,ha,hp',X,K,B,R,hR,hx,h,hf,h0,ht⟩ := h
  let b := fun i : Fin n => (w j i.succ : ℝ)
  let c := fun i => (w j i : ℝ)
  let C := B + ∑ i, c i • R i
  let D := c 0 • R 0
  have hb (i) : 0 ≤ b i := Rat.cast_nonneg.mpr (hw _).le
  have he : (Fin.cons (c 0) b : Fin (n+1) → ℝ) = c := by
    funext i
    cases i using Fin.cases <;> simp [c,b]
  have hc : LC K C := by
    apply (lcDivisorTest h hR (w := c) (fun i => Rat.cast_nonneg.mpr (hw _).le)).mpr
    exact he ▸ ht.1.2
  have hklt : KltPair K (C-D) := by
    have he' : C-D = B + ∑ i, (Fin.cons 0 b : Fin (n+1) → ℝ) i • R i := by
      simp only [C,D,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,b,c,zero_smul]
      abel
    rw [he']
    refine kltOfTest h hR ?_ h0
    intro i
    cases i using Fin.cases
    · simp
    · rename_i i
      simpa using hb i
  have hD : 0 ≤ D := smul_nonneg (Rat.cast_nonneg.mpr (hw _).le) (hR _).1
  obtain ⟨hI,hcode⟩ := lcCodes (w := w) j hw (kltSubLC h.1) h.2.1
    (fun i => ⟨(hR i).2,(hR i).1⟩) hf hc
  have active (P : Prime X) (hP : D P ≠ 0) : 0 < R 0 P := by
    refine lt_of_le_of_ne ((hR 0).1 P) (fun h => hP ?_)
    simp [D,show R 0 P = 0 from h.symm]
  by_cases hlt : ∀ P, C P < 1
  case neg =>
    push Not at hlt
    obtain ⟨P,hP⟩ := hlt
    have hDP : D P ≠ 0 := by
      intro h'
      have h := kltBelowOne _ _ hklt P
      rw [Finsupp.sub_apply,h',sub_zero] at h
      exact h.not_ge hP
    obtain ⟨r,m,hr,hm,hle,heq⟩ := hcode P (active P hDP)
    have hu : code (w j) r m = 1 := Rat.cast_injective (α := ℝ)
      (heq.symm.trans ((le_antisymm (hc.2.bound P) hP).trans Rat.cast_one.symm))
    exact ⟨r,m,hr,hm,hle,Or.inl (hu.symm ▸ h1)⟩
  have hrat : RationalDiv C := by
    intro P
    by_cases hP : C P = 0
    · exact ⟨0,by simpa⟩
    obtain ⟨q,_,he⟩ := hI P hP
    exact ⟨q,he⟩
  have hq : QCartier (K+C) := by
    unfold C
    rw [← add_assoc]
    exact Branch.addQ h.2.2 (rationalCartierSum fun i =>
      rationalCartierScale (hR i).2 (w j i))
  have hplace := place hp h hR hb h0 ht
  rw [show (w j 0 : ℝ) = c 0 from rfl,he] at hplace
  have hfloor : MarkedFloor C D := by
    by_contra h'
    exact hn ⟨k,hk,ha,hp',X,K,C,D,hx,hc,hrat,hq,hlt,hD,
      rationalCartierScale (hR 0).2 (w j 0),hklt,hplace,h'⟩
  obtain ⟨Y,T,Z,π,L,Θ,Q,G,F,P,hdim,hπ,hl,ht',hh,hG,hF,heF,hDP,hb⟩ := hfloor
  obtain ⟨r,m,hr,hm,hle,heq⟩ := hcode P (active P hDP)
  have hpos : 0 < code (w j) r m := by
    have h1 : 0 < D P := lt_of_le_of_ne (hD P) (Ne.symm hDP)
    have h2 : D P ≤ C P := sub_nonneg.mp (show 0 ≤ C P-D P from hklt.2.1 P)
    exact Rat.cast_pos.mp (heq ▸ h1.trans_le h2 : (0 : ℝ) < (code (w j) r m : ℝ))
  have hI' : Coefficients G (codes w) := by
    intro R hR
    rcases hG R (Finsupp.mem_support_iff.mpr hR) with h | ⟨P,he⟩
    · exact ⟨1,Or.inl rfl,by simpa⟩
    obtain ⟨q,hq,hq'⟩ := hI P (he ▸ hR)
    exact ⟨q,hq,he.trans hq'⟩
  refine ⟨r,m,hr,hm,hle,Marked.branchCode hJ hi hpos
    (Marked.cutDimension (by rw [hx,hd]) hdim) hπ hl ht' hh hI' hF (heF.trans heq) ?_ ?_⟩
  · intro R
    obtain ⟨u,l,hu,_,he⟩ := hb R
    exact Or.inr ⟨u,l,hu,he⟩
  obtain ⟨u,l,hu,hmark,he⟩ := hb Q
  exact ⟨u,l,hu,hmark rfl,he⟩

/-- An increasing sequence in the boundary dimension would give a rational
lc pair without a marked floor. The dimension drop in the horizontal
coefficient input is exactly one. -/
theorem obstruction (hp : p.Prime) (hd : p = d+1)
    (hfin : ∀ I : Set ℚ, DCC I → Set.Finite {v | HorizontalValue.{u} p d I v})
    {a : ℕ → Fin n → ℝ} (ha : ∀ i j, 0 < a i j)
    (hm : ∀ j, Monotone (fun i => a i j)) {s : ℕ → ℝ} (hs : StrictMono s)
    (ht : ∀ i, Row.{u} p p (a i) (s i)) :
    FloorFailure.{u} p := by
  by_contra hn
  obtain ⟨b,t,hb,hb',hbe,h⟩ := rationalRows hp a ha hm s hs ht
  have hs' : StrictMono t := strictMono_nat_of_lt_succ (fun i => Rat.cast_lt.mp
    ((hbe i).2.trans_le (hbe (i+1)).1))
  have ht₀ : 0 ≤ t 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,h₀⟩ := h 0
    exact Rat.cast_nonneg.mp h₀.1.1
  let w : ℕ → Fin (n+1) → ℚ := fun i => Fin.cons (t (i+1)) (b (i+1))
  have hw (i j) : 0 < w i j := by
    cases j using Fin.cases
    · simpa [w] using ht₀.trans_lt (hs' (Nat.zero_lt_succ i))
    · rename_i j
      simpa [w] using (hb (i+1) j).1
  have hmono : Monotone w := by
    intro i j hij u
    cases u using Fin.cases
    · simpa [w] using hs'.monotone (Nat.succ_le_succ hij)
    · rename_i u
      simpa [w] using hb' u (Nat.succ_le_succ hij)
  have hstrict : StrictMono fun i => w i 0 := by
    intro i j hij
    simpa [w] using hs' (Nat.succ_lt_succ hij)
  have hI := codesDCC (fun i j => (hw i j).le) hmono
  let J := insert (1 : ℚ) {q | HorizontalValue.{u} p d (Marked.BranchCodes (codes w)) q}
  have hJ : J.Finite := (hfin _ (Marked.branchDCC hI)).insert _
  have hrow (i) : Row.{u} p p (fun j => (w i j.succ : ℝ)) (w i 0) := by
    simpa [w] using h (i+1)
  choose r m hr hm' hle hred using fun i =>
    rowCode hp hd hn hI i (hw i) (hrow i) (J := J) (Or.inl rfl) (fun _ h => Or.inr h)
  obtain ⟨g,hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq fun i => (r i,m i)
  refine Marked.noIncreasing hI hJ (v := fun i => code (w (g i)) (r (g i)) (m (g i))) ?_
    (fun i => hred (g i))
  intro i j hij
  obtain ⟨hr',hm''⟩ := hg i j hij.le
  have hi := g.strictMono hij
  have hlt : rowTotal (w (g i)) (m (g i)) < rowTotal (w (g j)) (m (g j)) := by
    refine Finset.sum_lt_sum (fun z _ => mul_le_mul (hmono hi.le z)
      (Nat.cast_le.mpr (hm'' z)) (Nat.cast_nonneg _) (hw _ _).le) ⟨0,Finset.mem_univ _,?_⟩
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hstrict hi) (Nat.cast_pos.mpr (hm' _)))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm'' _)) (hw _ _).le)
  have hr₀ : 0 < (r (g i) : ℚ) := Nat.cast_pos.mpr (hr _)
  have hdiv := (div_le_div_of_nonneg_left (sub_nonneg.mpr (hle (g j)))
    hr₀ (Nat.cast_le.mpr hr')).trans_lt (div_lt_div_of_pos_right (sub_lt_sub_left hlt 1) hr₀)
  exact sub_lt_sub_left hdiv 1
end BCHM.Bounded.OrdinaryMarks
end
