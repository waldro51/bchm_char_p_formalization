module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsModification
public import BCHM.Session1.SystemsACC
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsShift
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IsLUB
import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.Data.Finset.MulAntidiagonal
import Mathlib.Data.Nat.Nth

/-! The local gap uses only the horizontal coefficient theorem in dimension
strictly smaller than that of a counterexample. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Gap
variable {k : Type u} [Field k] {X : Variety k} {K B : Divisor X}
  {p d : ℕ} {I J : Set ℚ}

theorem qWeil (hf : QFactorial X) (h : RationalDiv B) : QCartier B := by
  choose w hw using h
  obtain ⟨m,hm,t,ht⟩ := finiteDenominator (fun P : B.support => w P.val)
  have hint : IntegralDiv (m • B) := by
    intro P
    rw [Finsupp.nsmul_apply,nsmul_eq_mul]
    by_cases hp : P ∈ B.support
    · refine ⟨t ⟨P,hp⟩,?_⟩
      rw [hw]
      exact_mod_cast ht ⟨P,hp⟩
    exact ⟨0,by simp [Finsupp.notMem_support_iff.mp hp]⟩
  obtain ⟨n,hn,hc⟩ := hf _ hint
  exact ⟨n*m,Nat.mul_pos hn hm,by rw [mul_smul]; exact hc⟩

private theorem fromCoeffs (hi : DCC I) (h : Coefficients B I) :
    IsBoundary B ∧ RationalDiv B := by
  have e (P : Prime X) : ∃ q : ℚ, q ∈ Set.Icc 0 1 ∧ B P = q := by
    by_cases he : B P = 0
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa⟩
    obtain ⟨q,hq,hq'⟩ := h P he
    exact ⟨q,hi.1 hq,hq'⟩
  choose q hq hq' using e
  exact ⟨⟨fun P => by rw [hq']; exact Rat.cast_nonneg.mpr (hq P).1,
    fun P => by rw [hq']; exact_mod_cast (hq P).2⟩,fun P => ⟨_,hq' P⟩⟩

private theorem endpoint [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (h : RationalPair K 0) (hB : 0 ≤ B ∧ QCartier B)
    {s : ℝ} (hs : 0 < s) (hlc : LC K (s • B)) (hn : ¬LC K B) :
    ∃ (t : ℚ) (W : Variety k) (_ : IsNormal W.S) (a : Modification W X) (E : Prime W),
      s ≤ t ∧ (t : ℝ) < 1 ∧ LC K ((t : ℝ) • B) ∧ LogDiscrepancy a K ((t : ℝ) • B) E 0 := by
  let D : Fin (0+1) → Divisor X := fun _ => B
  have hD : ∀ i, 0 ≤ D i ∧ QCartier (D i) := fun _ => hB
  let M := fun i => divisorMark (hD i)
  let w : Fin 0 → ℝ := 0
  have hw : ∀ i, 0 ≤ w i := fun i => Fin.elim0 i
  have h0 : TestSystems K 0 M (Fin.cons 0 w) true := by
    intro W hW a E
    obtain ⟨δ,hδ,hδ'⟩ := discPositive h.1 hW a E
    obtain ⟨u,hu,_⟩ := pullbackCoeffUnique h.1.1.1 hW a E B (qCartierReal hB.2)
    exact ⟨δ, fun _ => u,hδ',fun i => divisorOrder h.1.1.1 hW hB hu,
      by simpa [Fin.sum_univ_succ] using hδ⟩
  have he (x : ℝ) (hx : 0 ≤ x) :
      LC K (x • B) ↔ TestSystems K 0 M (Fin.cons x w) false := by
    have hxx : ∀ i, 0 ≤ (Fin.cons x w : Fin (0+1) → ℝ) i := by
      intro i
      cases i using Fin.cases
      · simpa
      · rename_i i; exact Fin.elim0 i
    simpa [D,M,Fin.sum_univ_succ] using lcDivisorTest h hD hxx
  obtain ⟨ι,hι,d,v,hv,heq⟩ := thresholdEquations hp h h0
  have hne : ¬ ∀ i, 1 * (v i 0 : ℝ) + ∑ j, w j * v i j.succ ≤ d i :=
    fun hh => hn (by simpa using (he 1 zero_le_one).mpr ((heq w hw 1 zero_le_one).mpr hh))
  push Not at hne
  obtain ⟨t,ht,ht',hh⟩ := rationalEndpoint d v hv (0 : Fin 0 → ℚ) s hs.le
    (by simpa [w] using (heq w hw s hs.le).mp ((he s hs.le).mp hlc)) 1 (by simpa using hne)
  have hg : IsGreatest {x : ℝ | 0 ≤ x ∧ TestSystems K 0 M (Fin.cons x w) false} (t : ℝ) :=
    ⟨⟨hh.1.1,(heq w hw _ hh.1.1).mpr (by simpa using hh.1.2)⟩,
      fun x hx => hh.2 ⟨hx.1,by simpa using (heq w hw x hx.1).mp hx.2⟩⟩
  obtain ⟨W,hW,a,E,q,z,hq,hz,_,_,he'⟩ := thresholdWitness hp h hw hg h0
  refine ⟨t,W,hW,a,E,ht,ht',(he _ hh.1.1).mpr hg.1.2,?_⟩
  obtain ⟨u,hu,_⟩ := pullbackCoeffUnique h.1.1.1 hW a E B (qCartierReal hB.2)
  have hez := (hz 0).unique h.1.1.1 hW (divisorOrder h.1.1.1 hW hB hu)
  simp [Fin.sum_univ_succ,hez] at he'
  simpa [he'] using discSub hq (coeffSmul hu (t : ℝ))


def scaled (I : Set ℚ) (t : ℕ → ℚ) : Set ℚ :=
  insert 1 {u | ∃ i, ∃ x ∈ I, u = t i * x}

private theorem pwo (hi : DCC I) : I.IsPWO :=
  Set.isPWO_iff_isWF.mpr (Set.isWF_iff_no_descending_seq.mpr
    fun f hf hm => hi.2 f hm hf)

theorem scaledDCC (hi : DCC I) {t : ℕ → ℚ} (ht : StrictMono t)
    (ht' : ∀ i, 0 < t i ∧ t i < 1) : DCC (scaled I t) := by
  have hfull : scaled I t ⊆ Set.Icc 0 1 := by
    rintro q (rfl | ⟨i,x,hx,rfl⟩)
    · exact ⟨zero_le_one, le_rfl⟩
    exact ⟨mul_nonneg (ht' i).1.le (hi.1 hx).1,
      mul_le_one₀ (ht' i).2.le (hi.1 hx).1 (hi.1 hx).2⟩
  refine ⟨hfull,fun a ha hs => ?_⟩
  have hex (i : ℕ) : ∃ j, ∃ y ∈ I, a (i+1) = t j * y := by
    rcases ha (i+1) with he | h
    · exact False.elim ((lt_of_lt_of_le (hs (Nat.lt_succ_self i)) (hfull (ha i)).2).ne he)
    exact h
  choose j y hmem he using hex
  obtain ⟨g,hg⟩ := (pwo hi).exists_monotone_subseq (f := y) hmem
  obtain ⟨r,s,hrs,hjs⟩ := wellQuasiOrdered_le (j ∘ g)
  have hlt := hs (Nat.succ_lt_succ (g.strictMono hrs))
  rw [he,he] at hlt
  exact hlt.not_ge (mul_le_mul (ht.monotone hjs) (hg hrs.le)
    (hi.1 (hmem _)).1 (ht' _).1.le)

private theorem closureSum {x : ℚ} (h : x ∈ AddSubmonoid.closure I) :
    ∃ (n : ℕ) (b : Fin n → ℚ), (∀ i, b i ∈ I) ∧ ∑ i, b i = x := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨1,fun _ => x,fun _ => hx,by simp⟩
  | zero => exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨m,a,ha,rfl⟩ := ix
    obtain ⟨n,b,hb,rfl⟩ := iy
    refine ⟨m+n,Fin.append a b,?_,by simp [Fin.sum_univ_add]⟩
    intro i
    cases i using Fin.addCases
    · simpa using ha _
    · simpa using hb _

def total {Y : Variety k} (B : Divisor Y) (c : Prime Y → ℚ) (l : Prime Y → ℕ) : ℚ :=
  ∑ R ∈ B.support, (l R : ℚ) * c R

theorem totalMem {Y : Variety k} {B : Divisor Y} {c : Prime Y → ℚ}
    (hc : ∀ R ∈ B.support, c R ∈ J) (l : Prime Y → ℕ) :
    total B c l ∈ AddSubmonoid.closure J :=
  (AddSubmonoid.closure J).sum_mem fun R hR => by
    rw [← nsmul_eq_mul]
    exact (AddSubmonoid.closure J).nsmul_mem (AddSubmonoid.subset_closure (hc _ hR)) _

theorem totalRest {Y : Variety k} {B : Divisor Y} {c : Prime Y → ℚ}
    (hc : ∀ R ∈ B.support, c R ∈ J) (l : Prime Y → ℕ) {F : Prime Y}
    (hF : F ∈ B.support) (hl : 0 < l F) :
    total B c l - c F ∈ AddSubmonoid.closure J := by
  have hm (R : Prime Y) (hR : R ∈ B.support) (n : ℕ) : (n : ℚ) * c R ∈ AddSubmonoid.closure J := by
    rw [← nsmul_eq_mul]
    exact (AddSubmonoid.closure J).nsmul_mem (AddSubmonoid.subset_closure (hc _ hR)) _
  rw [total,← Finset.add_sum_erase _ _ hF,add_sub_right_comm,
    show (l F : ℚ) * c F - c F = ((l F-1 : ℕ) : ℚ)*c F by
      rw [Nat.cast_sub hl,Nat.cast_one]; ring]
  exact (AddSubmonoid.closure J).add_mem (hm F hF _) ((AddSubmonoid.closure J).sum_mem
    fun R hR => hm R (Finset.mem_of_mem_erase hR) _)

private def detects (p d : ℕ) (I J : Set ℚ) (t : ℚ) : Prop :=
  0 < d ∧ ∃ (m : ℕ) (x u : ℚ), 0 < m ∧ x ∈ I ∧ 0 < x ∧ u ∈ AddSubmonoid.closure J ∧
    t*x + u ≤ 1 ∧ HorizontalValue.{u} p (d-1) (differentCoefficients J)
      (1 - (1-(t*x + u)) / m)

private theorem contradiction (hi : DCC I) (hj : DCC J)
    (hf : Set.Finite {q | HorizontalValue.{u} p (d-1) (differentCoefficients J) q})
    {t : ℕ → ℚ} (ht : StrictMono t) (ht0 : ∀ i, 0 < t i)
    (h : ∀ i, detects.{u} p d I J (t i)) : False := by
  choose m x z hm hx hx' hz hle hh using fun i => (h i).2
  have hp := (pwo hj).addSubmonoid_closure (fun _ hx => (hj.1 hx).1)
  obtain ⟨f,hf'⟩ := (pwo hi).exists_monotone_subseq (f := x) hx
  obtain ⟨g,hg⟩ := hp.exists_monotone_subseq (f := z ∘ f) (fun i => hz (f i))
  obtain ⟨r,hr⟩ := wellQuasiOrdered_le.exists_monotone_subseq (m ∘ f ∘ g)
  let a := fun i => f (g (r i))
  have ha : StrictMono a := f.strictMono.comp (g.strictMono.comp r.strictMono)
  obtain ⟨i,j,hij,he⟩ := hf.exists_lt_map_eq_of_forall_mem
    (f := fun i => 1 - (1 - (t (a i) * x (a i) + z (a i))) / m (a i)) (fun i => hh (a i))
  have hlt : t (a i) * x (a i) + z (a i) < t (a j) * x (a j) + z (a j) :=
    add_lt_add_of_lt_of_le ((mul_lt_mul_of_pos_right (ht (ha hij)) (hx' (a i))).trans_le
      (mul_le_mul_of_nonneg_left (hf' (g.monotone (r.monotone hij.le))) (ht0 (a j)).le))
      (hg (r.monotone hij.le))
  have hm0 : 0 < (m (a i) : ℚ) := Nat.cast_pos.mpr (hm _)
  have hdiv := (div_le_div_of_nonneg_left (sub_nonneg.mpr (hle (a j)))
    hm0 (Nat.cast_le.mpr (show m (a i) ≤ m (a j) from hr _ _ hij.le))).trans_lt
      (div_lt_div_of_pos_right (sub_lt_sub_left hlt 1) hm0)
  exact (sub_lt_sub_left hdiv 1).ne he


set_option maxHeartbeats 1200000 in
private theorem thresholdDetection [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d) (hi : DCC I)
    (hd : topologicalKrullDim X.S ≤ d) (hf : QFactorial X) (hk : KltPair K 0)
    (hb : Coefficients B I) {t : ℚ} (ht : 0 < t) (ht' : t < 1)
    (hc : LC K ((t : ℝ) • B)) {W : Variety k} (hw : IsNormal W.S)
    (a : Modification W X) (E : Prime W) (he : LogDiscrepancy a K ((t : ℝ) • B) E 0)
    (hj : DCC J) (h1 : 1 ∈ J) (hJ : ∀ x ∈ I, t*x ∈ J) : detects.{u} p d I J t := by
  let C := (t : ℝ) • B
  have hdim : InRange p X := ⟨(max_lt_iff.mp hr).1, hd.trans_lt
    (by exact_mod_cast (max_lt_iff.mp hr).2)⟩
  obtain ⟨hB,hB'⟩ := fromCoeffs hi hb
  have hlt (P : Prime X) : C P < 1 := by
    have ht0 : (0 : ℝ) < t := Rat.cast_pos.mpr ht
    have ht1 : (t : ℝ) < 1 := by exact_mod_cast ht'
    rw [show C P = (t : ℝ) * B P from rfl]
    exact (mul_le_of_le_one_right ht0.le (hB.2 P)).trans_lt ht1
  have hrC : RationalDiv C := rationalOfQCartier (rationalCartierScale (qWeil hf hB') t)
  have hq : QCartier (K+C) := by
    apply qWeil hf
    intro P
    obtain ⟨n,hn⟩ := integralCanonical hk.1.2.1 P
    obtain ⟨r,hr'⟩ := hrC P
    exact ⟨n+r,by simp [hn,hr']⟩
  obtain ⟨Y,T,Z,π,L,Θ,Q,G,F,P,hd',hπ,hL,hqrel,hhor,hg,hF,hFP,hP,hmark⟩ :=
    Meeting.lower hp hdim pr hd hf hc (D := C) (by simpa [C] using hk)
      (fun _ => id) hlt hrC hq hw a E he
  obtain ⟨e,hT⟩ := Session4.dimensionNatural T
  rw [hd',hT,← Nat.cast_succ] at hd
  have hde : e+1 ≤ d := by exact_mod_cast hd
  have hde' : topologicalKrullDim T.S ≤ ↑(d-1 : ℕ) := by
    rw [hT]
    exact_mod_cast (show e ≤ d-1 by omega)
  have hex (R : Prime Y) : ∃ c : ℚ, R ∈ G.support → c ∈ J ∧ G R = c := by
    by_cases hR : R ∈ G.support
    · rcases hg R hR with h | ⟨A,hA⟩
      · exact ⟨1,fun _ => ⟨h1,by simpa⟩⟩
      have hn : B A ≠ 0 := fun hn => Finsupp.mem_support_iff.mp hR
        (by simp [hA,hn])
      obtain ⟨x,hx,hx'⟩ := hb A hn
      exact ⟨t*x,fun _ => ⟨hJ x hx,by simp [hA,hx']⟩⟩
    exact ⟨0,fun h => (hR h).elim⟩
  choose c hc' using hex
  have hmem := fun R hR => (hc' R hR).1
  have decomp (R : Prime T) :
      ∃ (m : ℕ) (l : Prime Y → ℕ), 0 < m ∧ (R = Q → 0 < l F) ∧
        total G c l ≤ 1 ∧ Θ R = ((1 - (1-total G c l) / m : ℚ) : ℝ) := by
    obtain ⟨m,l,hm,hl,he⟩ := hmark R
    have eq : (total G c l : ℝ) = ∑ A ∈ G.support, (l A : ℝ)*G A := by
      simp only [total,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]
      exact Finset.sum_congr rfl fun i hi => by rw [(hc' i hi).2]
    rw [← eq] at he
    refine ⟨m,l,hm,hl,?_,by simpa using he⟩
    have hne : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hu := hL.2.bound R
    rw [he] at hu
    have ht := (le_div_iff₀ hne).mp (show 0 ≤ (1 - (total G c l : ℝ))/m by linarith)
    rw [zero_mul] at ht
    exact_mod_cast sub_nonneg.mp ht
  have hdiff (R : Prime T) : ∃ q ∈ differentCoefficients J, Θ R = (q : ℝ) := by
    obtain ⟨m,l,hm,_,ht,he⟩ := decomp R
    obtain ⟨n,b,hb',hb''⟩ := closureSum (totalMem hmem l)
    exact ⟨_,Or.inr ⟨m,n,b,hm,hb',by rwa [hb''],by rw [hb'']⟩,he⟩
  obtain ⟨m,l,hm,hl,hu,hval⟩ := decomp Q
  obtain ⟨x,hx,hx'⟩ := hb P (fun hn => hP (by simp [C,hn]))
  have hpos : 0 < x := Rat.cast_pos.mp (by
    rw [← hx']
    exact lt_of_le_of_ne (hB.1 P) (fun hn => hP (by simp [C,← hn])))
  have hcx : c F = t*x := Rat.cast_injective (α := ℝ) (by
    rw [← (hc' _ hF).2,hFP]
    simp [C,hx'])
  refine ⟨by omega,m,x,total G c l - c F,hm,hx,hpos,totalRest hmem l hF (hl rfl),?_,?_⟩
  · rwa [← hcx,add_sub_cancel]
  rw [← hcx,add_sub_cancel]
  refine ⟨k,inferInstance,inferInstance,inferInstance,T,Z,π,L,Θ,Q,hde',hπ,
    ⟨fun R => ?_,hL,hqrel⟩,fun R _ => hdiff R,hhor,?_,hval⟩
  · obtain ⟨q,_,he⟩ := hdiff R
    exact ⟨q,he⟩
  have hnn : 0 ≤ total G c l - c F := by
    obtain ⟨n,b,hb',he⟩ := closureSum (totalRest hmem l hF (hl rfl))
    rw [← he]
    exact Finset.sum_nonneg fun i _ => (hj.1 (hb' i)).1
  have htpos : 0 < total G c l := (hcx.symm ▸ mul_pos ht hpos : 0 < c F).trans_le
    (sub_nonneg.mp hnn)
  exact sub_pos.mpr ((div_le_self (sub_nonneg.mpr hu)
    (show (1 : ℚ) ≤ m by exact_mod_cast hm)).trans_lt (sub_lt_self _ htpos))


theorem ofLower (hp : p.Prime) (hr : max 5 d < p) (pr : Through.{u} p d)
    (ih : 0 < d → ∀ J : Set ℚ, DCC J →
      Set.Finite {v | HorizontalValue.{u} p (d-1) J v})
    (diff : ∀ J, DCC J → DCC (differentCoefficients J)) (hi : DCC I) :
    ∃ g : ℝ, 0 < g ∧ g < 1 ∧
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X : Variety k)
        (K B : Divisor X), topologicalKrullDim X.S ≤ d →
        QFactorial X → KltPair K 0 → Coefficients B I →
        LC K ((1 - g) • B) → LC K B := by
  by_contra! hn
  let S := {t : ℚ | 0 < t ∧ t < 1 ∧
    ∀ J, DCC J → 1 ∈ J → (∀ x ∈ I, t*x ∈ J) → detects.{u} p d I J t}
  have hs (x : ℚ) (hx : x < 1) : ∃ t ∈ S, x < t := by
    have hx' : (x : ℝ) < 1 := by exact_mod_cast hx
    let g := min (1/2 : ℝ) ((1-x)/2)
    have hg : 0 < g := lt_min (by norm_num) (by linarith)
    have hg' : g < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨k,hk,ha,hp',X,K,B,hd,hf,hklt,hb,hc,hN⟩ := hn g hg hg'
    have hrat : RationalPair K 0 :=
      ⟨hklt,fun _ => ⟨0,by simp⟩,by rw [add_zero]; exact hf K (integralCanonical hklt.1.2.1)⟩
    obtain ⟨hB,hB'⟩ := fromCoeffs hi hb
    obtain ⟨t,W,hw,a,E,ht,ht',hlc,he⟩ := endpoint hp hrat ⟨hB.1,qWeil hf hB'⟩
      (sub_pos.mpr hg') hc hN
    have ht0 : 0 < t := Rat.cast_pos.mp ((sub_pos.mpr hg').trans_le ht)
    have ht1 : t < 1 := by exact_mod_cast ht'
    refine ⟨t,⟨ht0,ht1,fun _ => thresholdDetection hp hr pr hi hd hf hklt hb ht0 ht1 hlc hw a E he⟩,?_⟩
    have hu : g ≤ (1-x)/2 := min_le_right _ _
    exact_mod_cast (show (x : ℝ) < t by linarith)
  have hl : IsLUB S 1 := by
    refine ⟨fun q hq => hq.2.1.le,fun x hx => le_of_not_gt fun h => ?_⟩
    obtain ⟨q,hq,hq'⟩ := hs x h
    exact hq'.not_ge (hx hq)
  obtain ⟨q,hq,_⟩ := hs 0 zero_lt_one
  obtain ⟨t,ht,_,_,hmem⟩ := hl.exists_seq_strictMono_tendsto_of_notMem
    (fun h => lt_irrefl _ h.2.1) ⟨q,hq⟩
  have hj := scaledDCC hi ht (fun i => ⟨(hmem i).1,(hmem i).2.1⟩)
  have he (i : ℕ) : detects.{u} p d I (scaled I t) (t i) :=
    (hmem i).2.2 _ hj (Set.mem_insert _ _) (fun x hx => Or.inr ⟨i,x,hx,rfl⟩)
  exact contradiction hi hj (ih (he 0).1 _ (diff _ hj)) ht (fun i => (hmem i).1) he

end BCHM.Bounded.Gap
end
