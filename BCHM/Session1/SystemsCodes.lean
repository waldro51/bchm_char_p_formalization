module

public import BCHM.Session1.SystemsProgram
public import BCHM.SystemsSteps
public import BCHM.Session1.SystemsCoefficient
public import BCHM.Session1.SystemsGap
public import BCHM.Session1.SystemsOpenRows
import BCHM.Session1.SystemsHorizontalMap
import BCHM.Session1.SystemsNear
import BCHM.Session1.SystemsBranch
import BCHM.Session1.SystemsModification
import BCHM.Session1.SystemsPrimitive
import BCHM.Session1.SystemsPlace
import BCHM.Session1.SystemsUnit
import BCHM.Session1.SystemsTerminal
import BCHM.Session4.FibreDimensions
import BCHM.Session3.OpenModel
import BCHM.Session3.FlipOpen
import BCHM.Session3.OpenDiscrepancy
import BCHM.Applications
import BCHM.Adjunction
import BCHM.Numerical
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Order.WellQuasiOrder
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Group.Submonoid.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Constrain a marked coefficient by the finite set of lower-dimensional
horizontal coefficients. In the different formula, separate one copy of
the marked coefficient and group all remaining terms in an additive monoid. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] {X Y Z : Variety k} {K C : Divisor X}
    {I J : Set ℚ} {v : ℚ}

private theorem pwo (hi : DCC I) : I.IsPWO :=
  Set.isPWO_iff_isWF.mpr (Set.isWF_iff_no_descending_seq.mpr
    fun f hf hm => hi.2 f hm hf)

theorem unitDCC (hi : DCC I) : DCC (insert 1 I) := by
  have hI : insert (1 : ℚ) I ⊆ Set.Icc 0 1 := by
    rintro x (rfl|h)
    · exact ⟨zero_le_one,le_rfl⟩
    exact hi.1 h
  refine ⟨hI,fun a ha hanti => hi.2 (fun i => a (i+1)) (fun i => ?_)
      (fun i j h => hanti (Nat.succ_lt_succ h))⟩
  exact (ha _).resolve_left ((hanti (Nat.lt_succ_self i)).trans_le (hI (ha i)).2).ne

def BranchCodes (I : Set ℚ) : Set ℚ := insert 1
  {t | ∃ (m : ℕ) (x : ℚ), 0 < m ∧ x ∈ AddSubmonoid.closure I ∧
      x ≤ 1 ∧ t = 1-(1-x)/m}

theorem branchDCC (hi : DCC I) : DCC (BranchCodes I) := by
  have hI : BranchCodes I ⊆ Set.Icc 0 1 := by
    rintro t (rfl | ⟨m,x,hm,hx,hx',rfl⟩)
    · exact ⟨zero_le_one,le_rfl⟩
    have h0 : 0 ≤ x := by
      clear hx'
      induction hx using AddSubmonoid.closure_induction with
      | zero => exact le_rfl
      | mem _ h => exact (hi.1 h).1
      | add _ _ _ _ h g => exact add_nonneg h g
    have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    exact ⟨sub_nonneg.mpr ((div_le_self (sub_nonneg.mpr hx') hm').trans
      (sub_le_self _ h0)), sub_le_self _ (div_nonneg (sub_nonneg.mpr hx') (by positivity))⟩
  refine ⟨hI,fun a ha hs => ?_⟩
  have hex (i : ℕ) := (ha (i+1)).resolve_left
    ((hs (Nat.lt_succ_self i)).trans_le (hI (ha i)).2).ne
  choose m t hm ht hle he using hex
  have hP := (pwo hi).addSubmonoid_closure (fun _ hx => (hi.1 hx).1)
  obtain ⟨g,hg⟩ := hP.exists_monotone_subseq (f := t) ht
  obtain ⟨i,j,hij,hij'⟩ := wellQuasiOrdered_le (m ∘ g)
  have hlt := hs (Nat.succ_lt_succ (g.strictMono hij))
  rw [he,he] at hlt
  exact hlt.not_ge (sub_le_sub_left (div_le_div₀ (sub_nonneg.mpr (hle _))
    (sub_le_sub_left (hg hij.le) 1) (Nat.cast_pos.mpr (hm _))
    (Nat.cast_le.mpr hij')) 1)

def Reduces (I J : Set ℚ) (v : ℚ) : Prop :=
  v ∈ J ∨ 2-v ∈ AddSubmonoid.closure I ∨
    ∃ (m : ℕ) (z : ℚ), 0 < m ∧ z ∈ AddSubmonoid.closure I ∧
      v+z ≤ 1 ∧ 1-(1-(v+z))/m ∈ J

theorem noIncreasing (hi : DCC I) (hj : J.Finite) {v : ℕ → ℚ}
    (hv : StrictMono v) (h : ∀ i, Reduces I J (v i)) : False := by
  have hP := (pwo hi).addSubmonoid_closure (fun _ hx => (hi.1 hx).1)
  have hfinite : {i | v i ∈ J}.Finite := hj.preimage hv.injective.injOn
  have hrest : {i | 2-v i ∈ AddSubmonoid.closure I}.Finite := by
    by_contra hinf
    let f := Set.Infinite.natEmbedding {i | 2-v i ∈ AddSubmonoid.closure I} hinf
    obtain ⟨r,hr⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun i => (f i).val)
    have hm : Monotone (fun i => (f (r i)).val) := fun i j => hr i j
    have hmono := hm.strictMono_of_injective ((Subtype.val_injective.comp f.injective).comp r.injective)
    obtain ⟨s,hs⟩ := hP.exists_monotone_subseq (f := fun i => 2-v (f (r i)).val)
      (fun i => (f (r i)).property)
    exact (sub_lt_sub_left (hv (hmono (s.strictMono (Nat.zero_lt_succ 0)))) 2).not_ge
      (hs (Nat.zero_le 1))
  obtain ⟨a,ha⟩ := (hfinite.union hrest).bddAbove
  have hr (i : ℕ) := ((h (a+1+i)).resolve_left
    (fun he => (show ¬ a+1+i ≤ a by omega) (ha (Or.inl he)))).resolve_left
    (fun he => (show ¬ a+1+i ≤ a by omega) (ha (Or.inr he)))
  choose m z hm hz hle hh using hr
  obtain ⟨g,hg⟩ := hP.exists_monotone_subseq (f := z) hz
  obtain ⟨r,hr⟩ := wellQuasiOrdered_le.exists_monotone_subseq (m ∘ g)
  let b := fun i => g (r i)
  have hb : StrictMono b := g.strictMono.comp r.strictMono
  obtain ⟨i,j,hij,he⟩ := hj.exists_lt_map_eq_of_forall_mem
    (f := fun i => 1 - (1 - (v (a+1+b i) + z (b i))) / m (b i)) (fun i => hh (b i))
  have hlt : v (a+1+b i) + z (b i) < v (a+1+b j) + z (b j) :=
    add_lt_add_of_lt_of_le (hv (Nat.add_lt_add_left (hb hij) _)) (hg (r.monotone hij.le))
  have hm0 : 0 < (m (b i) : ℚ) := Nat.cast_pos.mpr (hm _)
  have hdiv := (div_le_div_of_nonneg_left (sub_nonneg.mpr (hle (b j)))
    hm0 (Nat.cast_le.mpr (show m (b i) ≤ m (b j) from hr _ _ hij.le))).trans_lt
      (div_lt_div_of_pos_right (sub_lt_sub_left hlt 1) hm0)
  exact (sub_lt_sub_left hdiv 1).ne he

end BCHM.Bounded.Marked
end
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Marked
open Computing Gap
variable {k : Type u} [Field k] {X T Z : Variety k} {K C : Divisor X}
    {I J : Set ℚ} {v : ℚ} {p d : ℕ} {P : Prime X} {f : X.S ⟶ Z.S}

private theorem rationalCoefficients (h : Coefficients C I) :
    ∃ c : Prime X → ℚ, (∀ R ∈ C.support, c R ∈ I) ∧ ∀ R, C R = (c R : ℝ) := by
  have hex (R : Prime X) : ∃ x : ℚ, (R ∈ C.support → x ∈ I) ∧ C R = (x : ℝ) := by
    by_cases hR : C R = 0
    · exact ⟨0,by simp [hR],by simpa⟩
    obtain ⟨x,hx,he⟩ := h R hR
    exact ⟨x,fun _ => hx,he⟩
  choose c hc he using hex
  exact ⟨c,hc,he⟩

private theorem totalCast {c : Prime X → ℚ} (hc : ∀ P, C P = (c P : ℝ))
    (l : Prime X → ℕ) : (total C c l : ℝ) = ∑ P ∈ C.support, (l P : ℝ)*C P := by
  simp only [total,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]
  exact Finset.sum_congr rfl fun P _ => by rw [hc]

theorem curveCode [IsAlgClosed k] (hf : Contraction f)
    (hd : topologicalKrullDim X.S = topologicalKrullDim Z.S + 1)
    (hc : Completion f K C) (hI : Coefficients C I) (hP : Horizontal f P)
    (hv : 0 < v) (he : C P = (v : ℝ)) : Reduces I J v := by
  have hpos : 0 < C P := he.symm ▸ Rat.cast_pos.mpr hv
  obtain ⟨l,hl,heq⟩ := curveWeights f hf hd K C hc P hP hpos
  obtain ⟨c,hc',hval⟩ := rationalCoefficients hI
  have hmem := Finsupp.mem_support_iff.mpr hpos.ne'
  have hsum : total C c l = 2 := Rat.cast_injective (α := ℝ)
    (by rw [totalCast hval,heq,Rat.cast_ofNat])
  have he' : c P = v := Rat.cast_injective (α := ℝ) ((hval P).symm.trans he)
  refine Or.inr (Or.inl ?_)
  rw [← hsum,← he']
  exact totalRest hc' l hmem ((hl P hmem).mpr hP)

private theorem weightedIrrational {a s : ℚ} {t : ℝ} (ht : Irrational t) {m : ℕ}
    (hm : 0 < m) (he : 1 + (t-1) * a = 1 - (1 - t * s) / (m : ℝ)) : s = 1 := by
  have he' : t * ((m : ℝ)*a-s) = (m : ℝ)*a - 1 := by
    have hn : (m : ℝ) ≠ 0 := by positivity
    field_simp at he
    linarith
  by_cases h : (m : ℚ)*a-s = 0
  · have h' : (m : ℝ)*a-s = 0 := by exact_mod_cast h
    rw [h',mul_zero] at he'
    have he'' : 0 = (m : ℚ)*a - 1 := by exact_mod_cast he'
    linarith
  apply False.elim (ht.ne_rat ((m*a-1)/(m*a-s)) ?_)
  push_cast
  exact (eq_div_iff (by exact_mod_cast h : (m : ℝ)*a-s ≠ 0)).mpr he'

set_option maxHeartbeats 900000 in
/-- The unweighted alternative in the coefficient theorem can be removed at a
marked branch. Decrease the boundary by an irrational factor. Positivity of
the restricted marking forces the new different below one, and the resulting
linear identity over the rationals specializes back to the original pair. -/
private theorem weightedUnit [IsAlgClosed k] [CharP k p] (hp : p.Prime)
    (hr : InRange p X) (hq : QFactorial X)
    (hl : LC K (P.divisor + C)) (hc : RationalDiv C) (hn : 0 ≤ C)
    (N : PrimeNormalization P) {L Θ : Divisor N.T} (hΘ : IsDifferent N K C L Θ)
    (Q : Prime N.T) (F : Prime X) (hF : F ∈ C.support) (hit : N.ν Q.val ∈ F.locus) :
    ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧ 0 < l F ∧
      Θ Q = 1 - (1 - ∑ A ∈ C.support, (l A : ℝ) * C A) / m := by
  rcases differentCoefficient hp hr K C hl N L Θ hΘ Q with he|⟨m,l,hm,he,hpos⟩
  case inr => exact ⟨m,l,hm,hpos hq F hF hit,he⟩
  have hη := (Branch.normalData N).2.1
  have hqC := Gap.qWeil hq hc
  obtain ⟨A,hA,hres,hs⟩ := effective hl.2.1.1 hη hqC hn hΘ.1
  obtain ⟨a,ha⟩ := rationalOfQCartier (restrictQ hl.2.1.1 hη hres hqC) Q
  have hpos : 0 < A Q := by
    have hmem : Q.val ∈ support A := by
      rw [hs]
      exact Set.mem_iUnion₂.mpr ⟨F,hF,hit⟩
    obtain ⟨R,hR,hQR⟩ := Set.mem_iUnion₂.mp hmem
    obtain rfl := Meeting.primeEq (P := Q) (Q := R) hQR
    exact lt_of_le_of_ne (hA _) (Ne.symm (Finsupp.mem_support_iff.mp hR))
  obtain ⟨t,ht,ht0,ht1⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  have hlt : LC K (P.divisor + t • C) := by
    apply lowerLC hl hq _ (add_le_add le_rfl (smul_le_of_le_one_left hn ht1.le))
    refine add_nonneg ?_ (smul_nonneg ht0.le hn)
    intro R
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  have hdiff : IsDifferent N K (t • C) L (Θ + (t-1) • A) := by
    obtain ⟨J,hJ,hr',hd⟩ := hΘ.2
    refine ⟨by simp [hΘ.1],J,hJ,hr',?_⟩
    have h := properLinear hd hres (t-1)
    rwa [sub_smul,one_smul,add_assoc,add_sub_cancel,add_assoc L] at h
  obtain ⟨m,l,hm,heq,hpos'⟩ := (differentCoefficient hp hr K _ hlt N L _ hdiff Q).resolve_left
    (by rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,he]
        exact (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr ht1) hpos)).ne)
  have hs' : (t • C).support = C.support := by
    ext R
    simp [Finsupp.mem_support_iff,ht0.ne']
  rw [hs'] at heq hpos'
  refine ⟨m,l,hm,hpos' hq F hF hit,?_⟩
  choose c hc' using hc
  have he' : (∑ A ∈ C.support, (l A : ℝ) * (t • C) A) = t * (total C c l : ℝ) := by
    rw [totalCast hc',Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [Finsupp.smul_apply,smul_eq_mul,mul_left_comm]
  rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,he,ha,he'] at heq
  rw [he,← totalCast hc',weightedIrrational ht hm heq]
  simp


variable [IsAlgClosed k] [CharP k p] {π : T.S ⟶ Z.S} {L Θ : Divisor T}

/-- Once the horizontal marked branch and its positive weight have been
identified, the remaining coefficients may come from either alternative
of the different coefficient formula. -/
theorem branchCode (h : {w | HorizontalValue.{u} p d (BranchCodes I) w} ⊆ J)
    (hi : DCC I) (hv : 0 < v)
    (hd : topologicalKrullDim T.S ≤ d) (hπ : Contraction π) (hl : LC L Θ)
    (ht : QRel π (L+Θ) 0) {Q : Prime T} (hQ : Horizontal π Q)
    (hI : Coefficients C I) (hF : P ∈ C.support) (hval : C P = (v : ℝ))
    (hall : ∀ R, Θ R = 1 ∨ ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧
      Θ R = 1 - (1 - ∑ A ∈ C.support, (l A : ℝ) * C A) / m)
    (hmark : ∃ (m : ℕ) (l : Prime X → ℕ), 0 < m ∧ 0 < l P ∧
      Θ Q = 1 - (1 - ∑ A ∈ C.support, (l A : ℝ) * C A) / m) :
    Reduces I J v := by
  obtain ⟨c,hc,he⟩ := rationalCoefficients hI
  have hdecomp {R : Prime T} {m : ℕ} {l : Prime X → ℕ} (hm : 0 < m)
      (heq : Θ R = 1 - (1 - ∑ A ∈ C.support, (l A : ℝ) * C A) / m) :
      total C c l ≤ 1 ∧ Θ R = ((1 - (1-total C c l) / m : ℚ) : ℝ) := by
    rw [← totalCast he] at heq
    refine ⟨?_,by simpa using heq⟩
    have hne : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    have hu := hl.2.bound R
    rw [heq] at hu
    have hb := (le_div_iff₀ hne).mp (show 0 ≤ (1 - (total C c l : ℝ))/m by linarith)
    rw [zero_mul] at hb
    exact_mod_cast sub_nonneg.mp hb
  have hdiff (R : Prime T) : ∃ q ∈ BranchCodes I, Θ R = (q : ℝ) := by
    rcases hall R with h1|⟨m,l,hm,hR⟩
    · exact ⟨1,Or.inl rfl,by simpa⟩
    obtain ⟨hu,hval'⟩ := hdecomp hm hR
    exact ⟨_,Or.inr ⟨m,_,hm,totalMem hc l,hu,rfl⟩,hval'⟩
  obtain ⟨m,l,hm,hlP,heq⟩ := hmark
  obtain ⟨hu,hval'⟩ := hdecomp hm heq
  have hv' : c P = v := Rat.cast_injective (α := ℝ) ((he P).symm.trans hval)
  refine Or.inr (Or.inr ⟨m,total C c l - c P,hm,totalRest hc l hF hlP,?_,?_⟩)
  · rwa [← hv',add_sub_cancel]
  rw [← hv',add_sub_cancel]
  apply h
  refine ⟨k,inferInstance,inferInstance,inferInstance,T,Z,π,L,Θ,Q,hd,hπ,
    ⟨fun R => ?_,hl,ht⟩,fun R _ => hdiff R,hQ,?_,hval'⟩
  · obtain ⟨q,_,he'⟩ := hdiff R
    exact ⟨q,he'⟩
  have hn : 0 ≤ total C c l - c P := by
    have hh := totalRest hc l hF hlP
    generalize total C c l - c P = z at hh ⊢
    induction hh using AddSubmonoid.closure_induction with
    | zero => exact le_rfl
    | mem _ h => exact (hi.1 h).1
    | add _ _ _ _ h g => exact add_nonneg h g
  have hpos : 0 < total C c l :=
    (hv'.symm ▸ hv : 0 < c P).trans_le (sub_nonneg.mp hn)
  exact sub_pos.mpr ((div_le_self (sub_nonneg.mpr hu)
    (show (1 : ℚ) ≤ m by exact_mod_cast hm)).trans_lt (sub_lt_self _ hpos))

theorem cutDimension (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (hdim : topologicalKrullDim X.S = topologicalKrullDim T.S + 1) :
    topologicalKrullDim T.S ≤ d := by
  obtain ⟨t,ht⟩ := Session4.dimensionNatural T
  rw [ht] at hdim ⊢
  have hle : t + 1 ≤ d + 1 := by exact_mod_cast hdim.symm.le.trans hd
  exact_mod_cast Nat.le_of_succ_le_succ hle

theorem lcCode (hp : p.Prime) (hr : InRange p X) (pr : Through.{u} p (d+1))
    (h : {w | HorizontalValue.{u} p d (BranchCodes (insert 1 I)) w} ⊆ J)
    (hi : DCC I) (hv : 0 < v)
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ))) (hq : QFactorial X)
    {B : Divisor X} (hk : KltPair K B) (hl : Lowered v I f K B C)
    (hlt : ∀ P, C P < 1) (hn : ¬ KltPair K C) :
    Reduces (insert 1 I) J v := by
  have hc := hl.2.1
  have hv' : (v : ℝ) ≠ 0 := (Rat.cast_pos.mpr hv : (0 : ℝ) < v).ne'
  have heq (P) (hP : (C-B) P ≠ 0) : C P = (v : ℝ) :=
    ((hl.2.2.2 P).resolve_left (fun e => hP (by simp [e]))).2
  have hq' : QCartier (K+C) := by
    obtain ⟨n,hn,ht,_⟩ := hc.2.2
    exact ⟨n,hn,by rwa [sub_zero] at ht⟩
  obtain ⟨W,hw,b,E,he⟩ := zeroPlace hc.2.1 hn
  obtain ⟨Y,T,Z,π,L,Θ,Q,G,F,P,hd',hπ,hL,hqrel,hhor,hg,hF,hFP,hP,hmark⟩ :=
    Meeting.lower hp hr pr hd hq hc.2.1 (D := C-B) (by rwa [sub_sub_cancel])
      (fun P hP => by rw [heq P hP];exact hv') hlt hc.1 hq' hw b E he
  refine branchCode h (unitDCC hi) hv (cutDimension hd hd') hπ hL hqrel hhor ?_
    hF (hFP.trans (heq P hP)) ?_ ?_
  · intro R hR
    rcases hg R (Finsupp.mem_support_iff.mpr hR) with e|⟨A,e⟩
    · exact ⟨1,Or.inl rfl,by simpa⟩
    rw [e] at hR ⊢
    exact hl.2.2.1 A hR
  · intro R
    obtain ⟨m,l,hm,_,he'⟩ := hmark R
    exact Or.inr ⟨m,l,hm,he'⟩
  obtain ⟨m,l,hm,hl',he'⟩ := hmark Q
  exact ⟨m,l,hm,hl' rfl,he'⟩


set_option maxHeartbeats 1200000 in
/-- Restrict an lc completion to a unit meeting the marked divisor. In
relative dimension at least two the meeting condition follows from ampleness.
For a vertical unit we use a meeting point above the generic point of its
image. -/
theorem unitCode (hp : p.Prime) (hr : InRange p X)
    (h : {w | HorizontalValue.{u} p d (BranchCodes I) w} ⊆ J)
    (hi : DCC I) (hv : 0 < v)
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ))) (hq : QFactorial X)
    (hf : Contraction f) (hc : Completion f K C) (hI : Coefficients C I)
    (hP : C P = 1) {D : Divisor X} (hD : 0 ≤ D) (hQD : QCartier D)
    (hz : D P = 0) (hmark : ∀ F ∈ D.support, C F = (v : ℝ))
    (hunit : (topologicalKrullDim Z.S + 1 < topologicalKrullDim X.S ∧ Ample f D) ∨
     (topologicalKrullDim Z.S < topologicalKrullDim X.S ∧ ¬ Horizontal f P ∧
       ∃ x : X.S, x ∈ P.locus ∧ f x = f P.val ∧ x ∈ support D)) :
    Reduces I J v := by
  have hl := hc.2.1
  have hx := hl.2.1.1
  obtain ⟨N,hν,him,hdim⟩ := Meeting.normalizePrime P
  have hη := (Branch.normalData N).2.1
  have hproj : ProjectiveOver (N.ν ≫ f) :=
    ⟨IsProjectiveMorphism.comp hν.1 hf.1.1,by rw [Category.assoc,hf.1.2,hν.2]⟩
  obtain ⟨U,π,ρ,hπ,hρ,hfin,hcomm⟩ := Applications.projectiveStein _ hproj N.normal
  have hlt := unitDimension hπ hρ hcomm hη hdim
    (hunit.imp And.left fun h => ⟨h.1,h.2.1⟩)
  obtain ⟨A,hn,ha,hs⟩ := effective hx hη hQD hD hz
  have hex : ∃ Q, Horizontal π Q ∧ 0 < A Q := by
    rcases hunit with ⟨_,hamp⟩|⟨_,_,hh⟩
    · have hamp' := ampleRestrict hf.1 hx hν hπ hcomm hamp ha
        (qCartierReal (restrictQ hx hη ha hQD))
      apply horizontalOfAmple N.normal hπ hlt hn hamp' one_pos
      change _ ∈ rationalTwists π
      rw [one_smul,sub_self]
      exact (rationalTwists π).zero_mem
    exact markMeets hπ hcomm hη him hn hs hh
  obtain ⟨Q,hQ,hpos⟩ := hex
  have hmem : N.ν Q.val ∈ support D := by
    change Q.val ∈ N.ν ⁻¹' support D
    rw [← hs]
    exact Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr hpos.ne',
      subset_closure (Set.mem_singleton _)⟩
  obtain ⟨F,hF,hit⟩ := Set.mem_iUnion₂.mp hmem
  let G := C-P.divisor
  have hG : G P = 0 := by simp [G,Prime.divisor,hP]
  have hrest (R : Prime X) (hn : P ≠ R) : G R = C R := by simp [G,Prime.divisor,hn]
  have hGF : G F = (v : ℝ) :=
    (hrest F (by rintro rfl;exact Finsupp.mem_support_iff.mp hF hz)).trans (hmark F hF)
  have hGF' : F ∈ G.support := Finsupp.mem_support_iff.mpr
    (hGF.symm ▸ (Rat.cast_pos.mpr hv : (0 : ℝ) < v).ne')
  have hcoef : Coefficients G I := by
    intro R hn
    have he := hrest R (fun e => hn (e ▸ hG))
    rw [he] at hn ⊢
    exact hI R hn
  have hg : 0 ≤ G := by
    intro R
    by_cases hR : P = R
    · rw [← hR,hG,Finsupp.zero_apply]
    rw [hrest R hR]
    exact hl.1 R
  obtain ⟨c,_,hval⟩ := rationalCoefficients hcoef
  have hl' : LC K (P.divisor+G) := by rwa [show P.divisor+G = C from add_sub_cancel ..]
  obtain ⟨L,Θ,hΘ,hL⟩ := lcAdjunction hp hr K G hl' hG N
  obtain ⟨M,hM,_,hb⟩ := hΘ.2
  rw [add_assoc,show P.divisor+G = C from add_sub_cancel ..] at hb
  have ht : M+C ∈ rationalTwists f := by
    have ht' : K+C-0 ∈ rationalTwists f := hc.2.2
    have hh := (rationalTwists f).add_mem (relPrincipal hf hx hM) ht'
    rwa [sub_zero,← add_assoc,sub_add_cancel] at hh
  have hrel : QRel π (L+Θ) 0 := by
    change _ ∈ rationalTwists π
    rw [sub_zero]
    exact restrictTwist hx hη hπ hcomm ht hb
  refine branchCode h hi hv (cutDimension hd hdim) hπ hL hrel hQ hcoef hGF' hGF ?_
    (weightedUnit hp hr hq hl' (fun R => ⟨_,hval R⟩) hg N hΘ Q F hGF' hit)
  intro R
  exact (differentCoefficient hp hr K G hl' N L Θ hΘ R).imp_right fun ⟨m,l,hm,e,_⟩ =>
    ⟨m,l,hm,e⟩

theorem loweredRational {B : Divisor X} (hl : Lowered v I f K B C) :
    RationalDiv B := by
  intro P
  rcases hl.2.2.2 P with e|⟨e,_⟩
  · rw [← e]
    exact hl.2.1.1 P
  exact ⟨0,by simp [e]⟩

theorem ampleCode (hp : p.Prime) (hr : InRange p X)
    (h : {w | HorizontalValue.{u} p d (BranchCodes (insert 1 I)) w} ⊆ J)
    (hi : DCC I) (hv : 0 < v) (hv1 : v < 1)
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ))) (hq : QFactorial X)
    (hrel : topologicalKrullDim Z.S + 1 < topologicalKrullDim X.S)
    {B : Divisor X} (ha : Ample f (-(K+B)))
    (hl : Lowered v I f K B C) (hP : C P = 1) :
    Reduces (insert 1 I) J v := by
  have hm (R) (hR : R ∈ (C-B).support) : C R = (v : ℝ) :=
    ((hl.2.2.2 R).resolve_left (fun e => Finsupp.mem_support_iff.mp hR (by simp [e]))).2
  have hQ : QCartier (C-B) := by
    apply Gap.qWeil hq
    intro R
    obtain ⟨a,ha'⟩ := hl.2.1.1 R
    obtain ⟨b,hb⟩ := loweredRational hl R
    exact ⟨a-b,by simp [ha',hb]⟩
  refine unitCode hp hr h (unitDCC hi) hv hd hq hl.1 hl.2.1 hl.2.2.1 hP
    (effectiveLowered hv hl) hQ ?_ hm (Or.inl ⟨hrel,?_⟩)
  · by_contra hn
    have e := hm P (Finsupp.mem_support_iff.mpr hn)
    rw [hP] at e
    exact (show (v : ℝ) < 1 by exact_mod_cast hv1).ne e.symm
  have ht : C-B-(-(K+B)) ∈ rationalTwists f := classLowered hl.2.1
  have hN := negNef hl.1.1 hl.2.1.2.1.2.1.1 ((rationalTwists f).neg_mem ht)
  rw [neg_neg] at hN
  have hA := ampleAddNef _ hl.1.1 hl.2.1.2.1.2.1.1 _ _ ha hN
  rwa [add_sub_cancel] at hA


open Session3.Open Stacks.Chow
set_option maxHeartbeats 1300000 in
private theorem shrinkCode {Y V : Variety k} {g : Y.S ⟶ V.S} {D : Prime V}
    {S Q : Prime Y} {K B : Divisor Y} (hp : p.Prime)
    (hr : InRange p Y) (h : {w | HorizontalValue.{u} p d (BranchCodes I) w} ⊆ J)
    (hi : DCC I) (hv : 0 < v)
    (hd : topologicalKrullDim Y.S ≤ (↑(d+1 : ℕ)))
    (hg : Contraction g) (hlt : topologicalKrullDim V.S < topologicalKrullDim Y.S)
    (hq : QFactorial Y) (hl : LC K B) (hB : Coefficients B I)
    (ht : NearTwist g D (K+B))
    (hD : g ⁻¹' D.locus = S.locus) (hS : B S = 1)
    (hQ : Horizontal g Q) (heQ : B Q = (v : ℝ)) : Reduces I J v := by
  obtain ⟨O,A,hO,hA,he⟩ := ht
  have hs : S.val ∈ g ⁻¹ᵁ O := show g S.val ∈ O by rwa [(verticalPoint hg hD).1]
  let U := openPart V O ⟨_,hO⟩
  let X := openPart Y (g ⁻¹ᵁ O) ⟨_,hs⟩
  let i : X.S ⟶ Y.S := (g ⁻¹ᵁ O).ι
  let j : U.S ⟶ V.S := O.ι
  let f : X.S ⟶ U.S := g ∣_ O
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (g ⁻¹ᵁ O).ι)
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion O.ι)
  have hf : Contraction f := contractionOpen hg O ⟨_,hO⟩ ⟨_,hs⟩
  have hcomm : i ≫ g = f ≫ j := (morphismRestrict_ι g O).symm
  have hdim : topologicalKrullDim U.S < topologicalKrullDim X.S := by
    rw [openDim j,openDim i]
    exact hlt
  have hX := normalOpen i hl.2.1.1
  have hqX := factorial i hq
  let z : X.S := ⟨S.val,hs⟩
  let P : Prime X := ⟨z,(coheight_eq_of_isOpenImmersion i (x := z)).symm.trans S.property⟩
  let L := divisor i K
  let C := divisor i B

  have hl' : LC L C := openLC i rfl hq hl
  have hI : Coefficients C I := fun R => hB (prime i R)
  obtain ⟨c,_,hval⟩ := rationalCoefficients hI
  have hc : Completion f L C := by
    refine ⟨fun R => ⟨_,hval R⟩,hl',?_⟩
    have hh : L+C = divisor i A := by
      ext R
      have hi : g (i R.val) ∈ O := R.val.property
      exact he (prime i R) hi
    change _ ∈ rationalTwists f
    rw [sub_zero,hh]
    exact openTwist hX hf hcomm hA
  obtain ⟨y,hy,hy',hyQ⟩ := horizontalMeets hg hD hQ
  have hy'': y ∈ g ⁻¹ᵁ O := show g y ∈ O by rw [hy'];exact hs
  let x : X.S := ⟨y,hy''⟩
  have hQ' : Q.val ∈ g ⁻¹ᵁ O := (specializes_iff_mem_closure.mpr hyQ).mem_open
    (g ⁻¹ᵁ O).isOpen hy''
  let w : X.S := ⟨Q.val,hQ'⟩
  let Q' : Prime X := ⟨w,(coheight_eq_of_isOpenImmersion i (x := w)).symm.trans Q.property⟩

  have hne : Q' ≠ P := by
    intro e
    have h' : Q = S := congrArg (prime i) e
    exact (verticalPoint hg hD).2 (h' ▸ hQ)
  have hr' : InRange p X := ⟨hr.1,(openDim i).trans_lt hr.2⟩
  refine unitCode hp hr' h hi hv ((openDim i).le.trans hd) hqX hf hc hI
    (P := P) hS (D := Q'.divisor) ?_ (hqX _ (integralPrime Q')) ?_ ?_
    (Or.inr ⟨hdim,?_,?_⟩)
  · intro R
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  · simp [Prime.divisor,hne]
  · intro R hR
    have he' : R = Q' := by simpa [Prime.divisor] using hR
    rw [he']
    exact heQ
  · intro h'
    apply (verticalPoint hg hD).2
    change (i ≫ g) P.val = genericPoint V.S
    rw [hcomm,Scheme.Hom.comp_apply,show f P.val = _ from h',genericPoint_eq_of_isOpenImmersion]
  refine ⟨x,specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
    (specializes_iff_mem_closure.mpr hy)),?_,Set.mem_iUnion₂.mpr ⟨Q',by simp [Prime.divisor],
    specializes_iff_mem_closure.mp (i.isOpenEmbedding.isInducing.specializes_iff.mp
      (specializes_iff_mem_closure.mpr hyQ))⟩⟩
  apply j.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,← hcomm]
  exact hy'

set_option maxHeartbeats 1300000 in
theorem verticalCode (hp : p.Prime) (hr : InRange p X)
    (h : {w | HorizontalValue.{u} p d (BranchCodes I) w} ⊆ J)
    (hi : DCC I) (h1 : 1 ∈ I) (hv : 0 < v)
    (hd : topologicalKrullDim X.S ≤ (↑(d+1 : ℕ)))
    (hlt : topologicalKrullDim Z.S < topologicalKrullDim X.S)
    (hc : Completion f K C) (hI : Coefficients C I)
    (hP : Horizontal f P) (heP : C P = (v : ℝ)) (hs : SingleVertical f C) :
    Reduces I J v := by
  obtain ⟨V,U,Y,T,j,i,q,τ,a,b,D,S,M,G,hj,_,hi',hsq,he,hT,hq,hft,hτ,_,
    ⟨O,hO,h₁,h₂⟩,hD,hS,hgv,hgh,hl⟩ := hs
  have : IsOpenImmersion i := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hu := normalOpen i hc.2.1.2.1.1
  have hy := hl.2.1.1
  have hdim : topologicalKrullDim Y.S = topologicalKrullDim X.S := by
    rw [← Meeting.modificationDim b,Meeting.modificationDim a,openDim i]
  have hd' := hdim.le.trans hd
  have hlt' : topologicalKrullDim V.S < topologicalKrullDim Y.S := by
    rw [openDim j,hdim];exact hlt
  obtain ⟨hS',hn⟩ := verticalPoint hτ hD
  have ho : genericPoint V.S ∈ O := by
    change genericPoint V.S ∈ (O : Set V.S)
    rw [hO]
    intro hmem
    have hh := (specializes_iff_mem_closure.mpr hmem).antisymm (genericPoint_specializes D.val)
    exact hn (hS'.trans hh.eq)
  obtain ⟨H,hH⟩ := HorizontalMap.fromSquare hsq he ho h₁ h₂

  have hG : G = H.strict C := by
    ext Q
    by_cases hQ : Horizontal τ Q
    · obtain ⟨E,hp',hq'⟩ := hH ⟨Q,hQ⟩
      rw [H.active _ Q hQ]
      exact hgh E _ Q hQ hp' hq'
    rw [hgv Q hQ,H.inactive _ Q hQ]
  rw [hG] at hl
  have hr' : InRange p Y := ⟨hr.1,hdim.trans_lt hr.2⟩
  obtain ⟨Q,rfl⟩ := H.covers P hP
  have hQ : S ≠ Q.val := by rintro he';exact hn (he'.symm ▸ Q.property)
  refine shrinkCode hp hr' h hi hv hd' hτ hlt' hq hl (H.boundaryCoeffs hn h1 hI)
    ?_ hD ?_ Q.property ?_
  · have hr0 : RationalDiv (0 : Divisor X) := fun _ => ⟨0,by simp⟩
    have ht := nearMark H hH hu hy hT hτ hi' hD hS hc.2.1.2.1.2.1 hl.2.1.2.1 hc.1
      hr0 (r := 1) (by
        have hh : K+C-0 ∈ rationalTwists f := hc.2.2
        change _ ∈ rationalTwists f
        rwa [Rat.cast_one,one_smul,zero_sub,neg_neg,← sub_zero (K+C)])
    have h0 : H.strict 0 = 0 := by
      ext R
      by_cases e : Horizontal τ R
      · rw [H.active _ _ e];rfl
      exact H.inactive _ _ e
    rwa [h0,Rat.cast_one,one_smul,zero_sub,neg_neg] at ht
  · simp [Prime.divisor,H.inactive _ S hn]
  simp [Prime.divisor,hQ,H.active _ _ Q.property,heP]


theorem absoluteTail {p d : ℕ} (hi : DCC I) (hj : J.Finite) {v : ℕ → ℚ}
    (hv : StrictMono v) (h : ∀ i, Reduces (insert 1 I) J (v i) ∨
      AbsoluteValueAtRankOne.{u} p d I (v i)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ i, AbsoluteValueAtRankOne.{u} p d I (v (a i)) := by
  let S := {i | Reduces (insert 1 I) J (v i)}
  have hfin : S.Finite := by
    by_contra hinf
    let f := Set.Infinite.natEmbedding S hinf
    obtain ⟨r,hr⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun i => (f i).val)
    have hm : Monotone (fun i => (f (r i)).val) := fun i j => hr i j
    have hmono := hm.strictMono_of_injective ((Subtype.val_injective.comp f.injective).comp r.injective)
    exact noIncreasing (unitDCC hi) hj (hv.comp hmono) fun i => (f (r i)).property
  obtain ⟨n,hn⟩ := hfin.bddAbove
  exact ⟨fun i => n+1+i,fun i j hij => Nat.add_lt_add_left hij _,fun i =>
    (h _).resolve_left (fun h' => (show ¬n+1+i ≤ n by omega) (hn h'))⟩

end BCHM.Bounded.Marked
end
