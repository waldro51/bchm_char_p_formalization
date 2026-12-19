module

public import BCHM.Session1.SystemsProgram
public import BCHM.Session1.SystemsRatio
public import BCHM.Session1.SystemsDouble
import BCHM.Session1.SystemsExtract
import BCHM.Session1.SystemsOrders
import BCHM.Session1.SystemsCodes
import BCHM.Session1.SystemsMeeting
import BCHM.Session1.SystemsMori
import BCHM.Session1.SystemsGap
import BCHM.Session1.SystemsPrimitive
import BCHM.Session3.GStepsCenter
import BCHM.Session4.ExDimension
import BCHM.Session5.MovContractions
import BCHM.Numerical
import Mathlib.Topology.Order.IsLUB
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A second small discrepancy produces a second marked prime, by
extraction if necessary. The rounded degree calculation then rules out
simultaneous convergence of two coefficients to one. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical Topology
universe u
namespace BCHM.Bounded.Marked
variable {k : Type u} [Field k] [IsAlgClosed k] {U X W : Variety k}
    {π : X.S ⟶ U.S} {K B C : Divisor X} {P Q : Prime X}
    {p d : ℕ} [CharP k p] {v y : ℚ} {I J : Set ℚ}

private theorem adjoinIncreasing (hi : DCC I) {q : ℕ → ℚ} (hq : StrictMono q)
    (h : ∀ i, 0 < q i ∧ q i < 1) : DCC (I ∪ Set.range q) := by
  have hI : I.IsPWO := Set.isPWO_iff_isWF.mpr (Set.isWF_iff_no_descending_seq.mpr
    fun f hf hm => hi.2 f hm hf)
  have hh : (Set.range q).IsPWO := by
    simpa using (Set.isPWO_of_wellQuasiOrderedLE (Set.univ : Set ℕ)).image_of_monotone hq.monotone
  refine ⟨?_,fun f hf ha => Set.isWF_iff_no_descending_seq.mp (hI.union hh).isWF f ha hf⟩
  rintro t (h'|⟨i,rfl⟩)
  · exact hi.1 h'
  exact ⟨(h i).1.le,(h i).2.le⟩

theorem increasingLimit {S : Set ℚ} (h : ∀ q ∈ S, 0 < q ∧ q < 1)
    (hs : ∀ x : ℚ, x < 1 → ∃ q ∈ S, x < q) :
    ∃ q : ℕ → ℚ, StrictMono q ∧ Tendsto q atTop (𝓝 1) ∧ ∀ i, q i ∈ S := by
  have hl : IsLUB S 1 := by
    refine ⟨fun q hq => (h q hq).2.le,fun x hx => le_of_not_gt fun h => ?_⟩
    obtain ⟨q,hq,hq'⟩ := hs x h
    exact hq'.not_ge (hx hq)
  obtain ⟨q,hq,_⟩ := hs 0 zero_lt_one
  obtain ⟨q,hq,_,ht,hm⟩ := hl.exists_seq_strictMono_tendsto_of_notMem
    (fun h' => lt_irrefl _ (h _ h').2) ⟨q,hq⟩
  exact ⟨q,hq,ht,hm⟩

theorem uniformDetected (ih : ∀ I : Set ℚ, DCC I →
    Set.Finite {v | HorizontalValue.{u} p d I v}) (hi : DCC I) :
    ∃ t : ℚ, t < 1 ∧ ∀ q : ℚ, 0 < q → q < 1 → Detected.{u} p d I q → q ≤ t := by
  by_contra! hn
  let S := {q : ℚ | 0 < q ∧ q < 1 ∧ Detected.{u} p d I q}
  obtain ⟨q,hq,_,hm⟩ := increasingLimit (S := S) (fun x hx => ⟨hx.1,hx.2.1⟩)
    (fun x hx => by
      obtain ⟨q,hq,hq',hqr,h⟩ := hn x hx
      exact ⟨q,⟨hq,hq',hqr⟩,h⟩)
  have hj := unitDCC (adjoinIncreasing hi hq (fun i => ⟨(hm i).1,(hm i).2.1⟩))
  exact noIncreasing hj (ih _ (branchDCC hj)) hq fun i =>
    (hm i).2.2 _ hj (fun _ h => Or.inr (Or.inl h)) (Or.inl rfl) (Or.inr (Or.inr ⟨i,rfl⟩))

def PairValue (p d : ℕ) (I : Set ℚ) (v y : ℚ) : Prop :=
  0 < v ∧ v < 1 ∧ 0 < y ∧ y < 1 ∧
    ∃ (k : Type u) (_ : Field k), ∃ (_ : IsAlgClosed k) (_ : CharP k p)
      (X U : Variety k) (π : X.S ⟶ U.S) (K C : Divisor X) (P Q : Prime X),
      topologicalKrullDim X.S = d ∧ IsIso U.toSpec ∧ Contraction π ∧
      QFactorial X ∧ KltPair K C ∧ Completion π K C ∧ Coefficients C I ∧
      P ≠ Q ∧ C P = v ∧ C Q = y

theorem enlargePair (h : PairValue.{u} p d I v y) (he : I ⊆ J) :
    PairValue.{u} p d J v y := by
  obtain ⟨v₀,v₁,y₀,y₁,k,hk,halg,hchar,X,U,π,K,C,P,Q,hd,hz,hf,hq,hc,ht,hi,hm⟩ := h
  refine ⟨v₀,v₁,y₀,y₁,k,hk,halg,hchar,X,U,π,K,C,P,Q,hd,hz,hf,hq,hc,ht,fun R hR => ?_,hm⟩
  obtain ⟨q,hq',he'⟩ := hi R hR
  exact ⟨q,he hq',he'⟩

theorem twoMargin (hi : DCC I)
    (h : ∀ J, DCC J → ∃ a : ℚ, a < 1 ∧
      ∀ v y, PairValue.{u} p d J v y → a < v → y ≤ a) :
    ∃ a : ℚ, a < 1 ∧ ∀ v y, PairValue.{u} p d (insert y I) v y → a < v → y ≤ a := by
  by_contra! hn
  let S := {q : ℚ | ∃ v y, PairValue.{u} p d (insert y I) v y ∧ q = min v y}
  have hs : ∀ q ∈ S, 0 < q ∧ q < 1 := by
    rintro q ⟨v,y,hv,rfl⟩
    exact ⟨lt_min hv.1 hv.2.2.1,(min_le_left _ _).trans_lt hv.2.1⟩
  obtain ⟨q,_,ht,hm⟩ := increasingLimit hs (fun x hx => by
    obtain ⟨v,y,hv,hx',hy⟩ := hn x hx
    exact ⟨_,⟨v,y,hv,rfl⟩,lt_min hx' hy⟩)
  choose v y hv he using hm
  let T := Set.range y
  have hT (x) (hx : x ∈ T) : 0 < x ∧ x < 1 := by
    obtain ⟨i,rfl⟩ := hx
    exact ⟨(hv i).2.2.1,(hv i).2.2.2.1⟩
  have hy : Tendsto y atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun i => by rw [he];exact min_le_right ..) (fun i => (hv i).2.2.2.1.le)
  obtain ⟨t,ht',_,hm'⟩ := increasingLimit hT (fun x hx => by
    obtain ⟨i,hi⟩ := (hy.eventually (lt_mem_nhds hx)).exists
    exact ⟨_,Set.mem_range_self i,hi⟩)
  choose f hf using hm'
  have inj : Function.Injective f := fun i j h => ht'.injective
    ((hf i).symm.trans ((congrArg y h).trans (hf j)))
  obtain ⟨s,hs'⟩ := wellQuasiOrdered_le.exists_monotone_subseq f
  let r := f ∘ s
  have hr : StrictMono r := (show Monotone r from fun i j => hs' i j).strictMono_of_injective
    (inj.comp s.injective)
  have hj := adjoinIncreasing hi ht' (fun i => hT _ ⟨f i,hf i⟩)
  obtain ⟨a,ha,hbound⟩ := h _ hj
  obtain ⟨i,hi'⟩ := ((ht.comp hr.tendsto_atTop).eventually (lt_mem_nhds ha)).exists
  have he' : a < min (v (r i)) (y (r i)) := by rw [← he];exact hi'
  exact (lt_min_iff.mp he').2.not_ge (hbound _ _ (enlargePair (hv (r i))
    (Set.insert_subset (Or.inr ⟨s i,(hf _).symm⟩) Set.subset_union_left)) (lt_min_iff.mp he').1)


open Graphs
set_option maxHeartbeats 1000000 in
/-- The distinguished prime and a second place of small bare discrepancy
occur together with large coefficients on a klt completed pair. -/
theorem pairFromDiscrepancy (hp : p.Prime) (hr : InRange p X) (pr : Through.{u} p d)
    (hd : topologicalKrullDim X.S = d)
    (h : RankOneCompletion π K C I)
    (hv : 0 < v) (hP : C P = (v:ℝ))
    (hw : IsNormal W.S) (a : Modification W X) (E : Prime W) {δ : ℝ}
    (hδ : LogDiscrepancy a K 0 E δ) (hle : δ < 1) :
    ∃ y : ℚ, 1-δ ≤ (y:ℝ) ∧ PairValue.{u} p d (insert y I) v y := by
  obtain ⟨hz,hf,_,hq,_,hk,hi,ht⟩ := h
  have hv1 : v < 1 := by exact_mod_cast (show (v:ℝ) < 1 by rw [← hP];exact kltCoeff hk P)
  have he : Exceptional a E := by
    intro he'
    let Q : Prime X := ⟨a.f E.val,he'⟩
    have hh := onSource (K := K) (B := 0)
      ⟨hk.1.1,hk.1.2.1,realCartierOfFactorial hq _⟩ hw hδ Q rfl
    rw [Finsupp.zero_apply] at hh
    linarith
  have hc := realCartierOfFactorial hq C
  obtain ⟨t,ht',_⟩ := pullbackCoeffUnique hk.1.1 hw a E C hc
  have ht0 := coeffNonneg hk.1.1 hw hc hk.2.1 ht'
  obtain ⟨e,he',hE⟩ := discPositive hk hw a E
  have eq : e = δ-t := discUnique hk.1 hw hE (by simpa using discSub hδ ht')
  have heδ : e ≤ δ := eq.le.trans (sub_le_self _ ht0)
  let V : Place X := ⟨W,hw,a,E⟩
  obtain ⟨Y,b,L,G,hqY,hg,hl,hB,hg',hF⟩ := markedExtraction pr hd.le K C hk {V}
    (by simp only [Finset.mem_singleton]; rintro _ rfl; exact ⟨he,e,hE,heδ.trans hle.le⟩)
  obtain ⟨Q,hQ⟩ := hF.1 V (Finset.mem_singleton_self _)
  have hcoeff := onExtraction hk.1 hw hE hg.1 hl hg'
  have hv' : Divisorial X (fun t => (ord E (a.pull t) : ℝ)) :=
    ⟨W,hw,a,E,1,zero_lt_one,fun _ => (one_mul _).symm⟩
  have hcenter : a.f E.val = b.f Q.val := by
    apply hv'.center_unique (primeCenter a hw E)
    have hfun : (fun t => (ord Q (b.pull t) : ℝ)) = fun t => (ord E (a.pull t) : ℝ) := by
      funext t
      exact congrArg (Int.cast (R := ℝ)) (hQ t)
    rw [← hfun]
    exact primeCenter b hg.1.1 Q
  obtain ⟨R,hR⟩ := (b.primeOver hk.1.1 P).exists
  have hne : R ≠ Q := by
    rintro rfl
    exact he (by rw [hcenter,hR,P.property])
  have hc' := completionRational hg (absolutePull hz ht hk.1.1 hg')
  obtain ⟨y,hy⟩ := hc'.1 Q
  have heq : 1-e = (y:ℝ) := (hcoeff Q hQ).symm.trans hy
  refine ⟨y,by linarith,hv,hv1,?_,?_,k,inferInstance,inferInstance,inferInstance,Y,U,
    b.f ≫ π,L,G,R,Q,(Meeting.modificationDim b).trans hd,hz,
    NV.contractionComp (NV.contractionOfModification b hk.1.1) hf,
    hqY,hg,hc',?_,hne,(hB P R hR).trans hP,hy⟩
  · exact_mod_cast (show (0:ℝ) < y by linarith)
  · exact_mod_cast (show (y:ℝ) < 1 by linarith)
  intro A hA
  by_cases h : Order.coheight (b.f A.val) = 1
  · rw [hB ⟨b.f A.val,h⟩ A rfl] at hA ⊢
    obtain ⟨q,hq,e⟩ := hi _ hA
    exact ⟨q,Or.inr hq,e⟩
  obtain ⟨V',hV',hA'⟩ := hF.2 A h
  obtain rfl := Finset.mem_singleton.mp hV'
  exact ⟨y,Or.inl rfl,(hcoeff A hA').trans heq⟩

end BCHM.Bounded.Marked
end
