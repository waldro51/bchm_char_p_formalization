module

public import BCHM.Session4.InductionBound
public import BCHM.Types.Strata
import BCHM.Session4.StageRestrict
import BCHM.Session2.ResolutionStalk
public import BCHM.Session4.Extraction
public import BCHM.Adjunction
public import BCHM.Session4.DirSNC
import BCHM.Session4.DirRepresentative
import BCHM.Session4.Lengths
import BCHM.Session4.ExPullback
import Mathlib.Tactic.Abel
import BCHM.Session3.GStepsSupport
import BCHM.Session4.DirRestart
import BCHM.Session4.DirTail
import BCHM.Session4.ExDimension
import BCHM.Session4.FibreDimensions
import BCHM.Session4.Strict
import BCHM.Session4.Perturb
import BCHM.Session5.MovMulti
import BCHM.Session1.Linear
import Mathlib.Tactic.Linarith

/-! Actual Cartier restrictions on normalizations of arbitrary irreducible cuts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Strata
variable {k : Type u} [Field k] {X : Variety k}

theorem cut_proper (hf : QFactorial X) (hx : IsNormal X.S)
    {Z : Set X.S} (N : Normalization Z) (P : Prime X) (hm : ¬ Z ⊆ P.locus) :
    ∃ D : Divisor N.T, QCartier D ∧ Restricts N.map P.divisor D ∧ 0 ≤ D ∧
      support D = N.map ⁻¹' P.locus ∧ ProperRestriction N.map P.divisor D := by
  have hq : QCartier P.divisor := by
    apply hf
    intro Q
    by_cases e : P = Q
    · exact ⟨1, by simp [Prime.divisor,e]⟩
    · exact ⟨0, by simp [Prime.divisor,e]⟩
  obtain ⟨m,hm',hM⟩ := hq
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
  have hsup : support (m • P.divisor) = P.locus := by
    ext x
    constructor
    · intro h
      obtain ⟨E,hE,hx⟩ := Set.mem_iUnion₂.mp h
      by_cases e : P = E
      · rw [e]
        exact hx
      exact (Finsupp.mem_support_iff.mp hE (by simp [Prime.divisor,e])).elim
    exact fun h => Set.mem_iUnion₂.mpr
      ⟨P,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor,hn]),h⟩
  have hη : N.map (genericPoint N.T.S) ∉ support (m • P.divisor) := by
    rw [hsup]
    intro h
    apply hm
    rw [← N.image]
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := Resolution.surjective N.a y
    exact ((genericPoint_specializes x).map N.map.continuous).mem_closed isClosed_closure h
  have hpos : 0 ≤ P.divisor := by
    intro Q
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> simp
  obtain ⟨G,hg,hprop,he,hs⟩ := BPF.properEffectiveCartier N.normal hx hM
    (nsmul_nonneg hpos m) hη
  refine ⟨(m : ℝ)⁻¹ • G,⟨m,hm',?_⟩,?_,smul_nonneg (by positivity) he,?_,?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hn]
    exact hg.2.1
  · refine ⟨1,fun _ => (m : ℝ)⁻¹,fun _ => m • P.divisor,fun _ => G,fun _ => hg,?_,by simp⟩
    simp only [Fin.sum_univ_one,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn]
  · rw [hsup] at hs
    rw [← hs]
    have h : ((m : ℝ)⁻¹ • G).support = G.support := by
      ext E
      simp [Finsupp.mem_support_iff,hn]
    unfold support
    rw [h]
  · obtain ⟨r,c,A,hA,hM,hf⟩ := hprop
    refine ⟨r,fun i => (m : ℝ)⁻¹ * c i,A,hA,?_,fun Q => ?_⟩
    · simp only [mul_smul,← Finset.smul_sum,← hM,← Nat.cast_smul_eq_nsmul ℝ,
        inv_smul_smul₀ hn]
    · obtain ⟨a,b,h,hb⟩ := hf Q
      refine ⟨a,b,h,?_⟩
      rw [Finsupp.smul_apply,smul_eq_mul,hb,Finset.mul_sum]
      simp only [mul_assoc]

theorem cut_support (hf : QFactorial X) (hx : IsNormal X.S)
    {Z : Set X.S} (N : Normalization Z) (P : Prime X) (hm : ¬ Z ⊆ P.locus) :
    ∃ D : Divisor N.T, QCartier D ∧ Restricts N.map P.divisor D ∧ 0 ≤ D ∧
      support D = N.map ⁻¹' P.locus := by
  obtain ⟨D,hD,hR,he,hs,_⟩ := cut_proper hf hx N P hm
  exact ⟨D,hD,hR,he,hs⟩

end BCHM.Directed
end

/-! Restoration of a rational Cartier floor across a small morphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1
variable {k : Type u} [Field k] {X W : Variety k} {K B : Divisor X} {L G : Divisor W}

variable [IsAlgClosed k]

theorem factorialize_floor {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (h : Dlt K B) (hq : QCartier (B-Fraction B)) :
    ∃ (T : Variety k) (a : Modification T X) (L G : Divisor T),
      Small a ∧ QFactorial T ∧ Dlt L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
      ∀ x : X.S, IsRegularLocalRing (X.S.presheaf.stalk x) ∨ Order.coheight x ≤ 2 → IsoAt a.f x := by
  have hf : RCartier (K+Fraction B) := by
    have ht := realSub h.1.2.1.2.2 (realOfQ hq)
    rwa [show K+B-(B-Fraction B) = K+Fraction B by abel] at ht
  have hfrac (P) : 0 ≤ Fraction B P ∧ Fraction B P ≤ B P ∧ Fraction B P ≠ 1 := by
    by_cases he : B P = 1
    · simp [Fraction,he]
    simpa [Fraction,he] using h.1.1 P
  have hk := klt_empty_floor hp (dlt_lower h hf (fun P => (hfrac P).1)
    (fun P => (hfrac P).2.1)) (fun P => (hfrac P).2.2)
  obtain ⟨T,a,L,H,hfac,hk',hL,_,_,_,hex⟩ := extractPlaces hp hr K (Fraction B) hk ∅ (by simp)
  have hs : Small a := by
    intro E
    by_contra hn
    obtain ⟨v,hv,_⟩ := hex E hn
    exact Finset.notMem_empty v hv
  have hx := h.1.2.1.1
  have ht := hk'.1.1
  obtain ⟨M,hm,_⟩ := pullbackExists hx ht a _ h.1.2.1.2.2
  have hpull : PullsTo a (K+B) (L+(M-L)) := by rwa [add_sub_cancel]
  exact ⟨T,a,L,M-L,hs,hfac,dlt_small a ht hs h hk'.1.2.1 hL hpull,hL,hpull,
    fun x hx' => smallIsoAt a ht hx hs x hx'.symm⟩

end BCHM.Directed
end

/-! An effective lc perturbation misses every generic dlt stratum.
At each normalization the original Cartier multiples define a weighted
Cartier divisor with support exactly the new floor. Lowering this divisor
allows the induction to continue on a small factorial model without an
assumption on the multiplicities of the cuts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Directed
open Session4 Session1 Strata
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]
    {X Y W : Variety k} {K B H : Divisor X} {P : Prime X} {t : ℝ}

theorem in_support {D : Divisor X} (P : Prime X) :
    P.val ∈ support D ↔ D P ≠ 0 := by
  refine ⟨fun h => ?_,Graphs.support_of_coeff⟩
  obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp h
  have he : P = Q := by
    have hpq : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hPQ)
    apply Subtype.ext
    by_contra hn
    have hnqp : ¬ Q.val ≤ P.val := fun hqp => hn
      (((Scheme.le_iff_specializes.mp hqp).antisymm (Scheme.le_iff_specializes.mp hpq)).eq)
    have hlt := Order.coheight_strictAnti (lt_of_le_not_ge hpq hnqp)
      (show Order.coheight Q.val < ⊤ by rw [Q.property]; exact WithTop.coe_lt_top 1)
    rw [P.property,Q.property] at hlt
    exact (lt_irrefl _ hlt)
  exact he.symm ▸ Finsupp.mem_support_iff.mp hQ

theorem in_floor (P : Prime X) : P.val ∈ FloorLocus B ↔ B P = 1 := by
  refine ⟨fun h => ?_,fun h => Set.mem_iUnion₂.mpr ⟨P,h,subset_closure rfl⟩⟩
  obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp h
  have hn := (in_support P (D := Q.divisor)).mp
    (Set.mem_iUnion₂.mpr ⟨Q,Finsupp.mem_support_iff.mpr (by simp [Prime.divisor]),hPQ⟩)
  by_cases e : Q = P
  · exact e ▸ hQ
  simp [Prime.divisor,e] at hn

theorem weighted_floor (hf : QFactorial X) (hx : IsNormal X.S)
    (N : Normalization P.locus) (hB : B P = 0)
    {G : Divisor N.T} (hG : FloorLocus G = N.map ⁻¹' FloorLocus B) :
    ∃ D : Divisor N.T, RCartier D ∧ 0 ≤ D ∧ ∀ Q, D Q ≠ 0 ↔ G Q = 1 := by
  let I := B.support.filter fun Q => B Q = 1
  have hI (Q) : Q ∈ I ↔ B Q = 1 := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (h.trans_ne one_ne_zero),h⟩⟩
  have cut (Q : Prime X) : ∃ D : Divisor N.T, RCartier D ∧ 0 ≤ D ∧
      (Q ∈ I → support D = N.map ⁻¹' Q.locus) := by
    by_cases h : Q ∈ I
    · have hm : ¬ P.locus ⊆ Q.locus := by
        intro hs
        have hP := (in_floor (B := B) P).mp
          (Set.mem_iUnion₂.mpr ⟨Q,(hI Q).mp h,hs (subset_closure rfl)⟩)
        exact zero_ne_one (hB.symm.trans hP)
      obtain ⟨D,hd,_,he,hs⟩ := cut_support hf hx N Q hm
      exact ⟨D,realOfQ hd,he,fun _ => hs⟩
    exact ⟨0,realZero,le_rfl,fun h' => (h h').elim⟩
  choose D hd he hs using cut
  refine ⟨∑ Q ∈ I, D Q,?_,Finset.sum_nonneg (fun Q _ => he Q),fun R => ?_⟩
  · exact realSum I D hd
  rw [← in_floor,hG,Finset.sum_apply']
  constructor
  · intro h
    obtain ⟨Q,hQ,hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hr := (in_support R).mpr hR
    rw [hs Q hQ] at hr
    exact Set.mem_iUnion₂.mpr ⟨Q,(hI Q).mp hQ,hr⟩
  · intro h
    obtain ⟨Q,hQ,hR⟩ := Set.mem_iUnion₂.mp h
    have hm := (hI Q).mpr hQ
    have hn : D Q R ≠ 0 := (in_support R).mp ((hs Q hm).symm ▸
      (show R.val ∈ N.map ⁻¹' Q.locus from hR))
    exact (Finset.sum_pos' (fun Q _ => he Q R) ⟨Q,hm,lt_of_le_of_ne (he Q R) hn.symm⟩).ne'

theorem weighted_small (hp : p.Prime) (hr : InScope p X) (h : Dlt K B)
    {D : Divisor X} (hd : RCartier D) (he : 0 ≤ D) (hs : ∀ Q, D Q ≠ 0 ↔ B Q = 1) :
    ∃ (T : Variety k) (a : Modification T X) (L G : Divisor T),
      Small a ∧ QFactorial T ∧ Dlt L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) := by
  obtain ⟨ε,hε,hsmall⟩ := upperPerturbation 0 D
  have hεD : ε • D ≤ B := by
    intro Q
    by_cases hz : D Q = 0
    · simpa [hz] using h.1.1 Q
    rw [(hs Q).mp hz,Finsupp.smul_apply,smul_eq_mul]
    simpa using (hsmall Q (by simp)).le
  have ht : RCartier (K+(B-ε • D)) := by
    rw [← add_sub_assoc]
    exact realSub h.1.2.1.2.2 (realSmul hd ε)
  have hl := dlt_lower h ht (sub_nonneg.mpr hεD) (sub_le_self _ (smul_nonneg hε.le he))
  have hk := klt_empty_floor hp hl (fun Q hQ => by
    have h1 := le_antisymm (h.1.2.bound Q)
      (hQ.symm.le.trans ((sub_le_self B (smul_nonneg hε.le he)) Q))
    have hp' : 0 < D Q := lt_of_le_of_ne (he Q) ((hs Q).mpr h1).symm
    rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,h1] at hQ
    exact (sub_lt_self 1 (mul_pos hε hp')).ne hQ)
  obtain ⟨T,a,L,H,hfac,hk',hL,_,_,_,hex⟩ := extractPlaces hp hr _ _ hk ∅ (by simp)
  have hsmall : Small a := by
    intro E
    by_contra hn
    obtain ⟨v,hv,_⟩ := hex E hn
    exact Finset.notMem_empty v hv
  obtain ⟨M,hm,_⟩ := pullbackExists h.1.2.1.1 hk'.1.1 a _ h.1.2.1.2.2
  have hpull : PullsTo a (K+B) (L+(M-L)) := by rwa [add_sub_cancel]
  exact ⟨T,a,L,M-L,hsmall,hfac,dlt_small a hk'.1.1 hsmall h hk'.1.2.1 hL hpull,hL,hpull⟩
private theorem proper_add {f : Y.S ⟶ X.S} {D E : Divisor X} {G H : Divisor Y} (hd : ProperRestriction f D G)
    (he : ProperRestriction f E H) (t : ℝ) :
    ProperRestriction f (D + t • E) (G + t • H) := by
  obtain ⟨m,c,A,ha,rfl,h⟩ := hd
  obtain ⟨n,b,B,hb,rfl,g⟩ := he
  refine ⟨m+n,Fin.append c (fun i => t*b i),Fin.append A B,?_,?_,fun Q => ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [ha,hb]
  · simp [Fin.sum_univ_add, Finset.smul_sum,mul_smul]
  obtain ⟨a,s,hs,hG⟩ := h Q
  obtain ⟨a',s',hs',hH⟩ := g Q
  refine ⟨Fin.append a a',Fin.append s s',?_,?_⟩
  · intro i
    cases i using Fin.addCases
    · simpa using hs _
    · simpa using hs' _
  · rw [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hG,hH,Fin.sum_univ_add,Finset.mul_sum]
    simp only [Fin.append_left, Fin.append_right, mul_assoc]


theorem normalize (P : Prime X) (hr : InScope p X) :
    ∃ N : Normalization P.locus, Set.range N.map = P.locus ∧ InScope p N.T := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure P.val
  obtain ⟨T,n,hn,hf⟩ := Resolution.normalization R
  let N : Normalization P.locus := ⟨R,T,hn,i,hc,he,hi.2,n,hf⟩
  refine ⟨N,?_,hr.1,?_⟩
  · change Set.range (n.f ≫ i) = P.locus
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective n),Set.image_univ]
    exact he
  · have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {P.val}) :=
      (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
    change topologicalKrullDim T.S < _
    rw [dimensionOfModification n, hdim]
    exact (topologicalKrullDim_subspace_le _ _).trans_lt hr.2

private theorem pull_perturbation (h : Dlt K B) (hH : Cartier H) (he : 0 ≤ H)
    (hL : LC K (B+t • H)) (a : Modification W X) (_hs : Small a)
    {L G : Divisor W} (hg : Dlt L G) (hl : PushesTo a L K)
    (hp : PullsTo a (K+B) (L+G)) (ht : 0 < t) :
    ∃ M : Divisor W, Cartier M ∧ 0 ≤ M ∧ support M = a.f ⁻¹' support H ∧ LC L (G+t • M) := by
  have hx := h.1.2.1.1
  have hw := hg.1.2.1.1
  obtain ⟨M,hm,hM,hpush⟩ := pullbackExists hx hw a _ (realCartier hH)
  have hpos : 0 ≤ M := effectivePullback a hx hw _ _ (realCartier hH) he hm
  have hp' : PullsTo a (K+(B+t • H)) (L+(G+t • M)) := by
    simpa only [add_assoc] using pullbackLinear a _ _ _ _ hp hm t
  have hw' : SubPair L (G+t • M) := ⟨hw,hg.1.2.1.2.1,pullRCartier a hx hw hL.2.1.2.2 hp'⟩
  refine ⟨M,cartierPull a hx hw hH hm,hpos,
    Graphs.pull_support_eq hx hw ⟨1,one_pos,by rwa [one_smul]⟩ he hm,
    add_nonneg hg.1.1 (smul_nonneg ht.le hpos),hw',?_⟩
  intro T hn b E
  obtain ⟨d,hd,hp⟩ := hL.2.2 T hn (composeModification b a) E
  exact ⟨d,(crepantDiscrepancy a b _ rfl hn K _ L _ hL.2.1 hw' hl hp' E d).mpr hd,hp⟩

private theorem next_cut (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (h : Dlt K B) (hP : B P = 1) (hH : Cartier H) (he : 0 ≤ H)
    (ht : 0 < t) (hL : LC K (B+t • H)) :
    ∃ (T : Variety k) (f : T.S ⟶ X.S) (L G M : Divisor T),
      InScope p T ∧ QFactorial T ∧ Dlt L G ∧ Cartier M ∧ 0 ≤ M ∧ LC L (G+t • M) ∧
      Set.range f = P.locus ∧ support M = f ⁻¹' support H ∧
      ∀ (R : Prime X), R ≠ P → B R = 1 → ∀ y, f y ∈ R.locus →
        ∃ Q : Prime T, G Q = 1 ∧ y ∈ Q.locus ∧ f Q.val ∈ R.locus := by
  have hx := h.1.2.1.1
  obtain ⟨N,hN,hNdim⟩ := normalize P hr
  let D := B - P.divisor
  let A : PrimeNormalization P :=
    ⟨N.V,N.T,N.i,N.closed,N.base,N.image,N.a,N.finite,N.normal⟩
  have hd : D P = 0 := by simp [D,Prime.divisor,hP]
  have heq : P.divisor+D = B := by unfold D; abel
  have h' : Dlt K (P.divisor+D) := heq.symm ▸ h
  obtain ⟨J,G,hG,hg⟩ := lcAdjunction hp hr.inRange K D h'.1 hd A
  obtain ⟨hg',_,_,hfloor⟩ := dltAdjunction hp hr.inRange K D h' hd hf A J G hG
  obtain ⟨U,hU,hUpos,hUfloor⟩ := weighted_floor hf hx N hd (G := G) hfloor
  obtain ⟨T,a,L,F,hs,hfac,hf',hl,hp'⟩ := weighted_small hp hNdim hg' hU hUpos hUfloor
  have hy : H P = 0 := by
    have hle := hL.2.bound P
    rw [Finsupp.add_apply,hP,Finsupp.smul_apply,smul_eq_mul] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [hle]) ht) (he P)
  have hη : N.map (genericPoint N.T.S) ∉ support H := by
    intro hz
    obtain ⟨y,hy'⟩ := hN.symm.subset (show P.val ∈ P.locus from subset_closure rfl)
    exact (in_support P).mp (hy' ▸ ((genericPoint_specializes y).map N.map.continuous).mem_closed
      (Graphs.support_closed H) hz) hy
  obtain ⟨V,hV,hrV,hpos,hsv⟩ := BPF.properEffectiveCartier N.normal hx hH he hη
  have hnew : LC J (G+t • V) := by
    have hL' : LC K (P.divisor+(D+t • H)) := by rwa [← add_assoc,heq]
    refine ⟨add_nonneg hg.1 (smul_nonneg ht.le hpos),subLcDifferent hp hr.inRange K _ hL' A J _ ?_⟩
    obtain ⟨_,K',hk,hres,hg⟩ := hG
    refine ⟨by simp [hd,hy],K',hk,hres,?_⟩
    simpa only [add_assoc] using proper_add hg hrV t
  obtain ⟨M,hM,hMe,hMs,hML⟩ := pull_perturbation hg' hV.2.1 hpos hnew a hs hf' hl hp' ht
  let f := a.f ≫ N.map
  refine ⟨T,f,L,F,M,⟨hr.1,?_⟩,hfac,hf',hM,hMe,hML,?_,?_,?_⟩
  · rw [dimensionOfModification a]
    exact hNdim.2
  · rw [show f = a.f ≫ N.map from rfl,Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,
      Set.range_eq_univ.mpr (Resolution.surjective a),Set.image_univ,hN]
  · rw [hMs,hsv]; rfl
  intro R hR hBR y hy
  have hDR : D R = 1 := by simp [D,Prime.divisor,hBR,Ne.symm hR]
  obtain ⟨U,hu,_,hpos,hU⟩ := cut_support hf hx N R (fun hsub => by
    have hP' := (in_floor (B := D) P).mp
      (Set.mem_iUnion₂.mpr ⟨R,hDR,hsub (subset_closure rfl)⟩)
    exact zero_ne_one (hd.symm.trans hP'))
  have hw := hf'.1.2.1.1
  obtain ⟨V,hv,_,_⟩ := pullbackExists N.normal hw a _ (realOfQ hu)
  have hh : support V = f ⁻¹' R.locus := by
    rw [Graphs.pull_support_eq N.normal hw hu hpos hv,hU]
    rfl
  obtain ⟨Q,hQ,hY⟩ := Set.mem_iUnion₂.mp (hh.symm.subset hy)
  have hQ' : N.map (a.f Q.val) ∈ R.locus :=
    hh.subset (Graphs.support_of_coeff (Finsupp.mem_support_iff.mp hQ))
  refine ⟨Q,?_,hY,hQ'⟩
  let S : Prime N.T := ⟨_,hs Q⟩
  have hS : G S = 1 := (in_floor S).mp
    (hfloor.symm.subset (Set.mem_iUnion₂.mpr ⟨R,hDR,hQ'⟩))
  have hh' := NV.pullPush a N.normal hp' S Q rfl
  rw [Finsupp.add_apply,Finsupp.add_apply,hl S Q rfl,hS] at hh'
  exact add_left_cancel hh'

private theorem lift_selected (hp : p.Prime) (n : ℕ) :
    ∀ {X : Variety k} {K B H : Divisor X}, InScope p X → QFactorial X →
      Dlt K B → Cartier H → 0 ≤ H → 0 < t → LC K (B+t • H) →
      ∀ (J : Finset (Prime X)) (x : X.S), J.card ≤ n →
      (∀ P ∈ J, B P = 1 ∧ x ∈ P.locus) →
      ∃ z : X.S, z ⤳ x ∧ z ∉ support H ∧ ∀ P ∈ J, z ∈ P.locus := by
  induction n with
  | zero =>
    intro X K B H _ _ _ _ _ _ _ J x hcard _
    have he : J = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨_,genericPoint_specializes x,genericOutside H,by simp [he]⟩
  | succ n ih =>
    intro X K B H hr hf h hH he ht hL J x hcard hx
    rcases J.eq_empty_or_nonempty with hJ|⟨P,hP⟩
    · exact ⟨_,genericPoint_specializes x,genericOutside H,by simp [hJ]⟩
    obtain ⟨T,f,L,G,M,hT,htf,hG,hM,hMe,hML,hfP,hfM,hlift⟩ :=
      next_cut hp hr hf h (hx P hP).1 hH he ht hL
    obtain ⟨y,hy⟩ := hfP.symm.subset (hx P hP).2
    let I := J.erase P
    have chooseQ (R : I) : ∃ Q : Prime T, G Q = 1 ∧ y ∈ Q.locus ∧ f Q.val ∈ R.val.locus := by
      obtain ⟨hne,hR⟩ := Finset.mem_erase.mp R.property
      exact hlift R.val hne (hx R.val hR).1 y (hy.symm ▸ (hx R.val hR).2)
    choose Q hQ using chooseQ
    let S := Finset.univ.image Q
    have hS : S.card ≤ n := by
      have hle : S.card ≤ I.card := by
        simpa [S,Finset.card_univ] using (Finset.card_image_le (s := Finset.univ) (f := Q))
      have hI : I.card = J.card - 1 := Finset.card_erase_of_mem hP
      omega
    obtain ⟨z,hzy,hz,hz'⟩ := ih hT htf hG hM hMe ht hML S y hS (by
      rintro _ hR
      obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp hR
      exact ⟨(hQ R).1,(hQ R).2.1⟩)
    refine ⟨f z,(hzy.map f.continuous).trans (specializes_of_eq hy),?_,fun R hR => ?_⟩
    · exact fun hmem => hz (hfM.symm.subset hmem)
    by_cases hne : R = P
    · rw [hne,← hfP]
      exact Set.mem_range_self _
    let A : I := ⟨R,Finset.mem_erase.mpr ⟨hne,hR⟩⟩
    have hs := specializes_iff_mem_closure.mpr (hz' (Q A)
      (Finset.mem_image.mpr ⟨A,Finset.mem_univ _,rfl⟩))
    exact (hs.map f.continuous).mem_closed isClosed_closure (hQ A).2.2

theorem perturbation_misses (hp : p.Prime) (hr : InScope p X) (hf : QFactorial X)
    (h : Dlt K B) (hH : Cartier H) (he : 0 ≤ H) (ht : 0 < t) (hL : LC K (B+t • H))
    {x : X.S} (hx : Stratum B (closure {x})) : x ∉ support H := by
  obtain ⟨J,_,hu,_,hs,hm⟩ := hx
  obtain ⟨z,hz,hn,hz'⟩ := lift_selected hp J.card hr hf h hH he ht hL J x le_rfl
    (fun P hP => ⟨hu P hP,hs P hP (subset_closure rfl)⟩)
  have hsub : closure {z} ⊆ closure {x} :=
    hm _ isIrreducible_singleton.closure (fun P hP =>
      closure_minimal (Set.singleton_subset_iff.mpr (hz' P hP)) isClosed_closure)
      (closure_minimal (Set.singleton_subset_iff.mpr hz.mem_closure) isClosed_closure)
  intro hmem
  exact hn (closure_minimal (Set.singleton_subset_iff.mpr hmem) (Graphs.support_closed H)
    (hsub (subset_closure rfl)))

end BCHM.Directed
end
