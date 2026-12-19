module

public import BCHM.Session4.InductionBound
public import BCHM.BasePointFreeStages
import BCHM.Session4.Perturb
import BCHM.Session4.StageThresholdOrder
import BCHM.Session3.GStepsNext
import BCHM.Session5.DesNef
import BCHM.Session5.Vertices
import Mathlib.Tactic.Ring
import BCHM.Session5.MovBases
import Mathlib.Tactic.Linarith
import BCHM.Session4.StageDescend
import BCHM.Session1.SystemsOrders
import BCHM.Session4.ExSNC

import BCHM.Session2.DilutionRegular
import BCHM.Session4.ExPullback
import BCHM.Session4.Mobile
import BCHM.GeographySteps
import BCHM.Session1.Linear

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4
variable {k : Type u} [Field k] {X W U : Variety k}
  {π : X.S ⟶ U.S} {K Δ L J : Divisor X}

theorem crepantBoundaryBelowOne [IsAlgClosed k] (h : KltPair K Δ)
    (a : Modification W X) (hw : IsNormal W.S) {K' B : Divisor W}
    (hK' : IsCanonical K') (hp : PushesTo a K' K) (hB : PullsTo a (K+Δ) (K'+B))
    (P : Prime W) : B P < 1 := by
  obtain ⟨M,hm,hmP,hm'⟩ := h.2.2 W hw a
  obtain ⟨d,hd,hlt⟩ := hm' P
  have he : M = K' := (canonicalLift a h.1.1 hw K h.1.2.1).unique ⟨hm,hmP⟩ ⟨hK',hp⟩
  rw [he,hd.unique (hB P) h.1.1,Finsupp.add_apply,add_comm 1] at hlt
  exact (add_lt_add_iff_left _).mp hlt

private theorem smallPositive {α : Type*} (S : Finset α) (b : α → ℝ)
    (h : ∀ x ∈ S, 0 < b x) : ∃ t : ℝ, 0 < t ∧ ∀ x ∈ S, t ≤ b x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,hr,hbound⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hi := h i (Finset.mem_insert_self _ _)
    refine ⟨min r (b i),lt_min hr hi,fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_insert.mp hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hbound j hj)

/-- A positive rational multiple of an effective relatively anti-ample
divisor can be subtracted while preserving any given finite strict bounds. -/
theorem controlledExceptionalPerturbation [IsAlgClosed k]
    (a : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    (hp : ProjectiveOver π) (H : Divisor X) (hH : Ample π H)
    (A F : Divisor W) (hA : PullsTo a H A)
    (he : 0 ≤ F) (hc : Cartier F) (hF : Ample a.f (-F))
    (E : Finset (Prime W)) (d : Prime W → ℝ) (hd : ∀ P ∈ E, 0 < d P) :
    ∃ G : Divisor W, RationalDiv G ∧ G.support = F.support ∧
      (∀ P, 0 ≤ G P) ∧ (∀ P ∈ E, G P < d P) ∧ Ample (a.f ≫ π) (A-G) := by
  have hq : ProjectiveOver (a.f ≫ π) := ⟨IsProjectiveMorphism.comp a.projective.1 hp.1,
    by rw [Category.assoc,hp.2,a.projective.2]⟩
  have hHa := ampleReal hH
  have hAr := pullRCartier a hx hw hHa hA
  have hHn : Nef π H := (nefCurveCriterion π hp hx _ hHa).mpr fun C hC => by
    obtain ⟨c,hc,hbound⟩ := Geography.positiveDegree hx H hH
    exact (hc.trans_le (hbound C hC)).le
  have hAn := NV.nefAlong a hx hw (a.f ≫ π) hq π hp (𝟙 _) (by simp) hHn hA
  obtain ⟨H',_,hH'⟩ := NV.properExists (Resolution.surjective a) hx hHa
  have hHe := samePullback a hx hw hHa (NV.properPull a hH') hA
  have hRes := NV.properToRestricts (Resolution.surjective a) hx hH'
  rw [hHe] at hRes
  obtain ⟨M,hM,hamp⟩ := Graphs.composite_ample hw hx hq hF hH hRes hAr
  obtain ⟨t,ht,htle⟩ := smallPositive E (fun P => d P / (F P + 1))
    (fun P hP => div_pos (hd P hP) (add_pos_of_nonneg_of_pos (he P) one_pos))
  obtain ⟨q,hq0,hqt⟩ := exists_rat_btwn (lt_min ht (one_div_pos.mpr hM))
  let G := (q : ℝ) • F
  have hGr : RationalDiv G := by
    intro P
    obtain ⟨r,hr⟩ := Session5.ratOfQC ⟨1,one_pos,by simpa using hc⟩ P
    exact ⟨q*r,by simp [G,hr]⟩
  have hGs : G.support = F.support := by
    ext P
    simp [G,hq0.ne']
  have hGnon : 0 ≤ G := smul_nonneg hq0.le he
  have hGlt (P : Prime W) (hP : P ∈ E) : G P < d P := by
    have hε := (hqt.trans_le (min_le_left _ _)).trans_le (htle P hP)
    have hqp := (lt_div_iff₀ (add_pos_of_nonneg_of_pos (he P) one_pos)).mp hε
    change (q : ℝ) * F P < d P
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hq0.le).trans_lt hqp
  have hqM : (q : ℝ) * M ≤ 1 :=
    ((lt_div_iff₀ hM).mp (hqt.trans_le (min_le_right _ _))).le
  have hn : Nef (a.f ≫ π) ((1-(q : ℝ)*M) • A) := by
    apply (nefCurveCriterion _ hq hw _ (realSmul hAr _)).mpr
    intro C hC
    rw [degree_smul hw C hAr]
    exact mul_nonneg (sub_nonneg.mpr hqM) ((nefCurveCriterion _ hq hw _ hAr).mp hAn C hC)
  have ha := ampleAddNef _ hq hw _ _ (ampleScale hamp hq0) hn
  have heq : (q : ℝ) • (-F + M • A) + (1-(q : ℝ)*M) • A = A-G := by
    unfold G
    rw [smul_add,smul_neg,smul_smul,add_assoc,← add_smul]
    rw [show (q : ℝ)*M + (1-(q : ℝ)*M) = 1 by ring,one_smul,add_comm,sub_eq_add_neg]
  exact ⟨G,hGr,hGs,hGnon,hGlt,heq ▸ ha⟩

private theorem sumPrimeSupport {E : Finset (Prime W)} :
    support (∑ P ∈ E, P.divisor) = ⋃ P ∈ E, P.locus := by
  have he : (∑ P ∈ E, P.divisor).support = E := by
    ext Q
    simp only [Finsupp.mem_support_iff, Finset.sum_apply']
    have hsum : ∑ P ∈ E, P.divisor Q = if Q ∈ E then (1 : ℝ) else 0 := by
      classical
      simp only [Prime.divisor,Finsupp.single_apply,Finset.sum_ite_eq']
    rw [hsum]
    split <;> simp_all
  simp only [support,he]

theorem primeAtIso (a : Modification W X) (P : Prime W)
    (h : IsoAt a.f (a.f P.val)) : ¬ Exceptional a P := by
  obtain ⟨V,hV,hiso⟩ := h
  let P₀ : (a.f ⁻¹ᵁ V).toScheme := ⟨P.val,hV⟩
  change ¬ Order.coheight (a.f P.val) ≠ 1
  refine not_not.mpr ?_
  calc
    _ = Order.coheight ((a.f ∣_ V) P₀) := by
      rw [← morphismRestrict_base_coe a.f V P₀]
      exact coheight_eq_of_isOpenImmersion V.ι
    _ = Order.coheight P₀ := coheight_eq_of_isOpenImmersion (a.f ∣_ V)
    _ = Order.coheight P.val := (coheight_eq_of_isOpenImmersion (a.f ⁻¹ᵁ V).ι).symm
    _ = 1 := P.property

theorem orderedThresholdsProof [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : ReducedSetting π K Δ L) (hq : QCartier J) : Nonempty (Thresholds K Δ L J π) := by
  obtain ⟨_,hc,_,hk,_,_,_,hamp⟩ := h
  have hx := hk.1.1
  let Z : Closeds X.S := ⟨support (Δ+J),isClosedDivisorSupport _⟩
  have hproper : Z ≠ ⊤ := fun e => genericOutside (Δ+J) (by
    change genericPoint X.S ∈ Z
    rw [e]; trivial)
  let M : Markings X :=
    ⟨{Z},fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hproper,∅,by simp,∅,∅,by simp⟩
  have hM : Z ≤ M.closedUnion := by simp [M,Markings.closedUnion]
  have hgood : M.GoodOn ⊥ := by simp [M,Markings.GoodOn]
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨W,w,_,hw,_,_,_,⟨D,hD,hbad,hstrict⟩,F,hFc,hFe,hFa,hFs⟩ :=
    simultaneousResolution (RingHom.Finite.of_surjective _ (surjective_frobenius k p)) hx M ⊥ hgood
  have hreg : Regular W := fun x => (hstrict x).1
  obtain ⟨K',⟨hK',hpush⟩,_⟩ := canonicalLift w hx hw K hk.1.2.1
  obtain ⟨B,hB,_,_⟩ := pullbackExists hx hw w (K+Δ) hk.1.2.2
  obtain ⟨v,hv,_,_⟩ := pullbackExists hx hw w J (Bounded.qCartierReal hq)
  obtain ⟨A,hA,_,_⟩ := pullbackExists hx hw w (L-(K+Δ)) (ampleReal hamp)
  have hc' : ProjectiveOver (w.f ≫ π) := ⟨IsProjectiveMorphism.comp w.projective.1 hc.1.1,
    by rw [Category.assoc,hc.1.2,w.projective.2]⟩
  let b := B-K'
  have hb : K'+b = B := by dsimp [b]; abel
  have hb' : PullsTo w (K+Δ) (K'+b) := hb.symm ▸ hB
  let d (P : Prime W) : ℝ := 1-b P
  have hbnd (P : Prime W) : 0 < d P := sub_pos.mpr
    (crepantBoundaryBelowOne hk w hw hK' hpush hb' P)
  have hlog (P : Prime W) : LogDiscrepancy w K Δ P (d P) := by
    refine ⟨K',hK',hpush,?_⟩
    have he : 1+K' P-d P = B P := by simp only [d,b,Finsupp.sub_apply]; ring
    rw [he]
    exact hB P
  choose P hP using fun Q : Prime X => (w.primeOver hx Q).exists
  let E := F.support ∪ ((Δ+J).support.image P)
  have hE (Q : Prime W) : Q ∈ E ↔
      Exceptional w Q ∨ ∃ Q' : Prime X, w.f Q.val = Q'.val ∧ (Δ+J) Q' ≠ 0 := by
    rw [Finset.mem_union, Finsupp.mem_support_iff, hFs, Finset.mem_image]
    constructor
    · rintro (hQ | ⟨S,hS,e⟩)
      · exact Or.inl hQ
      · exact Or.inr ⟨S, e ▸ hP S, Finsupp.mem_support_iff.mp hS⟩
    · rintro (hQ | ⟨S,e,hS⟩)
      · exact Or.inl hQ
      · exact Or.inr ⟨S,Finsupp.mem_support_iff.mpr hS,(w.primeOver hx S).unique (hP S) e⟩
  have hsub (Q : Prime W) (hQ : Q ∈ E) : Q.locus ⊆ D := by
    apply closure_minimal _ D.isClosed
    apply Set.singleton_subset_iff.mpr
    obtain he | ⟨Q',hQ',hcoeff⟩ := (hE Q).mp hQ
    · exact hbad Q.val (fun hi => primeAtIso w Q hi he)
    · apply hD
      apply hM
      change w.f Q.val ∈ support (Δ+J)
      rw [hQ']
      exact Set.mem_iUnion₂.mpr
        ⟨Q',Finsupp.mem_support_iff.mpr hcoeff,subset_closure (Set.mem_singleton _)⟩
  have hsnc (x : W.S) : SNCAt (∑ P ∈ E, P.divisor) x := by
    apply sncAtOfStrictAt hw D _ _ x (hstrict x)
    rw [sumPrimeSupport]
    exact Set.iUnion₂_subset hsub
  have hRC (Q : Prime W) (_ : Q ∈ E) : RCartier Q.divisor :=
    Dilution.realCartierOnRegular hw hreg _
  obtain ⟨G,hGr,hGs,hGnon,hGlt,hGA⟩ := controlledExceptionalPerturbation
    w hx hw hc.1 (L-(K+Δ)) hamp A F hA hFe hFc hFa E d (fun Q _ => hbnd Q)
  obtain ⟨H,hHr,hHA,hHin,hHout,hHsep⟩ := separatedPerturbation hw hc' E hRC A G hGr hGA d v
    (fun Q hQ => ⟨hGnon Q,hGlt Q hQ⟩)
  have hs : H.support = E := by
    ext Q
    constructor
    · intro hQ
      by_contra hn
      have hQG : Q ∉ G.support := hGs.symm ▸ (show Q ∉ F.support from fun hm =>
        hn (Finset.mem_union_left _ hm))
      exact Finsupp.mem_support_iff.mp hQ ((hHout Q hn).trans (Finsupp.notMem_support_iff.mp hQG))
    · intro hQ
      exact Finsupp.mem_support_iff.mpr ((hGnon Q).trans_lt (hHin Q hQ).1).ne'
  exact ⟨⟨W,w,hreg,E,hE,hsnc,K',⟨hK',hpush⟩,v,hv,d,fun Q _ => hlog Q,
    A,hA,H,⟨hHr,hs,fun Q hQ => ⟨(hGnon Q).trans_lt (hHin Q hQ).1,(hHin Q hQ).2⟩⟩,hHA,hHsep⟩⟩

-- @supports bpf:restriction
-- @proof bpf:orderedThresholds | 9694 | hard
/-- A single log resolution and a small anti-ample perturbation separate
all positive thresholds without losing the ample margin. -/
theorem orderedThresholds [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime)
    (hd : InScope p X) (h : ReducedSetting π K Δ L) (he : 0 ≤ J) (hq : QCartier J) :
    Nonempty (Thresholds K Δ L J π) := by
  exact orderedThresholdsProof hp h hq

end BCHM.BPF
end
