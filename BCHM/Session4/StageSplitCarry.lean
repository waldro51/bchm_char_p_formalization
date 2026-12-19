module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageSplitWall
import BCHM.Session4.DirShiftBase
import BCHM.Session2.PencilNumericalLine
import BCHM.Session5.Twists
import BCHM.Session4.ExPullback
import BCHM.Session4.ExFloorWall
import BCHM.Session4.DirSafe
import BCHM.Session1.SystemsPush
import BCHM.Session4.Divisorial
import BCHM.Session4.StageRelativePull
import BCHM.Session4.StageEquivalence
import BCHM.Session5.Vertices
import BCHM.Session4.ExDimension
import Mathlib.Tactic.Abel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {U X Y : Variety k}
    {p : ℕ} [InductionBound.{u} p] [CharP k p]

structure SplitBoundaryState (s : Stage U) where
  rational : RationalDiv s.B
  contraction : Contraction s.π
  C : Divisor s.X
  nonneg : 0 ≤ C
  cartier : QCartier C
  floor : support C = FloorLocus s.B
  adjoint : QRel s.π s.D (-C)
  F : Set s.X.S
  G : Set s.X.S
  split : SplitSupport s.π F G
  cover : F ∪ G = FloorLocus s.B

private theorem exceptionalAntiampleness (a : Modification X Y) (hc : Contraction a.f)
    (hx : IsNormal X.S) (hfac : QFactorial X) (hr : RankOne a.f)
    (P : Prime X) (hP : Exceptional a P) :
    Ample a.f (-P.divisor) := by
  have hPr := realCartierOfFactorial hfac P.divisor
  have hNeg := realCartierOfFactorial hfac (-P.divisor)
  have hpush : PushesTo a P.divisor 0 := fun R E hE => by
    have hne : P ≠ E := fun h => hP (h ▸ hE.symm ▸ R.property)
    simp [Prime.divisor,hne]
  have hneg : ∃ T : Curve X, T.Vertical a.f ∧ degree T P.divisor < 0 := by
    by_contra! hno
    have hnef := (nefCurveCriterion a.f a.projective hx _ hPr).mpr hno
    have hN : 0 ≤ -P.divisor := negativity a hc.2.1 hx _ 0 (by simpa using hnef)
      (by intro R E hE; simp only [Finsupp.neg_apply,hpush R E hE,Finsupp.zero_apply,neg_zero]) le_rfl
    have hh := hN P
    simp [Prime.divisor] at hh
    exact (not_lt.mpr hh) zero_lt_one
  obtain ⟨T,hT,hneg⟩ := hneg
  exact Comparison.PencilNumerical.ample hx a.projective hr hT hNeg
    (by rw [degreeNeg hx T hPr]; exact neg_pos.mpr hneg)

variable {s t : Stage U} {u : ℝ} (w : Wall s t u)

private theorem matchedPrimeLocus (P : Prime s.X) (Q : Prime t.X)
    (he : w.f.f P.val = w.g.f Q.val) : w.f.f '' P.locus = w.g.f '' Q.locus := by
  have : IsProper w.f.f := isProper_of_isProjectiveMorphism _ w.f.projective.1
  have : IsProper w.g.f := isProper_of_isProjectiveMorphism _ w.g.projective.1
  unfold Prime.locus
  rw [← w.f.f.isClosedMap.closure_image_eq_of_continuous w.f.f.continuous,
    ← w.g.f.isClosedMap.closure_image_eq_of_continuous w.g.f.continuous,
    Set.image_singleton,Set.image_singleton,he]

private theorem matchingFibrePrime (P : Prime s.X) (hP : ¬ Exceptional w.f P) :
    ∃ (Q : Prime t.X) (J : Prime w.W), w.a.f J.val = P.val ∧ w.b.f J.val = Q.val ∧
      w.f.f '' P.locus = w.g.f '' Q.locus := by
  obtain ⟨J,hJ⟩ := (w.a.primeOver s.pair.1.2.1.1 P).exists
  have hc : w.g.f (w.b.f J.val) = w.f.f P.val := by
    change (w.b.f ≫ w.g.f) J.val = _
    rw [← w.comm,Scheme.Hom.comp_apply,hJ]
  let Q : Prime t.X := ⟨_,Resolution.coheight_one w.g w.cg.2.1 _ (hc.symm ▸ not_not.mp hP)⟩
  exact ⟨Q,J,hJ,rfl,matchedPrimeLocus w P Q hc.symm⟩

private theorem wallSupportImages {D : Divisor s.X} {D' : Divisor t.X}
    (hD : SameTransform w.a w.b D D')
    (lost : ∀ P ∈ D.support, Exceptional w.f P →
      ∃ Q ∈ D.support, ¬ Exceptional w.f Q ∧ w.f.f '' P.locus ⊆ w.f.f '' Q.locus) :
    w.f.f '' support D = w.g.f '' support D' := by
  have rightOfSurviving (P : Prime s.X) (hP : P ∈ D.support) (hn : ¬ Exceptional w.f P)
      : w.f.f '' P.locus ⊆ w.g.f '' support D' := by
    obtain ⟨Q,J,hJ,hQ,he⟩ := matchingFibrePrime w P hn
    have hQD : Q ∈ D'.support := Finsupp.mem_support_iff.mpr
      (by rw [hD J P Q hJ hQ]; exact Finsupp.mem_support_iff.mp hP)
    rw [he]
    exact Set.image_mono (fun y hy => Set.mem_iUnion₂.mpr ⟨Q,hQD,hy⟩)
  apply Set.Subset.antisymm
  · rintro z ⟨x,hx,rfl⟩
    obtain ⟨P,hP,hxP⟩ := Set.mem_iUnion₂.mp hx
    by_cases h : Exceptional w.f P
    · obtain ⟨Q,hQ,hn,hcov⟩ := lost P hP h
      exact rightOfSurviving Q hQ hn (hcov ⟨x,hxP,rfl⟩)
    exact rightOfSurviving P hP h ⟨x,hxP,rfl⟩
  · rintro z ⟨y,hy,rfl⟩
    obtain ⟨Q,hQ,hyQ⟩ := Set.mem_iUnion₂.mp hy
    let P := Directed.preceding w Q
    let J := Directed.overPrime w Q
    have hp : P ∈ D.support := Finsupp.mem_support_iff.mpr
      (by rw [← hD J P Q rfl (Directed.overPrime_eq w Q)]; exact Finsupp.mem_support_iff.mp hQ)
    have he : w.f.f P.val = w.g.f Q.val := by
      change (w.a.f ≫ w.f.f) J.val = _
      rw [w.comm,Scheme.Hom.comp_apply,Directed.overPrime_eq w Q]
    have e := matchedPrimeLocus w P Q he
    have hz : w.g.f y ∈ w.f.f '' P.locus := e.symm ▸ ⟨y,hyQ,rfl⟩
    exact Set.image_mono (fun x hx => Set.mem_iUnion₂.mpr ⟨P,hp,hx⟩) hz

private theorem lostPrimeMeetsOwnSide {C D E : Divisor s.X}
    (hfac : QFactorial s.X) (hx : IsNormal s.X.S) (hC : 0 ≤ C)
    (hCr : RationalDiv C) (hCA : Ample w.f.f C) (hCE : C = D+E)
    (hdis : Disjoint (support D) (support E)) :
    ∀ P ∈ D.support, Exceptional w.f P →
      ∃ Q ∈ D.support, ¬ Exceptional w.f Q ∧ w.f.f '' P.locus ⊆ w.f.f '' Q.locus := by
  intro P hP hex
  have hpa := exceptionalAntiampleness w.f w.cf hx hfac w.rank P hex
  obtain ⟨Q,hQ,hQne,hcov,hmeet⟩ := survivingPrime hfac hx w.f w.cf w.rank P hex hpa C hC hCr hCA
  refine ⟨Q,Finsupp.mem_support_iff.mpr ?_,hQne,hcov⟩
  intro h0
  have hEq : Q ∈ E.support := Finsupp.mem_support_iff.mpr (by
    have hz := Finsupp.mem_support_iff.mp hQ
    rwa [hCE,Finsupp.add_apply,h0,zero_add] at hz)
  obtain ⟨x,hxP,hxQ⟩ := hmeet
  exact Set.disjoint_left.mp hdis (Set.mem_iUnion₂.mpr ⟨P,hP,hxP⟩)
    (Set.mem_iUnion₂.mpr ⟨Q,hEq,hxQ⟩)

private theorem samePrimeOfMem {P Q : Prime X} (h : P.val ∈ Q.locus) : P = Q := by
  have hle : P.val ≤ Q.val := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr h)
  by_contra hn
  have ht := lt_of_le_not_ge hle (fun hge => hn (Subtype.ext (((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq)))
  have hc := Order.coheight_strictAnti ht (show Order.coheight Q.val < ⊤ by simp [Q.property])
  rw [Q.property,P.property] at hc
  exact (lt_irrefl _ hc)

private theorem primeSupportedIffUnit {C B : Divisor X} (h : support C = FloorLocus B)
    (P : Prime X) : C P ≠ 0 ↔ B P = 1 := by
  constructor
  · intro hp
    have he : P.val ∈ FloorLocus B := h ▸ Set.mem_iUnion₂.mpr
      ⟨P,Finsupp.mem_support_iff.mpr hp,subset_closure rfl⟩
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp he
    rwa [samePrimeOfMem hPQ]
  · intro hp
    have he : P.val ∈ support C := h.symm ▸ Set.mem_iUnion₂.mpr ⟨P,hp,subset_closure rfl⟩
    obtain ⟨Q,hQ,hPQ⟩ := Set.mem_iUnion₂.mp he
    rw [samePrimeOfMem hPQ]
    exact Finsupp.mem_support_iff.mp hQ

private theorem supportAddNonnegative {D E : Divisor X}
    (hD : 0 ≤ D) (hE : 0 ≤ E) : support (D+E) = support D ∪ support E := by
  ext x
  simp only [support,Set.mem_iUnion,Set.mem_union,Finsupp.mem_support_iff,Finsupp.add_apply]
  constructor
  · rintro ⟨P,hP,hx⟩
    by_cases he : D P = 0
    · exact .inr ⟨P,by simpa [he] using hP,hx⟩
    · exact .inl ⟨P,he,hx⟩
  · rintro (⟨P,hP,hx⟩|⟨P,hP,hx⟩)
    · exact ⟨P,Finsupp.mem_support_iff.mpr (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hD P) hP.symm) (hE P)).ne',hx⟩
    · exact ⟨P,Finsupp.mem_support_iff.mpr (add_pos_of_nonneg_of_pos (hD P) (lt_of_le_of_ne (hE P) hP.symm)).ne',hx⟩

set_option maxHeartbeats 3000000 in
include w in
theorem carrySplitBoundary (hp : p.Prime) (hu : 0 < u)
    (hin : InScope p s.X) (S : SplitBoundaryState s) : Nonempty (SplitBoundaryState t) := by
  let φ := mapOfWall w
  have hx := s.pair.1.2.1.1
  have hy := t.pair.1.2.1.1
  let B' := t.B
  have hB' := w.boundary
  have hrange : InScope p t.X := ⟨hin.1,by rw [← dimensionOfModification w.b,dimensionOfModification w.a]; exact hin.2⟩
  have hGood := Directed.targetStratumAvoidsWall hp hin hrange w hu
  obtain ⟨D,E,hD,hE,hFD,hGE,hCeq⟩ := splitDivisorSupport S.nonneg S.split.1 S.split.2.1
    S.split.2.2.1 (S.cover.trans S.floor.symm)
  obtain ⟨D',hD',_⟩ := transformUnique hx φ D
  obtain ⟨E',hE',_⟩ := transformUnique hx φ E
  let C' := D'+E'
  have hD'0 := Directed.transform_nonneg φ hD' hD
  have hE'0 := Directed.transform_nonneg φ hE' hE
  have hC' : TransformsTo φ S.C C' := by
    rw [hCeq]
    intro J P Q hP hQ
    simp only [C',Finsupp.add_apply,hD' J P Q hP hQ,hE' J P Q hP hQ]
  have hC'0 : 0 ≤ C' := add_nonneg hD'0 hE'0
  have hrat (L : Divisor s.X) (L' : Divisor t.X) (he : TransformsTo φ L L')
      (hr : RationalDiv L) : RationalDiv L' := fun Q => by
    rw [he (Directed.overPrime w Q) (Directed.preceding w Q) Q rfl (Directed.overPrime_eq w Q)]
    exact hr _
  have hco (Q : Prime t.X) : C' Q ≠ 0 ↔ B' Q = 1 := by
    let P := Directed.preceding w Q
    rw [hC' (Directed.overPrime w Q) P Q rfl (Directed.overPrime_eq w Q),
      hB' (Directed.overPrime w Q) P Q rfl (Directed.overPrime_eq w Q)]
    exact primeSupportedIffUnit S.floor P
  have hFloor : support C' = FloorLocus B' := by
    ext x
    simp only [support,FloorLocus,Set.mem_iUnion,Finsupp.mem_support_iff,hco]
    rfl
  have hUnitD (Q : Prime t.X) (hQ : Q ∈ D'.support) : B' Q = 1 := by
    apply (hco Q).mp
    exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hD'0 Q)
      (Finsupp.mem_support_iff.mp hQ).symm) (hE'0 Q)).ne'
  have hUnitE (Q : Prime t.X) (hQ : Q ∈ E'.support) : B' Q = 1 := by
    apply (hco Q).mp
    exact (add_pos_of_nonneg_of_pos (hD'0 Q) (lt_of_le_of_ne (hE'0 Q)
      (Finsupp.mem_support_iff.mp hQ).symm)).ne'
  have hdis : Disjoint (support D) (support E) := by rw [hFD,hGE]; exact S.split.2.2.1
  have hdis' := disjointAfterWall w hD' hE' hdis hUnitD hUnitE hGood
  have htrK := transformsWallCanonical w
  have hAdjoint : TransformsTo φ (s.K+s.B) (t.K+B') := by
    intro J P Q hJ hQ
    rw [Finsupp.add_apply,Finsupp.add_apply,htrK J P Q hJ hQ]
    exact congrArg (s.K P + ·) (hB' J P Q hJ hQ)
  have hNegC : TransformsTo φ (-S.C) (-C') := by
    intro J P Q hJ hQ
    simp only [Finsupp.neg_apply,hC' J P Q hJ hQ]
  have hR := (transportRelation hx φ (realOfQRel S.adjoint) hAdjoint hNegC).1
  have hCAmple : Ample w.f.f S.C := Directed.ample_change s.proj hx s.fac w.f w.left w.neg
    ((realOfQRel S.adjoint).congrDiff (by abel))
  have hCR := ratOfQC S.cartier
  have hF' := wallSupportImages w hD'
    (lostPrimeMeetsOwnSide w s.fac hx S.nonneg hCR hCAmple hCeq hdis)
  have hG' := wallSupportImages w hE'
    (lostPrimeMeetsOwnSide w s.fac hx S.nonneg hCR hCAmple (hCeq.trans (add_comm _ _)) hdis.symm)
  have hcover : support D' ∪ support E' = FloorLocus B' :=
    (supportAddNonnegative hD'0 hE'0).symm.trans hFloor
  have heq {A : Set s.X.S} {B : Set t.X.S} (h : w.f.f '' A = w.g.f '' B) :
      s.π '' A = t.π '' B := by
    rw [← w.left,← w.right]
    change (w.q ∘ w.f.f) '' A = (w.q ∘ w.g.f) '' B
    rw [Set.image_comp,Set.image_comp,h]
  have hsplit : SplitSupport t.π (support D') (support E') := by
    refine ⟨isClosedDivisorSupport _,isClosedDivisorSupport _,hdis',?_⟩
    rw [← heq hF',← heq hG',hFD,hGE]
    exact S.split.2.2.2
  have hRatC := hrat _ _ hC' hCR
  have hRatB := hrat _ _ hB' S.rational
  have hRatNeg : RationalDiv (-C') := fun Q => by
    obtain ⟨r,hr⟩ := hRatC Q
    exact ⟨-r,by rw [Finsupp.neg_apply,hr,Rat.cast_neg]⟩
  have htrCon := Bounded.Marked.transportedContraction φ hx S.contraction
  exact ⟨⟨hRatB,htrCon,C',hC'0,qcOfRat t.fac hRatC,hFloor,
    qRelOfReal (ratAdd (ratOfCanonical t.pair.1.2.1.2.1) hRatB) hRatNeg hR,
    support D',support E',hsplit,hcover⟩⟩

end BCHM.BPF
end
