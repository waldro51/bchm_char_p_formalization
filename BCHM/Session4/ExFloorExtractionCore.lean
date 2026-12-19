module

public import BCHM.Types.Effective
import BCHM.Session4.ExMarkedModification
import BCHM.Session4.Display
public import BCHM.Session4.ExFloorProgramCore
import BCHM.Session4.DirRepresentative
import BCHM.Session4.DirRestart
import BCHM.ExceptionalSteps
import BCHM.Session5.Ample
import BCHM.Session5.Twists
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import BCHM.Session4.ExPullback
import BCHM.Session4.Negativity
import BCHM.Session2.DilutionDescent
import BCHM.Session2.ResolutionStalk
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {K B : Divisor X}
  {a : Modification W X} {L G H : Divisor W}

private theorem graphCrepant (h : SubPair K B) (hw : IsNormal W.S)
    (hg : PullsTo a (K+B) (L+G)) (φ : BirationalContraction a.f)
    (b : Modification φ.Y X) (he : b.f = φ.ρ) {J : Divisor φ.Y}
    (hj : PullsTo b (K+B) J) (E : Prime φ.W) (P : Prime W) (hP : φ.a.f E.val = P.val) :
    PullbackCoeff φ.b J E ((L+G) P) := by
  let c := composeModification φ.a a
  have hcomm : φ.b.f ≫ b.f = c.f := by rw [he]; exact φ.overBase.symm
  apply (pullCoeffComposite hcomm h.1 φ.normal h.2.2 hj E _).mpr
  apply (pullCoeffComposite (a := a) (b := φ.a) (c := c) rfl h.1 hw h.2.2 hg E _).mp
  obtain ⟨D,hD,_,hp⟩ := pullbackExists hw φ.normalW φ.a _ (pullRCartier a h.1 hw h.2.2 hg)
  rw [← hp P E hP]
  exact hD E

/-- Recover the requested crepant extraction from a floor-supported strict
model of the display. Zero-error places survive the program. -/
theorem recoverFloorExtraction (h : KltPair K B) (F : Finset (Place X))
    (hw : IsNormal W.S) (hl : PushesTo a L K) (hh : PushesTo a H B)
    (hg : PullsTo a (K+B) (L+G)) (hle : G ≤ H)
    (hkeep : ∀ v ∈ F, ∃ P : Prime W, H P = G P ∧ ∀ t, ord P (a.pull t) = v.value t)
    (honly : ∀ P, Exceptional a P → H P = G P → ∃ v ∈ F, ∀ t, ord P (a.pull t) = v.value t)
    (φ : BirationalContraction a.f) (hmodel : StrictDlt φ L H (H-G)) :
    ∃ (Y : Variety k) (b : Modification Y X) (L' H' : Divisor Y),
      QFactorial Y ∧ KltPair L' H' ∧ PushesTo b L' K ∧ PushesTo b H' B ∧
      PullsTo b (K+B) (L'+H') ∧ Extracts b F := by
  have hx := h.1.1
  obtain ⟨hfac,M,D,hdlt,hm,hd,hn,_,hLoss⟩ := hmodel
  let b := factorModification (composeModification φ.a a) φ.b φ.ρ φ.projective φ.overBase.symm
  have hbase (E : Prime φ.W) : a.f (φ.a.f E.val) = b.f (φ.b.f E.val) :=
    congrArg (fun f : φ.W.S ⟶ X.S => f E.val) φ.overBase
  have hK := pushesStrictOverOriginal a φ b rfl hm hl
  have hB := pushesStrictOverOriginal a φ b rfl hd hh
  obtain ⟨J,hj,hJ,hj'⟩ := pullbackExists hx φ.normal b _ h.1.2.2
  have hgraph := graphCrepant h.1 hw hg φ b rfl hj
  have hcoeff (E : Prime φ.W) (P : Prime W) (Q : Prime φ.Y)
      (hP : φ.a.f E.val = P.val) (hQ : φ.b.f E.val = Q.val) : (L+G) P = J Q := by
    obtain ⟨N,hN,_,hN'⟩ := pullbackExists φ.normal φ.normalW φ.b _ hJ
    exact ((hgraph E P hP).unique (hN E) φ.normal).trans (hN' Q E hQ)
  have hcmp : J ≤ M+D := by
    intro Q
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime W := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
    rw [← hcoeff E P Q rfl hE,Finsupp.add_apply,Finsupp.add_apply,hm E P Q rfl hE,hd E P Q rfl hE]
    exact add_le_add_right (hle P) _
  have hident : M+D = J := by
    apply le_antisymm _ hcmp
    apply sub_nonpos.mp
    apply nefNonpositive b hx φ.normal
    · apply (nefCurveCriterion b.f b.projective φ.normal _ (realSub hn.1 hJ)).mpr
      intro C hv
      rw [degreeSub φ.normal C hn.1 hJ,degreePullConstant b hx φ.normal C hv h.1.2.2 hj,sub_zero]
      exact (nefCurveCriterion φ.ρ φ.projective φ.normal _ hn.1).mp hn C hv
    · intro P Q hQ
      simp [hK P Q hQ,hB P Q hQ,hj' P Q hQ]
  have hord (E : Prime φ.W) (P : Prime W) (Q : Prime φ.Y)
      (hP : φ.a.f E.val = P.val) (hQ : φ.b.f E.val = Q.val) (t : X.F) :
      ord Q (b.pull t) = ord P (a.pull t) := by
    rw [← φ.b.ord_pull φ.normal φ.normalW E Q hQ,← φ.a.ord_pull hw φ.normalW E P hP,
      b.pull_comp φ.b (composeModification φ.a a) φ.overBase.symm]
    rfl
  have hPull : PullsTo b (K+B) (M+D) := by rwa [hident]
  have hSub : SubPair M D := ⟨φ.normal,hdlt.1.2.1.2.1,hn.1⟩
  have hKlt := (Dilution.kltCrepant b h.1 hSub hK hPull).mp h.2.2
  refine ⟨φ.Y,b,M,D,hfac,⟨hSub,hdlt.1.1,hKlt⟩,hK,hB,hPull,?_,?_⟩
  · intro v hv
    obtain ⟨P,hP,hvP⟩ := hkeep v hv
    obtain ⟨E,hE⟩ := (φ.a.primeOver hw P).exists
    have hc : Order.coheight (φ.b.f E.val) = 1 := by
      by_contra hex
      have hstrict := hLoss E P hE hex
      rw [Finsupp.sub_apply,hP,sub_self] at hstrict
      exact (lt_irrefl 0 hstrict)
    exact ⟨⟨_,hc⟩,fun t => (hord E P _ hE rfl t).trans (hvP t)⟩
  · intro Q hQ
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime W := ⟨_,φ.noExtraction E (by rw [hE,Q.property])⟩
    have hexc : Exceptional a P := by
      change Order.coheight (a.f (φ.a.f E.val)) ≠ 1
      rw [hbase,hE]
      exact hQ
    have hc := hcoeff E P Q rfl hE
    rw [← hident,Finsupp.add_apply,Finsupp.add_apply,hm E P Q rfl hE,hd E P Q rfl hE,
      add_right_inj] at hc
    obtain ⟨v,hv,hvP⟩ := honly P hexc hc.symm
    exact ⟨v,hv,fun t => (hord E P Q rfl hE t).trans (hvP t)⟩

/-- Exact extraction using only the prime-floor program. The shifted
program contracts unlisted positive errors and keeps the listed places. -/
theorem extractModelByFloorWith {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (h : KltPair K B) (F : Finset (Place X)) (hlow : ∀ v ∈ F, LowPlace K B v)
    (rules : ∀ start : Stage X,
      topologicalKrullDim start.X.S = topologicalKrullDim X.S → FloorProgramInput p start) :
    ∃ (Y : Variety k) (b : Modification Y X) (L' H' : Divisor Y),
      QFactorial Y ∧ KltPair L' H' ∧ PushesTo b L' K ∧ PushesTo b H' B ∧
      PullsTo b (K+B) (L'+H') ∧ Extracts b F := by
  obtain ⟨V,a,L,G,H,J,hfac,hDlt,hL,hH,hG,hGH,hFloor,hkeep,honly,hJ,hJe,hJa,hJs⟩ :=
    displayBoundaryOnFloor hp h F hlow
  have hx := h.1.1
  have hv := hDlt.1.2.1.1
  have hR : InRange p V := ⟨hr.1,by rw [dimensionOfModification a]; exact hr.2⟩
  let N := H-G
  have hN : 0 ≤ N := sub_nonneg.mpr hGH
  have hGpush : PushesTo a G B := by
    intro P Q hP
    have hh := hG.pushesTo hx hv P Q hP
    rw [Finsupp.add_apply,Finsupp.add_apply,hL P Q hP] at hh
    exact add_left_cancel hh
  have hNEx (Q : Prime V) (hQ : N Q ≠ 0) : Exceptional a Q := by
    by_contra hn
    let P : Prime X := ⟨a.f Q.val,Classical.not_not.mp hn⟩
    exact hQ (by simp [N,hH P Q rfl,hGpush P Q rfl])
  obtain ⟨C,m,v,hm,hvPos,hC,hCa,hCRel,hUpper,hDil⟩ :=
    ExceptionalSteps.dltFloorScaling hp L H hDlt hfac J hJ hJa
  let J₀ := m • J
  let I := {Q : Prime V // Q ∈ J.support}
  have hWeight (i : I) : 0 < J₀ i.val := by
    change 0 < (m • J) i.val
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr hm) ((hJe i.val).lt_of_ne (Finsupp.mem_support_iff.mp i.property).symm)
  obtain ⟨ε,hε,hReserve⟩ := ExceptionalSteps.reserve (fun i : I => N i.val) (fun i => J₀ i.val) hWeight
  obtain ⟨δ,hδ,hδv⟩ := exists_between (lt_min hε (Rat.cast_pos.mpr hvPos))
  have hδ₀ := hδv.trans_le (min_le_left _ _)
  have hδv₀ := hδv.trans_le (min_le_right _ _)
  have hReserve₀ (Q : Prime V) (hQ : 0 < N Q) : δ*J₀ Q < N Q := by
    let i : I := ⟨Q,Finsupp.mem_support_iff.mpr ((hJs Q).mpr (hNEx Q hQ.ne'))⟩
    have hlt : ε < N i.val / J₀ i.val := hReserve {i} _ ⟨i,Set.mem_singleton _,hQ⟩ <| by
      intro j hj
      rw [Set.mem_singleton_iff] at hj
      subst j
      rw [div_mul_cancel₀ _ (hWeight i).ne',sub_self]
    exact (lt_div_iff₀ (hWeight i)).mp (hδ₀.trans hlt)
  let start : Stage X := ⟨V,a.f,a.projective,hfac,L,H+δ • C,C,(hDil δ hδ.le hδv₀.le).1⟩
  have hRaw : start.D-δ • start.C = L+H := by
    change L+(H+δ • C)-δ • C = L+H
    abel
  have hNum : NumEq a.f (start.D-δ • start.C) N := by
    rw [hRaw,NumEq,show L+H-N = L+G by dsimp [N]; abel]
    exact ⟨realCartierOfFactorial hfac _,fun D hD => degreePullConstant a hx hv D hD h.1.2.2 hG⟩
  have hFloor₀ (P : Prime V) (hP : N P ≠ 0) : start.B P = 1 := by
    change (H+δ • C) P = 1
    exact ((hDil δ hδ.le hδv₀.le).2 P).mpr (hFloor P (sub_pos.mp ((hN P).lt_of_ne hP.symm)))
  let upper := (v:ℝ)-δ
  have hUpper₀ : 0 < upper := sub_pos.mpr hδv₀
  have hUpperEq : start.D+upper • start.C = L+H+(v:ℝ) • C := by
    change L+(H+δ • C)+upper • C = _
    rw [add_assoc,add_assoc H,← add_smul,show δ+upper = (v:ℝ) by unfold upper; ring,← add_assoc]
  have hUpperNef : Nef start.π (start.D+upper • start.C) := hUpperEq.symm ▸ Session5.nefOfAmple hUpper
  have hLimit (u : ℝ) (hu : u ∈ Set.Icc 0 upper) :
      Dlt start.K (start.B+u • start.C) ∧ AmpleFraction start.π (start.B+u • start.C) := by
    have hlow : δ ≤ δ+u := le_add_of_nonneg_right hu.1
    have hhi : δ+u ≤ (v:ℝ) := by
      have hh : u ≤ (v:ℝ)-δ := hu.2
      linarith only [hh]
    have hf' := hDil (δ+u) (hδ.le.trans hlow) hhi
    change Dlt L ((H+δ • C)+u • C) ∧ AmpleFraction a.f ((H+δ • C)+u • C)
    rw [add_assoc,← add_smul]
    exact ⟨hf'.1, ExceptionalSteps.shiftedAmpleFraction H C hDlt.1.1 hC hCa hδ hlow hf'.2⟩
  have hControl : 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ε • C ≤ Fraction start.B :=
    ⟨hC,δ,hδ,ExceptionalSteps.shiftedFraction H C hDlt.1.1 hC hδ le_rfl (hDil δ hδ.le hδv₀.le).2⟩
  obtain ⟨φ,L',B',C',_,hFac,hDlt',htL,htB,htC,_,hNef,hNeg,hLoss⟩ :=
    shiftedFloorProgramWith start hR (rules start (dimensionOfModification a))
      N δ hδ.le hN hNum hFloor₀ upper hUpper₀ hUpperNef hControl hLimit
  let H' := B'-δ • C'
  have hB' : B' = H'+δ • C' := by dsimp [H']; abel
  have htH : TransformsTo φ H H' := by
    intro E P Q hP hQ
    have hB₀ := htB E P Q hP hQ
    change B' Q = (H+δ • C) P at hB₀
    have hC₀ : C' Q = C P := htC E P Q hP hQ
    simp only [H',Finsupp.sub_apply,hB₀,Finsupp.add_apply,Finsupp.smul_apply,hC₀,
      add_sub_cancel_right]
  have hH' := Directed.transform_nonneg φ htH hDlt.1.1
  have hC' := Directed.transform_nonneg φ htC hC
  have hBraw : Dlt L' H' := Directed.dlt_lower hDlt' (realCartierOfFactorial hFac _) hH'
    (hB'.symm ▸ le_add_of_nonneg_right (smul_nonneg hδ.le hC'))
  let b := factorModification (composeModification φ.a a) φ.b φ.ρ φ.projective φ.overBase.symm
  have hPushL := pushesStrictOverOriginal a φ b rfl htL hL
  have hPushH := pushesStrictOverOriginal a φ b rfl htH hH
  obtain ⟨D,hD,hDr,_⟩ := pullbackExists hx φ.normal b (K+B) h.1.2.2
  have htD := transformsOriginalPullback a φ b rfl hx hv h.1.2.2 hG hD
  have htErr : TransformsTo φ N (L'+H'-D) := by
    intro E P Q hP hQ
    have htL' := htL E P Q hP hQ
    change L' Q = L P at htL'
    rw [Finsupp.sub_apply,Finsupp.add_apply,htL',htH E P Q hP hQ,htD E P Q hP hQ]
    change L P+H P-(L P+G P) = (H-G) P
    rw [Finsupp.sub_apply]
    ring
  obtain ⟨J',hJ',_⟩ := transformUnique hv φ J₀
  have htJNeg : TransformsTo φ (-J₀) (-J') := by
    intro E P Q hP hQ
    simp only [Finsupp.neg_apply,hJ' E P Q hP hQ]
  have hJRel : RelLinEq a.f C (-J₀) := by simpa only [J₀,smul_neg] using hCRel
  have hJRel' := (Session5.transportRelation hv φ hJRel htC htJNeg).1
  have hJEx (Q : Prime φ.Y) (hQ : J' Q ≠ 0) : Exceptional b Q := by
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime V := ⟨φ.a.f E.val,φ.noExtraction E (hE.symm ▸ Q.property)⟩
    have hP : J P ≠ 0 := by
      intro he
      exact hQ (by rw [hJ' E P Q rfl hE]; simp [J₀,he])
    have hCenter := sameOriginalCentre a φ b rfl E P Q rfl hE
    change Order.coheight (b.f Q.val) ≠ 1
    rw [← hCenter]
    exact (hJs P).mp hP
  have hSign : L'+H'-D-δ • J' ≤ 0 :=
    ExceptionalSteps.shiftedMarkedErrorSign h.1 φ.normal hFac L' H' D hPushL hPushH hD
      J' C' hJEx hJRel' δ (by rw [add_assoc,← hB']; exact hNef)
  have hErrN := Directed.transform_nonneg φ htErr hN
  have hIdent : L'+H' = D := sub_eq_zero.mp <| le_antisymm (fun Q => by
    by_contra! hQ
    obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
    let P : Prime V := ⟨φ.a.f E.val,φ.noExtraction E (hE.symm ▸ Q.property)⟩
    rw [htErr E P Q rfl hE] at hQ
    have hle := hSign Q
    rw [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply,
      htErr E P Q rfl hE,hJ' E P Q rfl hE] at hle
    exact (not_lt_of_ge (sub_nonpos.mp hle)) (hReserve₀ P hQ)) hErrN
  have hNefRaw : Nef φ.ρ (L'+H') := by
    rw [hIdent]
    exact (nefCurveCriterion _ φ.projective φ.normal _ hDr).mpr fun C hC => by
      rw [degreePullConstant b hx φ.normal C hC h.1.2.2 hD]
  have hRaw' : L'+B'-δ • C' = L'+H' := by rw [hB']; abel
  rw [hRaw,hRaw'] at hNeg
  exact recoverFloorExtraction h F hv hL hH hG hGH hkeep honly φ
    ⟨hFac,L',H',hBraw,htL,htH,hNefRaw,hNeg,hLoss⟩

end BCHM.Session4
end
end
