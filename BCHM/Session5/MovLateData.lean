module

public import BCHM.Session5.MovTilt
import BCHM.Session4.ExPullback
import BCHM.Session4.ExRestoreExtraction
import BCHM.Session5.DesErrors
import BCHM.Session5.DesModels
import BCHM.Session5.DesNef
import BCHM.Session5.DropBound
import BCHM.Session5.MovImage
import BCHM.Session5.Tilt
import BCHM.Session5.Twists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The crepant full adjoint shows that the marked component cannot
be contracted by a model of the tilt. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] {X Y U : Variety k}
    {π : X.S ⟶ U.S}

lemma modelContraction (hx : IsNormal X.S) (hp : Contraction π)
    (φ : BirationalContraction π) : Contraction φ.ρ := by
  have h := contractionComp (contractionOfModification φ.a hx) hp
  rw [φ.overBase] at h
  have hb := contractionOfModification φ.b φ.normal
  refine ⟨φ.projective,hp.2.1,?_,fun O => ?_⟩
  · intro u
    obtain ⟨w,hw⟩ := h.2.2.1 u
    exact ⟨φ.b.f w,hw⟩
  · have h₀ := h.2.2.2 O
    rw [Scheme.Hom.comp_app] at h₀
    have h₁ := (ConcreteCategory.isIso_iff_bijective _).mp h₀
    have h₂ := (ConcreteCategory.isIso_iff_bijective _).mp (hb.2.2.2 (φ.ρ ⁻¹ᵁ O))
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun x y e => h₁.1 ?_,fun t => ?_⟩
    · exact congrArg (φ.b.f.app _) e
    obtain ⟨s,hs⟩ := h₁.2 (φ.b.f.app _ t)
    exact ⟨s,h₂.1 hs⟩

lemma awayTransform (φ : BirationalContraction π) {H : Divisor X} {G : Divisor φ.Y}
    (ht : TransformsTo φ H G) {z : U.S} (ho : ∀ x, π x = z → x ∉ support H)
    (y : φ.Y.S) (hy : φ.ρ y = z) : y ∉ support G := by
  intro h
  obtain ⟨P,hP,h⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨E,hE,_⟩ := φ.b.primeOver φ.normal P
  let F : Prime X := ⟨_,φ.noExtraction E (by rw [hE,P.property])⟩
  have hf : H F ≠ 0 := (ht E F P rfl hE) ▸ Finsupp.mem_support_iff.mp hP
  have := isProper_of_isProjectiveMorphism _ φ.b.projective.1
  have hm : y ∈ φ.b.f '' closure ({E.val} : Set φ.W.S) := by
    apply closure_minimal _ (φ.b.f.isClosedMap _ isClosed_closure) h
    exact Set.singleton_subset_iff.mpr ⟨_,subset_closure rfl,hE⟩
  obtain ⟨w,hw,hw'⟩ := hm
  refine ho (φ.a.f w) ?_ (Set.mem_iUnion₂.mpr ⟨F,Finsupp.mem_support_iff.mpr hf,?_⟩)
  · rw [← Scheme.Hom.comp_apply,φ.overBase,Scheme.Hom.comp_apply,hw',hy]
  exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hw).map φ.a.f.continuous)

lemma shiftTransform (φ : BirationalContraction π)
    {B D : Divisor X} {G H : Divisor φ.Y} (h : TransformsTo φ B G)
    (h' : TransformsTo φ D H) (t : ℝ) : TransformsTo φ (B+t • D) (G+t • H) := by
  intro E F Q hF hQ
  rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    h E F Q hF hQ,h' E F Q hF hQ]

lemma keepFrame (hx : IsNormal X.S) (φ : BirationalContraction π)
    {D : Divisor X} {G : Divisor φ.Y} (h : TransformsTo φ D G)
    (he : RelLinEq π D 0) :
    RelLinEq φ.ρ G 0 ∧ ∃ L, PullsTo φ.a D L ∧ PullsTo φ.b G L := by
  obtain ⟨hr,M,hM,hN⟩ := Session5.transportRelation hx φ he h
    (show TransformsTo φ 0 0 from fun _ _ _ _ _ => rfl)
  rw [sub_zero] at hM hN
  exact ⟨hr,M,hM,hN⟩

variable [IsAlgClosed k]

lemma survival (hx : IsNormal X.S) (φ : BirationalContraction π)
    {D H : Divisor X} {D' H' : Divisor φ.Y} {S : Prime X} {E : Prime φ.W}
    (hE : φ.a.f E.val = S.val) (hr : RCartier D) (hneg : Negative φ D D')
    (h : TransformsTo φ D D') (ht : TransformsTo φ H H')
    (hoff : ∀ y, φ.ρ y = π S.val → y ∉ support H')
    (hc : 0 ≤ H) (c : ℝ) (hc' : 0 ≤ c)
    (he : RelLinEq π (D+c • H+(1/2:ℝ) • S.divisor) 0) :
    Order.coheight (φ.b.f E.val) = 1 := by
  by_contra hn
  have ht' : TransformsTo φ S.divisor 0 := by
    intro R F Q hF hQ
    have hne : S ≠ F := by
      rintro rfl
      have er := (φ.a.primeOver hx S).unique hE hF
      exact hn (by rw [er,hQ,Q.property])
    simp [Prime.divisor,hne]
  obtain ⟨_,M,hM,hM'⟩ := keepFrame hx φ
    (shiftTransform _ (shiftTransform _ h ht c) ht' (1/2)) he
  obtain ⟨d,e,hd,hd',hle,_⟩ := hneg.1.2 E
  have hz : φ.ρ (φ.b.f E.val) = π S.val := by
    rw [← Scheme.Hom.comp_apply,← φ.overBase,Scheme.Hom.comp_apply,hE]
  have h0 := pullAway φ.b E (hoff _ hz)
  have he' : M E = e := by
    simp only [smul_zero,add_zero] at hM'
    simpa using (hM' E).unique (hd'.add_smul h0 c) φ.normal
  have hs := hM.pushesTo hx φ.normalW S E hE
  have hd₀ : D S = d := by
    obtain ⟨N,hN,_,hN'⟩ := pullbackExists hx φ.normalW φ.a D hr
    rw [← hN' S E hE]
    exact (hN E).unique hd hx
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Prime.divisor,
    Finsupp.single_eq_same,hd₀,he'] at hs
  linarith [hle,mul_nonneg hc' (show 0 ≤ H S from hc S)]

end BCHM.NV.MovingPlace
end

/-! The crepant frame preserves the full pair, and subtraction of half
the displayed prime makes it klt. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y W U : Variety k}
    {K B : Divisor X} {v : Place X}

lemma Extraction.only (A : Extraction v) (h : BPF.OnlyPlace K B v)
    {L G : Divisor A.Y} (hL : IsCanonical L) (hl : PushesTo A.a L K)
    (hg : PullsTo A.a (K+B) (L+G)) (hw : IsNormal W.S)
    (a : Modification W A.Y) (E : Prime W) (he : a.f E.val = A.S.val) :
    BPF.OnlyPlace L G ⟨W,hw,a,E⟩ := by
  obtain ⟨_,hS,hplt,_⟩ := A.restore h hL hl hg
  have hd : LogDiscrepancy A.a K B A.S 0 := by
    refine ⟨L,hL,hl,?_⟩
    rw [show 1 + L A.S - 0 = L A.S+G A.S by rw [hS];ring,← Finsupp.add_apply]
    exact hg A.S
  refine ⟨hplt.1,?_,fun w hd' t => ?_⟩
  · exact (crepantDiscrepancy A.a a (chainMod a A.a) rfl hw K B L G h.1.2.1
      hplt.1.2.1 hl hg E 0).mpr (Session4.discrepancyOver (v := ⟨A.Y,A.normal,A.a,A.S⟩) h.1.2.1 hd a hw E he)
  obtain ⟨t,rfl⟩ := A.a.pull.surjective t
  have hw' := (crepantDiscrepancy A.a w.a (chainMod w.a A.a) rfl w.normal K B L G h.1.2.1
    hplt.1.2.1 hl hg w.E 0).mp hd'
  change ord E (a.pull (A.a.pull t)) = _
  rw [a.ord_pull A.normal hw E A.S he,A.displays]
  exact h.2.2 ⟨w.T,w.normal,chainMod w.a A.a,w.E⟩ hw' t

lemma lowerHalf (hq : QFactorial X) (h : BPF.OnlyPlace K B v)
    (Q : Prime X) (hQ : v.center = Q.val) :
    KltPair K (B-(1/2:ℝ) • Q.divisor) := by
  have hx := h.1.2.1.1
  let A : Extraction v := ⟨X,.identity X,hx,hq,Q,
    fun t => (v.a.ord_pull hx v.normal v.E Q hQ t).symm,fun E hE => (hE E.property).elim⟩
  have hp : PushesTo A.a K K := fun P E he => by rw [show E = P from Subtype.ext he]
  obtain ⟨_,he,hl,hlt,_⟩ := A.restore h h.1.2.1.2.1 hp (pullsIdentity hx h.1.2.1.2.2)
  change B Q = 1 at he
  change Plt K B at hl
  change ∀ E, E ≠ Q → B E < 1 at hlt
  refine kltUnderPlt hl hq ?_ ?_ ?_
  · intro E
    by_cases hE : E = Q
    · subst E; norm_num [Prime.divisor,he]
    simpa [Prime.divisor,Finsupp.single_apply,Ne.symm hE] using h.1.1 E
  · apply sub_le_self
    intro E
    simp [Prime.divisor,Finsupp.single_apply]
    split <;> norm_num
  · intro E
    by_cases hE : E = Q
    · subst E; norm_num [Prime.divisor,he]
    simpa [Prime.divisor,Finsupp.single_apply,Ne.symm hE] using hlt E hE

lemma shiftOnly {π : X.S ⟶ U.S} (φ : BirationalContraction π) (hq : QFactorial φ.Y)
    {K' B' : Divisor φ.Y} (E : Prime φ.W) (h : BPF.OnlyPlace K B ⟨φ.W,φ.normalW,φ.a,E⟩)
    (hK : IsCanonical K') (hk : TransformsTo φ K K')
    (hb : TransformsTo φ B B') (he : RelLinEq π (K+B) 0) :
    BPF.OnlyPlace K' B' ⟨φ.W,φ.normalW,φ.b,E⟩ :=
  (moveAdjoint φ hq E h hK hk hb (show TransformsTo φ 0 0 from fun _ _ _ _ _ => rfl) he
    (pullsZero _) (pullsZero _) le_rfl rfl).1

end BCHM.NV.MovingPlace
end

/-! The two adjoints on the model of the tilt, with the same positive
part and the same marked valuation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y Z U : Variety k}

lemma awayPull (hx : IsNormal X.S) (a : Modification Y X)
    {D : Divisor X} {G : Divisor Y} (h : PullsTo a D G)
    {y : Y.S} (ho : a.f y ∉ support D) : y ∉ support G := by
  intro hg
  obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp hg
  have hc : IsClosed (support D) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hm : a.f P.val ∉ support D := fun hh => ho
    (((specializes_iff_mem_closure.mpr h').map a.f.continuous).mem_closed hc hh)
  exact Finsupp.mem_support_iff.mp hP ((h P).unique (pullAway a P hm) hx)

lemma tracePrime {π : X.S ⟶ U.S} (hx : IsNormal X.S) (φ : BirationalContraction π)
    {S : Prime X} {E : Prime φ.W} {F : Prime φ.Y}
    (hE : φ.a.f E.val = S.val) (hF : φ.b.f E.val = F.val) :
    TransformsTo φ S.divisor F.divisor := by
  intro R Q P hQ hP
  have e : F = P ↔ S = Q := by
    constructor
    · rintro rfl
      have e := (φ.b.primeOver φ.normal F).unique hF hP
      exact Subtype.ext (hE.symm.trans ((congrArg _ (congrArg Subtype.val e)).trans hQ))
    · rintro rfl
      have e := (φ.a.primeOver hx S).unique hE hQ
      exact Subtype.ext (hF.symm.trans ((congrArg _ (congrArg Subtype.val e)).trans hP))
  simp only [Prime.divisor,Finsupp.single_apply,e]

variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s m η : ℝ} {S : PositivePart P s} {y : S.C.S} {J : Marked S m η y}
    {A : Extraction J.v}

structure Late (R : Tilt J A) where
  φ : BirationalContraction (A.a.f ≫ S.g)
  contraction : Contraction φ.ρ
  qfact : QFactorial φ.Y
  K : Divisor φ.Y
  B : Divisor φ.Y
  H : Divisor φ.Y
  L : Divisor φ.Y
  F : Prime φ.Y
  E : Prime φ.W
  mark : φ.a.f E.val = A.S.val
  lift : φ.b.f E.val = F.val
  klt : KltPair K B
  restored : KltPair K (B+(η+m*s) • H)
  nef : Nef φ.ρ (K+B)
  relative : RelLinEq φ.ρ (K+(B+(η+m*s) • H+(1/2:ℝ) • F.divisor)) 0
  corr : RelLinEq (φ.ρ ≫ S.b) (K+(B+(η+m*s) • H+(1/2:ℝ) • F.divisor)) (m • L)
  miss : ∀ x, φ.ρ x = y → x ∉ support H
  th : TransformsTo φ R.H H
  tl : TransformsTo φ R.L L
  pos : ∃ D, PullsTo φ.a R.L D ∧ PullsTo φ.b L D

set_option maxHeartbeats 3000000 in
lemma modelOfTilt (R : Tilt J A) (hm : 0 < m) (hη : 0 < η)
    (ho : ∀ x, S.g x = y → x ∉ support S.H)
    (φ : BirationalContraction (A.a.f ≫ S.g)) (hφ : LogTerminalModel φ R.K R.B) :
    Nonempty (Late R) := by
  obtain ⟨hq,K,B,hK,hk,hb,hB,hl,hneg,hn⟩ := hφ
  obtain ⟨H,hh,_⟩ := transformUnique A.normal φ R.H
  obtain ⟨L,hl',_⟩ := transformUnique A.normal φ R.L
  obtain ⟨E,hE,_⟩ := φ.a.primeOver A.normal A.S
  have hmiss : ∀ x, φ.ρ x = y → x ∉ support H :=
    awayTransform φ hh (fun x hx => awayPull S.φ.normal A.a R.hyp (ho _ hx))
  have hcy : (A.a.f ≫ S.g) A.S.val = y := by
    rw [Scheme.Hom.comp_apply,R.centre,J.marked]
  have hrel := (linearOnImage (show (A.a.f ≫ S.g) ≫ S.b = A.a.f ≫ S.φ.ρ by
      rw [Category.assoc,S.comp]) R.corrected).trans
    ((R.fibre.smul m).congrDiff (by rw [smul_zero]))
  have hd : TransformsTo φ (R.K+R.B) (K+B) := by
    simpa only [one_smul] using shiftTransform _ hk hb 1
  have hs := survival A.normal φ hE R.klt.1.2.2 hneg hd hh (by rw [hcy];exact hmiss)
    (fun E => (R.hyp E).nonneg S.φ.normal (modelEffective S))
    (η+m*s) (add_nonneg hη.le (mul_nonneg hm.le S.pos.le))
    (by simpa only [add_assoc] using hrel)
  let F : Prime φ.Y := ⟨_,hs⟩
  have hf : TransformsTo φ A.S.divisor F.divisor := tracePrime A.normal φ hE rfl
  let C := R.B+(η+m*s) • R.H+(1/2:ℝ) • A.S.divisor
  let C' := B+(η+m*s) • H+(1/2:ℝ) • F.divisor
  have ht : TransformsTo φ C C' := shiftTransform _ (shiftTransform _ hb hh _) hf _
  have ht' : TransformsTo φ (R.K+C) (K+C') := by
    simpa only [one_smul] using shiftTransform _ hk ht 1
  have hm' : TransformsTo φ (m • R.L) (m • L) := by
    intro D P Q hP hQ
    rw [Finsupp.smul_apply,Finsupp.smul_apply,hl' D P Q hP hQ]
  have hc : RelLinEq ((A.a.f ≫ S.g) ≫ S.b) (R.K+C) (m • R.L) := by
    rw [Category.assoc,S.comp];exact R.corrected
  have hc' : RelLinEq (φ.ρ ≫ S.b) (K+C') (m • L) :=
    (Session5.transportRelation A.normal (composeModel φ S.projective) hc ht' hm').1
  have hfull := A.only J.full R.klt.1.2.1 R.push R.crepant φ.normalW φ.a E hE
  have hfull' := shiftOnly φ hq E hfull hK hk ht hrel
  have hlow := lowerHalf hq hfull' F rfl
  unfold C' at hlow
  rw [add_sub_cancel_right] at hlow
  exact ⟨⟨φ,modelContraction A.normal (J.contracted A) φ,hq,K,B,H,L,F,E,hE,rfl,
    ⟨⟨φ.normal,hK,hneg.1.1⟩,hB,hl⟩,hlow,hn,(keepFrame A.normal φ ht' hrel).1,
    hc',hmiss,hh,hl',(keepFrame A.normal φ hl' R.fibre).2⟩⟩

end BCHM.NV.MovingPlace
end
