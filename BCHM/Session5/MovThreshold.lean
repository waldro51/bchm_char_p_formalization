module

public import BCHM.Session4.SolePlace
public import BCHM.Session5.DesMargin
public import BCHM.Session5.MovCompare
import BCHM.Bridge
import BCHM.Session4.DirAmple
import BCHM.Session5.Ample
import BCHM.Session5.DesNef
import BCHM.Session5.DescendTwists
import Mathlib.Tactic.Module

/-! A klt boundary with a fixed margin on the moving models. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y T U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

lemma kltLe {K A B : Divisor X} (h : SubPair K B)
    (hk : Klt K A) (hle : B ≤ A) : Klt K B := by
  intro T ht a
  obtain ⟨L,hL,hl,he⟩ := hk T ht a
  obtain ⟨D,hd,_⟩ := pullbackExists h.1 ht a _ h.2.2
  refine ⟨L,hL,hl,fun E => ?_⟩
  obtain ⟨d,hd',hlt⟩ := he E
  have hnon := (hd'.add_smul (hd E) (-1)).nonneg h.1
    (by rw [neg_one_smul,← sub_eq_add_neg,sub_nonneg]; exact add_le_add le_rfl hle)
  exact ⟨D E,hd E,by linarith⟩

lemma effectiveH {P : LimitProblem π ζ} {t : ℝ} (T : PositivePart P t) : 0 ≤ T.H := by
  intro Q
  obtain ⟨E,hE,_⟩ := T.φ.b.primeOver T.φ.normal Q
  let R : Prime X := ⟨_,T.φ.noExtraction E (by rw [hE]; exact Q.property)⟩
  rw [T.th E R Q rfl hE]
  exact P.effH R

set_option maxHeartbeats 1200000 in
theorem modelBoundary {p : ℕ} [CharP k p] (hp : p.Prime)
    {P : LimitProblem π ζ} {t : ℝ} (T : PositivePart P t)
    {η : ℝ} (hη : 0 < η) (hm : (3*η) • P.H ≤ P.B)
    (hb : Big π (P.B - (3*η) • P.H)) :
    ∃ K Δ A, TransformsTo T.φ P.K K ∧ KltPair K Δ ∧ (2*η) • T.H ≤ Δ ∧ Ample T.φ.ρ A ∧
      RelLinEq T.φ.ρ (K + Δ + A + (η/t) • (T.D + t • T.H)) ((1+η/t) • T.D) := by
  obtain ⟨hf,K,B,hK,htK,htB,hB,hk,_⟩ := T.model
  let R := B - t • T.H - (3*η) • T.H
  have hr : TransformsTo T.φ (P.B - (3*η) • P.H) R := by
    intro E J Q hJ hQ
    simp only [R,Finsupp.sub_apply,Finsupp.smul_apply,htB E J Q hJ hQ,T.th E J Q hJ hQ,
      Finsupp.add_apply,add_sub_cancel_right]
  have he : 0 ≤ R := by
    intro Q
    obtain ⟨E,hE,_⟩ := T.φ.b.primeOver T.φ.normal Q
    let J : Prime X := ⟨_,T.φ.noExtraction E (by rw [hE]; exact Q.property)⟩
    rw [hr E J Q rfl hE]
    exact (sub_nonneg.mpr hm) J
  obtain ⟨A,ha,hA⟩ := bigTransform P.projective P.normal T.φ _ _ hb hr
  let M := R-A
  have hM : 0 ≤ M := sub_nonneg.mpr hA
  obtain ⟨ε,hε,hsmall⟩ := kltSmallAddition hp K B M
    ⟨⟨T.φ.normal,hK,realCartierOfFactorial hf _⟩,hB,hk⟩ (realCartierOfFactorial hf _) hM
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  let Δ := (2*η) • T.H + ((1-δ) • R + δ • M)
  have hΔ : (2*η) • T.H ≤ Δ := le_add_of_nonneg_right
    (add_nonneg (smul_nonneg (sub_nonneg.mpr (min_le_right _ _)) he) (smul_nonneg hδ.le hM))
  have hh := effectiveH T
  have heq : Δ + δ • A = B - t • T.H - η • T.H := by unfold Δ M R; module
  have hle : Δ ≤ B + δ • M := by
    have hdiff : B + δ • M - Δ = (t+η) • T.H + δ • R := by unfold Δ R; module
    apply sub_nonneg.mp
    rw [hdiff]
    exact add_nonneg (smul_nonneg (add_pos T.pos hη).le hh) (smul_nonneg hδ.le he)
  have hsp : SubPair K Δ := ⟨T.φ.normal,hK,realCartierOfFactorial hf _⟩
  refine ⟨K,Δ,δ • A,htK,⟨hsp,(smul_nonneg (by positivity : 0 ≤ 2*η) hh).trans hΔ,
    kltLe hsp (hsmall δ hδ.le (min_le_left _ _)).2.2 hle⟩,hΔ,scalePositive ha hδ,?_⟩
  have ht : TransformsTo T.φ (P.K+P.B) (K+(B-t • T.H)) := by
    intro E J Q hJ hQ
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,htB E J Q hJ hQ,T.th E J Q hJ hQ,
      htK E J Q hJ hQ,Finsupp.add_apply,add_sub_cancel_right]
  apply (Session5.transportRelation P.normal T.φ P.adjoint ht T.td).1.congrDiff
  rw [add_assoc K Δ,heq,smul_add,← mul_smul,div_mul_cancel₀ η T.pos.ne']
  module

end BCHM.NV.MovingPlace
end

/-! A relative ample perturbation and a unique minimizing prime. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k}
variable {π : X.S ⟶ U.S}

lemma overBase (q : Modification W X) (hπ : ProjectiveOver π) :
    ProjectiveOver (q.f ≫ π) :=
  ⟨IsProjectiveMorphism.comp q.projective.1 hπ.1,
    by rw [Category.assoc,hπ.2,q.projective.2]⟩

set_option maxHeartbeats 1000000 in
theorem exceptionalCorrection (hπ : ProjectiveOver π) (q : Modification W X)
    (hx : IsNormal X.S) (hq : QFactorial X) (hw : IsNormal W.S)
    {A : Divisor X} {G D : Divisor W} (ha : Ample π A)
    (hG : PullsTo q A G) (hd : ∀ P, D P < 1) :
    ∃ C, 0 ≤ C ∧ Ample (q.f ≫ π) (G-C) ∧ (∀ P, (D+C) P < 1) ∧
      ∀ P ∈ C.support, Exceptional q P := by
  have hp := overBase q hπ
  obtain ⟨R,hr,_⟩ := effectiveAmple hw hp
  have har := ampleOfCartier hr
  obtain ⟨B,hB,_⟩ := pushforwardUnique q hx hw R
  have hb := realCartierOfFactorial hq B
  obtain ⟨T,hT,_,ht⟩ := pullbackExists hx hw q B hb
  have hrq : Nef q.f R := by
    apply (nefCurveCriterion q.f q.projective hw _ (ampleReal har)).mpr
    intro C hc
    exact (nefCurveCriterion _ hp hw _ (ampleReal har)).mp
      (Session5.nefOfAmple har) C (fun x y => congrArg π (hc x y))
  have hV := sub_nonneg.mpr (boundByPullback q hx hw hb hT hrq le_rfl hB)
  obtain ⟨ε,hε,he⟩ := ampleOpen π hπ hx _ _ ha hb
  obtain ⟨s,hs,hD⟩ := Session3.upperPerturbation D (T-R)
  obtain ⟨δ,hδ,hδε⟩ := exists_between (lt_min hε hs)
  refine ⟨δ • (T-R),smul_nonneg hδ.le hV,?_,?_,?_⟩
  · have hneg := he (-δ) (by rw [abs_neg,abs_of_pos hδ]; exact (lt_min_iff.mp hδε).1)
    have hn := nefAlong q hx hw (q.f ≫ π) hp π hπ (𝟙 _) (Category.comp_id _)
      (Session5.nefOfAmple hneg) (pullbackLinear q _ _ _ _ hG hT (-δ))
    have h := ampleAddNef _ hp hw _ _ (scalePositive har hδ) hn
    convert h using 1
    module
  · intro P
    change D P + δ * (T-R) P < 1
    exact lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (lt_min_iff.mp hδε).2.le (hV P))) (hD P (hd P))
  · intro P hp he
    let Q : Prime X := ⟨_,he⟩
    apply Finsupp.mem_support_iff.mp hp
    rw [Finsupp.smul_apply,Finsupp.sub_apply,ht Q P rfl,hB Q P rfl,sub_self,smul_zero]

lemma primeNonneg (P : Prime W) : 0 ≤ P.divisor := by
  intro Q
  simp only [Prime.divisor,Finsupp.zero_apply,Finsupp.single_apply]
  split <;> norm_num

theorem threshold {D F : Divisor W} (hd : ∀ P, D P < 1) (hf : 0 ≤ F)
    (hne : F.support.Nonempty) :
    ∃ (P : Prime W) (c : ℝ), 0 < F P ∧ 0 < c ∧ (D+c • F) P = 1 ∧
      ∀ Q, (D+c • F) Q ≤ 1 := by
  let r : Prime W → ℝ := fun Q => (1 - D Q)/F Q
  obtain ⟨P,hP,hmin⟩ := F.support.exists_min_image r hne
  have hp : 0 < F P := lt_of_le_of_ne (hf P) (Finsupp.mem_support_iff.mp hP).symm
  refine ⟨P,r P,hp,div_pos (sub_pos.mpr (hd P)) hp,?_,fun Q => ?_⟩
  · change D P + (1-D P)/F P * F P = 1
    rw [div_mul_cancel₀ _ hp.ne']
    linarith
  · change D Q + r P * F Q ≤ 1
    by_cases hq : Q ∈ F.support
    · have hq' : 0 < F Q := lt_of_le_of_ne (hf Q) (Finsupp.mem_support_iff.mp hq).symm
      have h : r P * F Q ≤ 1 - D Q := (le_div_iff₀ hq').mp (hmin Q hq)
      linarith
    · rw [Finsupp.notMem_support_iff.mp hq,mul_zero,add_zero]
      exact (hd Q).le

set_option maxHeartbeats 1000000 in
theorem uniqueThreshold (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hr : ∀ D : Divisor X, RCartier D)
    {D A F : Divisor X} (ha : Ample π A) (hd : ∀ P, D P < 1) (hf : 0 ≤ F)
    (hne : F.support.Nonempty) :
    ∃ (P : Prime X) (δ c : ℝ), 0 < F P ∧ 0 < δ ∧ 0 < c ∧
      Ample π (A-δ • P.divisor) ∧ (∀ Q, (D+δ • P.divisor+c • F) Q ≤ 1) ∧
      ∀ Q, (D+δ • P.divisor+c • F) Q = 1 ↔ Q = P := by
  obtain ⟨P,r,hP,hr',hp,hall⟩ := threshold hd hf hne
  obtain ⟨ε,hε,he⟩ := ampleOpen π hπ hx A _ ha (hr P.divisor)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hε (mul_pos hr' hP))
  let c := r - δ / F P
  have hc : 0 < c := sub_pos.mpr ((div_lt_iff₀ hP).mpr (lt_min_iff.mp hδ').2)
  have hc' : c < r := sub_lt_self r (div_pos hδ hP)
  have hp' : (D+δ • P.divisor+c • F) P = 1 := by
    simp only [Prime.divisor,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_eq_same,
      smul_eq_mul,c,sub_mul,div_mul_cancel₀ _ hP.ne'] at hp ⊢
    linarith
  have hlt (Q : Prime X) (hQ : Q ≠ P) : (D+δ • P.divisor+c • F) Q < 1 := by
    rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,Prime.divisor,
      Finsupp.single_eq_of_ne hQ,smul_zero,add_zero,Finsupp.smul_apply,smul_eq_mul]
    rcases lt_or_eq_of_le (show 0 ≤ F Q from hf Q) with hu|hu
    · exact lt_of_lt_of_le (add_lt_add_right (mul_lt_mul_of_pos_right hc' hu) _) (hall Q)
    · rw [← hu,mul_zero,add_zero]
      exact hd Q
  refine ⟨P,δ,c,hP,hδ,hc,?_,fun Q => ?_,fun Q => ⟨fun h => ?_,fun e => by rw [e,hp']⟩⟩
  · simpa only [neg_smul,← sub_eq_add_neg] using he (-δ)
      (by rw [abs_neg,abs_of_pos hδ]; exact (lt_min_iff.mp hδ').1)
  · by_cases h : Q = P
    · rw [h];exact hp'.le
    exact (hlt Q h).le
  · exact by_contra fun hne => (hlt Q hne).ne h

end BCHM.NV.MovingPlace
end

/-! Dilution above an SNC subboundary, and descent from its crepant model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W U : Variety k}
variable {π : X.S ⟶ U.S}

lemma lcLe {K A B : Divisor X} (h : SubPair K B)
    (hk : SubLC K A) (hle : B ≤ A) : SubLC K B := by
  refine ⟨h,fun T ht a E => ?_⟩
  obtain ⟨d,⟨L,hL,hl,hd⟩,hd'⟩ := hk.2 T ht a E
  obtain ⟨D,hD,_⟩ := pullbackExists h.1 ht a _ h.2.2
  have hnon := (hd.add_smul (hD E) (-1)).nonneg h.1
    (by rw [neg_one_smul,← sub_eq_add_neg,sub_nonneg]; exact add_le_add le_rfl hle)
  refine ⟨1+L E-D E,⟨L,hL,hl,by rw [sub_sub_cancel];exact hD E⟩,by linarith⟩

lemma lcInterior {K B J : Divisor X} (hx : IsNormal X.S)
    (hr : ∀ D : Divisor X, RCartier D) (he : 0 ≤ J)
    (h : SubLC K (B+ (2:ℝ) • J)) : Dilution.NoNewPlaces K B J := by
  rintro T ht a E ⟨L,hL,hl,hd⟩
  obtain ⟨d,⟨M,hM,hm,hc⟩,hd'⟩ := h.2 T ht a E
  have hML : M = L := (canonicalLift a hx ht K h.1.2.1).unique ⟨hM,hm⟩ ⟨hL,hl⟩
  subst M
  obtain ⟨D,hD,_⟩ := pullbackExists hx ht a J (hr J)
  have hde := (hD E).nonneg hx he
  have hs : K + (B+J) + (1:ℝ) • J = K + (B+(2:ℝ) • J) := by module
  have hc' := hd.add_smul (hD E) 1
  rw [hs] at hc'
  have hz : D E = 0 := by linarith [hc'.unique hc hx]
  have hs := hd.add_smul (hD E) (-1)
  rw [hz,show K + (B+J) + (-1:ℝ) • J = K+B by module] at hs
  exact ⟨L,hL,hl,by simpa only [mul_zero,add_zero] using hs⟩

set_option maxHeartbeats 1000000 in
theorem diluteSub {p : ℕ} [CharP k p] (hp : p.Prime) (hπ : ProjectiveOver π)
    {K B A : Divisor X} (h : SubLC K B) (hs : ∀ x, SNCAt B x) (ha : Ample π A) :
    ∃ J, 0 ≤ J ∧ RelLinEq π J A ∧ SubLC K (B+J) ∧ Dilution.NoNewPlaces K B J := by
  have hx := h.1.1
  have hr := Dilution.realCartierOnRegular hx (fun x => (hs x).1)
  have hsub (D : Divisor X) : SubPair K D := ⟨hx,h.1.2.1,hr _⟩
  let D := B ⊔ 0
  have hs' : ∀ x, SNCAt D x := by
    refine fun x => Session4.snc_of_subset D B ?_ x (hs x)
    intro P hP h0
    apply hP
    simp only [D,Finsupp.sup_apply,Finsupp.zero_apply,h0,sup_idem]
  have hl : SubLC K D := by
    refine (sncSubLC _ _ (hsub D) hs').mpr ?_
    intro P
    rw [show D = B ⊔ 0 from rfl,Finsupp.sup_apply,Finsupp.zero_apply]
    exact sup_le (h.bound P) zero_le_one
  have hd : Dlt K D := ⟨⟨le_sup_right,hl⟩,⊤,fun x _ => hs' x,
    fun _ _ _ _ _ => trivial⟩
  obtain ⟨J,he,hJ,_,_,hh⟩ := Dilution.dltPerturbation hp π hπ K D A hd
    (Directed.semiample_of_ample hx _ ha) 2 (by norm_num)
  have hle (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ (↑(2:ℚ):ℝ)) : SubLC K (B+t • J) :=
    lcLe (hsub _) (hh t ht ht').1.1.2 (add_le_add le_sup_left le_rfl)
  refine ⟨J,he,hJ,?_,lcInterior hx hr he (hle 2 (by norm_num) (by norm_num))⟩
  simpa using hle 1 zero_le_one (by norm_num)

lemma crepantDescent (q : Modification W X) (hx : IsNormal X.S) (hw : IsNormal W.S)
    {A B : Divisor X} {G D : Divisor W} (hg : PullsTo q A G)
    (hd : PushesTo q D B) (he : RelLinEq (q.f ≫ π) D G) :
    PullsTo q B D ∧ RelLinEq π B A := by
  obtain ⟨n,c,J,hJ,h⟩ := he
  choose L hl hL using fun i => Session5.downTwist q hx hw (π := π) (hJ i)
  have hp : PullsTo q (∑ i, c i • L i) (D-G) := by
    rw [h]
    exact Session5.sumPull _ _ hL
  have hb : B-A = ∑ i, c i • L i := by
    apply (pushforwardUnique q hx hw (D-G)).unique _ (hp.pushesTo hx hw)
    intro P E he
    rw [Finsupp.sub_apply,Finsupp.sub_apply,hd P E he,hg.pushesTo hx hw P E he]
  refine ⟨?_,n,c,L,hl,hb⟩
  rw [← hb] at hp
  simpa only [one_smul,sub_add_cancel] using pullbackLinear q _ _ _ _ hp hg 1

lemma pushBig (q : Modification W X) (hπ : ProjectiveOver π) (hx : IsNormal X.S)
    (hw : IsNormal W.S) {D : Divisor W} {B : Divisor X}
    (hd : Big (q.f ≫ π) D) (hb : PushesTo q D B) : Big π B := by
  let φ : BirationalContraction (q.f ≫ π) :=
    ⟨X,hx,π,hπ,W,hw,.identity W,q,Category.id_comp _,fun E _ => E.property⟩
  have hp : ProjectiveOver (q.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp q.projective.1 hπ.1,by rw [Category.assoc,hπ.2,q.projective.2]⟩
  apply bigTransform hp hw φ D B hd
  intro E P Q hP hQ
  have h : E = P := Subtype.ext hP
  exact (hb Q E hQ).symm.trans (congrArg D h)

set_option maxHeartbeats 1000000 in
theorem descendPlace {p : ℕ} [CharP k p] (hp : p.Prime) (hπ : ProjectiveOver π)
    (q : Modification W X) {K Δ A H : Divisor X} (hk : KltPair K Δ) (hh : H ≤ Δ)
    (hq : QFactorial X) {L G F R : Divisor W}
    (hl : PushesTo q L K) (hg : SubLC L G) (hs : ∀ x, SNCAt G x)
    {P : Prime W} (hu : ∀ Q, G Q = 1 ↔ Q = P) (hG : PushesTo q (G-F) Δ)
    (hf : 0 ≤ F) (hr : Ample (q.f ≫ π) R)
    (hA : PullsTo q A (L + (G+R))) :
    ∃ B, H ≤ B ∧ Big π (B-H) ∧ BPF.OnlyPlace K B ⟨W,hg.1.1,q,P⟩ ∧ RelLinEq π (K+B) A := by
  have hx := hk.1.1
  have hw := hg.1.1
  have hπ' : ProjectiveOver (q.f ≫ π) :=
    ⟨IsProjectiveMorphism.comp q.projective.1 hπ.1,by rw [Category.assoc,hπ.2,q.projective.2]⟩
  obtain ⟨J,hj,hJ,hlc,hn⟩ := diluteSub hp hπ' hg hs hr
  obtain ⟨B,hb,_⟩ := pushforwardUnique q hx hw (G+J)
  have hpush : PushesTo q (L+(G+J)) (K+B) := by
    intro Q E he
    rw [Finsupp.add_apply,hl Q E he,hb Q E he,Finsupp.add_apply]
  obtain ⟨hp',heq⟩ := crepantDescent q hx hw hA hpush
    ((RelLinEq.refl _ L).add ((RelLinEq.refl _ G).add hJ))
  obtain ⟨N,hn',_⟩ := pushforwardUnique q hx hw J
  have hN : 0 ≤ N := by
    intro Q
    obtain ⟨E,hE,_⟩ := q.primeOver hx Q
    rw [← hn' Q E hE]
    exact hj E
  have hle : Δ+N ≤ B := by
    intro Q
    obtain ⟨E,hE,_⟩ := q.primeOver hx Q
    rw [Finsupp.add_apply,← hG Q E hE,← hn' Q E hE,← hb Q E hE,
      Finsupp.add_apply,Finsupp.sub_apply]
    exact add_le_add (sub_le_self _ (hf E)) le_rfl
  have hb' := (le_add_of_nonneg_right hN).trans hle
  have hB : SubPair K B := ⟨hx,hk.1.2.1,realCartierOfFactorial hq _⟩
  refine ⟨B,hh.trans hb',?_,Session4.solePlace hp hB (hk.2.1.trans hb') hg hs hu hj hlc hn hl hp',heq⟩
  have hbig := bigOfNumerical _ hπ' hw _ _ (numericalOfLinear _ hπ' hw _ _ hJ.symm)
    ⟨R,hr,le_rfl⟩
  obtain ⟨M,hm,hm'⟩ := pushBig q hπ hx hw hbig hn'
  exact ⟨M,hm,hm'.trans (le_sub_iff_add_le.mpr ((add_comm N H).le.trans
    ((add_le_add hh le_rfl).trans hle)))⟩

end BCHM.NV.MovingPlace
end
