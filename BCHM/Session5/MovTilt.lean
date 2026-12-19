module

public import BCHM.Session5.MovExtract
public import BCHM.Session5.MovTransition
import BCHM.Session4.ExPullback
import BCHM.Session4.Lines
import BCHM.Session5.BigBase
import BCHM.Session5.DesMargin
import BCHM.Session5.DropBound
import BCHM.Session5.MovContractions
import BCHM.Session5.MovImage
import BCHM.Session5.MovLink
import BCHM.Session5.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! The tilt is big even after extracting the distinguished prime. Only one
coefficient of the big remainder needs to be reduced. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] {X Y Z U : Variety k}

lemma twistId (hx : IsNormal X.S) {D : Divisor X} (hd : Cartier D) :
    BaseTwist (𝟙 X.S) D := by
  obtain ⟨P,f,hf,hu⟩ := BPF.lineOfCartier hx hd
  refine ⟨hd,P.I,P.V,f,P.cover,?_,P.u,P.cocycle,?_⟩
  · intro i
    simpa using hf i
  · intro i j h
    have : Nonempty (P.V i ⊓ P.V j : X.S.Opens) := by simpa using h
    exact hu i j

lemma linearPull {g : X.S ⟶ Z.S} (hs : Function.Surjective g) (hz : IsNormal Z.S)
    {D : Divisor Z} {G : Divisor X} (hg : Restricts g D G) : RelLinEq g G 0 := by
  obtain ⟨H,hH,he⟩ := properRepresentative hs hz hg g
  apply he.trans
  obtain ⟨r,c,A,hA,hD⟩ : RCartier D := by
    obtain ⟨n,d,L,M,h,e,_⟩ := hg
    exact ⟨n,d,L,fun i => (h i).1,e⟩
  choose B hB hp using fun i => liftBaseTwist hs hz (twistId hz (hA i))
  rw [hD] at hH
  rw [properUnique hs hz hH (properSum hp c Finset.univ)]
  exact ⟨r,c,B,fun i => by simpa using hB i,sub_zero _⟩

lemma shrunkBig [IsAlgClosed k] {g : X.S ⟶ Z.S} {b : Z.S ⟶ U.S}
    (hg : ProjectiveOver g) (hb : ProjectiveOver b) (hx : IsNormal X.S)
    {R D : Divisor X} (hr : Big (g ≫ b) R) (hn : 0 ≤ R) (E : Prime X)
    (he : 0 < D E) (hle : ∀ F, F ≠ E → R F ≤ D F) : Big g D := by
  obtain ⟨M,hM,hm⟩ := bigOverIntermediate hg hb hx hr
  have hp : (0:ℝ) < R E + 1 := add_pos_of_nonneg_of_pos (hn E) one_pos
  let δ := min 1 (D E / (R E + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos he hp)
  refine ⟨_,scalePositive hM hδ,fun F => ?_⟩
  rw [Finsupp.smul_apply,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (hm F) hδ.le).trans
  by_cases h : F = E
  · subst F
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le).trans
      ((le_div_iff₀ hp).mp (min_le_right _ _))
  exact (mul_le_of_le_one_left (hn F) (min_le_left _ _)).trans (hle F h)

variable [IsAlgClosed k] {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s m η : ℝ} {S : PositivePart P s} {y : S.C.S}

lemma modelEffective (T : PositivePart P s) : 0 ≤ T.H :=
  transformsLe T.φ (show TransformsTo T.φ 0 0 from fun _ _ _ _ _ => rfl) T.th P.effH

namespace Marked
variable (J : Marked S m η y) (A : Extraction J.v)
    {H G : Divisor A.Y}

lemma contracted (J : Marked S m η y) (A : Extraction J.v) :
    Contraction (A.a.f ≫ S.g) :=
  contractionComp (contractionOfModification A.a S.φ.normal) S.stein

lemma atPrime (hH : PullsTo A.a S.H H) (hG : PushesTo A.a G J.B)
    (E : Prime A.Y) (he : E ≠ A.S) : (2*η) * H E ≤ G E := by
  let Q : Prime S.φ.Y := ⟨_,not_not.mp fun h => he (A.unique E h)⟩
  rw [hH.pushesTo S.φ.normal A.normal Q E rfl,hG Q E rfl]
  exact J.ample Q

lemma tiltBig (hη : 0 < η) (hH : PullsTo A.a S.H H) (hG : PushesTo A.a G J.B)
    (he : G A.S = 1) (hz : H A.S = 0) :
    Big (A.a.f ≫ S.g) (G-η • H-(1/2:ℝ) • A.S.divisor) := by
  let D := J.B-(2*η) • S.H
  have hc := realCartierOfFactorial S.model.1 D
  obtain ⟨R,hR,_⟩ := pullbackExists S.φ.normal A.normal A.a D hc
  have hr := (birationalPositivity _ S.φ.projective S.φ.normal A.a A.normal _ _ hc hR).1.mp J.big
  rw [← S.comp,← Category.assoc] at hr
  have hn : 0 ≤ R := fun E => (hR E).nonneg S.φ.normal (sub_nonneg.mpr J.ample)
  apply shrunkBig (J.contracted A).1 S.projective A.normal hr hn A.S
  · simp only [Finsupp.sub_apply,Finsupp.smul_apply,Prime.divisor,Finsupp.single_eq_same,
      smul_eq_mul,he,hz]
    norm_num
  intro E hE
  let Q : Prime S.φ.Y := ⟨_,not_not.mp fun h => hE (A.unique E h)⟩
  have h₀ : 0 ≤ H E := (hH E).nonneg S.φ.normal (modelEffective S)
  have h₁ := mul_nonneg hη.le h₀
  rw [hH.pushesTo S.φ.normal A.normal Q E rfl] at h₁
  simp only [Finsupp.sub_apply,Finsupp.smul_apply,Prime.divisor,Finsupp.single_apply,
    Ne.symm hE,ite_false,smul_eq_mul,hR.pushesTo S.φ.normal A.normal Q E rfl,
    hH.pushesTo S.φ.normal A.normal Q E rfl,hG Q E rfl,D]
  linarith

end Marked
end BCHM.NV.MovingPlace
end

/-! Produce a klt big effective adjoint and retain the corrected adjoint
in the same choice of frame. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV.MovingPlace
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X Z U : Variety k}
    {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {P : LimitProblem π ζ}
    {s m η : ℝ} {S : PositivePart P s} {y : S.C.S}

structure Tilt {S : PositivePart P s} {y : S.C.S}
    (J : Marked S m η y) (A : Extraction J.v) where
  K : Divisor A.Y
  B : Divisor A.Y
  H : Divisor A.Y
  L : Divisor A.Y
  klt : KltPair K B
  big : Big (A.a.f ≫ S.g) B
  eff : EffectiveClass (A.a.f ≫ S.g) (K+B)
  push : PushesTo A.a K J.K
  hyp : PullsTo A.a S.H H
  pos : PullsTo A.a (S.D+s • S.H) L
  centre : A.a.f A.S.val = J.v.center
  fibre : RelLinEq (A.a.f ≫ S.g) L 0
  corrected : RelLinEq (A.a.f ≫ S.φ.ρ)
    (K+(B+(η+m*s) • H+(1/2:ℝ) • A.S.divisor)) (m • L)
  crepant : PullsTo A.a (J.K+(J.B+(m*s) • S.H))
    (K+(B+(η+m*s) • H+(1/2:ℝ) • A.S.divisor))

set_option maxHeartbeats 2000000 in
lemma tilt (J : Marked S m η y) (A : Extraction J.v) (hη : 0 < η)
    (hgen : y ≠ genericPoint S.C.S)
    (ho : ∀ x, S.g x = y → x ∉ support S.H)
    {M : Polarized ζ} (hM : Induced S M) :
    Nonempty (Tilt J A) := by
  obtain ⟨K,⟨hk,hK⟩,_⟩ := canonicalLift A.a S.φ.normal A.normal _ J.only.1.2.1.2.1
  obtain ⟨V,hV,_⟩ := pullbackExists S.φ.normal A.normal A.a _ J.only.1.2.1.2.2
  let G := V-K
  have hg : PullsTo A.a (J.K+J.B) (K+G) := by
    rw [show K+G = V by unfold G; abel]; exact hV
  obtain ⟨hc,he,hplt,hlt,hG⟩ := A.restore J.only hk hK hg
  obtain ⟨H,hH,_⟩ := pullbackExists S.φ.normal A.normal A.a S.H
    (realCartierOfFactorial S.model.1 _)
  obtain ⟨L,hL,_⟩ := pullbackExists S.φ.normal A.normal A.a _ S.neg.1.1
  have hs : (A.a.f ≫ S.g) A.S.val = y := by rw [Scheme.Hom.comp_apply,hc,J.marked]
  have hz := (hH A.S).unique (pullAway A.a A.S (ho _ hs)) S.φ.normal
  have hn : 0 ≤ H := fun E => (hH E).nonneg S.φ.normal (modelEffective S)
  have hb : η • H ≤ G - A.S.divisor := by
    intro E
    by_cases e : E = A.S
    · subst E
      simp [he,hz,Prime.divisor]
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Prime.divisor,
      Finsupp.single_apply,Ne.symm e,ite_false,sub_zero]
    linarith [J.atPrime A hH hG E e,mul_nonneg hη.le (show 0 ≤ H E from hn E)]
  have hstrict (E : Prime A.Y) (e : E ≠ A.S) :
      (G - A.S.divisor - η • H) E < 1 := by
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Prime.divisor,
      Finsupp.single_apply,Ne.symm e,ite_false,sub_zero]
    exact (sub_le_self _ (mul_nonneg hη.le (hn E))).trans_lt (hlt E e)
  have hv (E : Prime A.Y) (hE : E ∈ (H+A.S.divisor).support)
      (h : (A.a.f ≫ S.g) E.val = genericPoint S.C.S) : False := by
    have e : E ≠ A.S := by rintro rfl; exact hgen (hs.symm.trans h)
    let Q : Prime S.φ.Y := ⟨_,not_not.mp fun h => e (A.unique E h)⟩
    apply Finsupp.mem_support_iff.mp hE
    rw [Finsupp.add_apply,hH.pushesTo S.φ.normal A.normal Q E rfl,verticalModel S M hM Q h]
    simp [Prime.divisor,e,Ne.symm e]
  have ha : RelLinEq (A.a.f ≫ S.φ.ρ) (K+G) (m • (L-s • H)) := by
    have h := Session4.pullsSub A.a hL (Session4.pullsSmul A.a hH s)
    rw [add_sub_cancel_right] at h
    exact upstairsRelation A.a S.φ.normal A.normal hg (Session4.pullsSmul _ h m) J.adjoint
  have ha' := linearOnImage (show (A.a.f ≫ S.g) ≫ S.b = A.a.f ≫ S.φ.ρ by
    rw [Category.assoc,S.comp]) ha
  have hl := upstairsRelation A.a S.φ.normal A.normal hL (pullsZero A.a)
    (linearPull S.stein.2.2.1 S.stein.2.1 S.pull)
  have eq : A.S.divisor + (G - A.S.divisor) = G := by abel
  have ht := tiltAtPlace _ (J.contracted A) K (G-A.S.divisor) H L A.S
    (by rwa [eq]) (by simp [he,Prime.divisor]) A.qfact m η s hη ⟨hn,hb⟩ hstrict hv
    (by rwa [eq]) hl
  dsimp only at ht
  rw [eq] at ht
  obtain ⟨hpair,_,E,hE,hr⟩ := ht
  let B := G-η • H-(1/2:ℝ) • A.S.divisor
  refine ⟨⟨K,B,H,L,hpair,J.tiltBig A hη hH hG he hz,
    ⟨E,hE,realCartierOfFactorial A.qfact _,numericalOfLinear _ (J.contracted A).1 A.normal _ _ hr⟩,
    hK,hH,hL,hc,hl,ha.congrDiff ?_,?_⟩⟩
  · unfold B
    module
  have h := pullbackLinear A.a _ _ _ _ hg hH (m*s)
  convert h using 1
  · module
  unfold B
  module

end BCHM.NV.MovingPlace
end
