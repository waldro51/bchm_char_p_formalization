module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.NullBase
public import BCHM.Session5.MovAbsolute
public import BCHM.Session5.Twists
public import BCHM.Session5.MovDegrees
public import BCHM.Session5.DesModels
import BCHM.Session1.ProjectiveAmple
import BCHM.Session4.ExDimension
import BCHM.Session4.FibreDimensions
import BCHM.Session4.Lengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! The length theorem supplies a uniform absolute nef twist for the
relative adjoints of the positive parts. All corrections have the same
pullback on the transition graphs, and vanish numerically over the base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S} {p : ℕ} [CharP k p] [InductionBound.{u} p]

private theorem twistNef (hp : p.Prime) (hr : InScope p X)
    (hπ : ProjectiveOver π) (hx : IsHProjective X.toSpec)
    {n : ℕ} (hn : topologicalKrullDim X.S = n) {K B A : Divisor X}
    (h : KltPair K B) (hh : Nef π (K+B)) (ha : RCartier A)
    (ht : ∀ C : Curve X, (C.Vertical π ∧ degree C A = 0) ∨ 1 ≤ degree C A) :
    Nef (absoluteMap X) ((2*(n : ℝ)) • A + (K+B)) := by
  have hf := absoluteProjective hx
  have hA : Nef (absoluteMap X) A := by
    refine (nefCurveCriterion _ hf h.1.1 _ ha).mpr fun C _ => ?_
    rcases ht C with hC|hC
    · exact hC.2.ge
    exact zero_le_one.trans hC
  suffices Nef (absoluteMap X) ((2*(n : ℝ)) • A + (1 : ℝ) • (K+B)) by simpa using this
  refine Session4.nefCombination hp hr hf hn (Session4.lcOfKlt h) hA
    (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one ?_
  intro C _ hneg hlen
  rcases ht C with hC|hC
  · exact (hneg.not_ge ((nefCurveCriterion _ hπ h.1.1 _ hh.1).mp hh C hC.1)).elim
  have he := mul_le_mul_of_nonneg_left hC
    (show 0 ≤ 2*(n : ℝ) from mul_nonneg zero_le_two (Nat.cast_nonneg _))
  linarith

private theorem modelPolarization (B : NormalBase U)
    (hπ : ProjectiveOver π) (hx : IsNormal X.S) (hs : Function.Surjective π)
    (φ : BirationalContraction π) {f : X.S ⟶ B.V.S} (he : f ≫ B.a.f = π)
    {H : Divisor B.V} {A : Divisor X} (hh : AmpleCartier (absoluteMap B.V) H)
    (ha : ProperRestriction f H A) :
    ∃ G : Divisor φ.Y, RCartier G ∧
      (∀ C : Curve φ.Y, (C.Vertical φ.ρ ∧ degree C G = 0) ∨ 1 ≤ degree C G) ∧
      (∀ g : φ.Y.S ⟶ B.V.S, g ≫ B.a.f = φ.ρ → ProperRestriction g H G) ∧
      ∃ J, PullsTo φ.a A J ∧ PullsTo φ.b G J := by
  have hv := B.onto hπ hs he
  have hs' : Function.Surjective (φ.a.f ≫ π) := hs.comp (Resolution.surjective φ.a)
  have hb : Function.Surjective φ.ρ := by
    intro u
    obtain ⟨w,hw⟩ := hs' u
    rw [φ.overBase] at hw
    exact ⟨φ.b.f w,hw⟩
  obtain ⟨g,hg,_⟩ := B.lift _ _ φ.normal hb
  have hf := B.onto φ.projective hb hg
  obtain ⟨G,hG,hg'⟩ := properCartierExists hf B.normal hh.1
  refine ⟨G,realCartier hG,B.degreeTest φ.projective φ.normal hg hh
    (properToRestricts hf B.normal hg'),?_,?_⟩
  · intro g' hg''
    rwa [(B.lift _ _ φ.normal hb).unique hg'' hg]
  have hc : φ.a.f ≫ f = φ.b.f ≫ g := (B.lift _ _ φ.normalW hs').unique
    (by rw [Category.assoc,he]) (by rw [Category.assoc,hg,φ.overBase])
  have ha' : RCartier A := by
    obtain ⟨r,c,L,M,h,_,h'⟩ := properToRestricts hv B.normal ha
    exact ⟨r,c,M,fun j => (h j).2.1,h'⟩
  obtain ⟨J,hJ,_,_⟩ := pullbackExists hx φ.normalW φ.a A ha'
  obtain ⟨L,hL,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b G (realCartier hG)
  have hja := properComposition hv (Resolution.surjective φ.a) B.normal hx ha
    (pullProper φ.a hx φ.normalW ha' hJ)
  have hlb := properComposition hf (Resolution.surjective φ.b) B.normal φ.normal hg'
    (pullProper φ.b φ.normal φ.normalW (realCartier hG) hL)
  rw [← hc] at hlb
  have hsur : Function.Surjective (φ.a.f ≫ f) := hv.comp (Resolution.surjective φ.a)
  exact ⟨J,hJ,(properUnique hsur B.normal hja hlb).symm ▸ hL⟩

theorem uniformTwistFree (hp : p.Prime) (hr : InScope p X) (hs : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P) :
    ∃ M : Divisor X, NumEq π M 0 ∧ ∀ i,
      ∃ L : Divisor (S.T i).φ.Y, RCartier L ∧
        Nef (absoluteMap (S.T i).φ.Y) ((S.T i).D + S.t i • (S.T i).H + L) ∧
        Semiample (absoluteMap (S.T i).φ.Y) ((S.T i).D + S.t i • (S.T i).H + L) ∧
        ∃ J, PullsTo (S.T i).φ.a M J ∧ PullsTo (S.T i).φ.b L J := by
  obtain ⟨n,hn⟩ := Session4.dimensionNatural X
  let c := 2*(n : ℝ)+1
  obtain ⟨B⟩ := normalBaseExists U
  have hU := projectiveImage P.projective hs P.totalProjective
  obtain ⟨H,hH,_⟩ := effectiveAmple B.normal (absoluteProjective (B.projects hU))
  obtain ⟨f,hf,_⟩ := B.lift _ _ P.normal hs
  have hv := B.onto P.projective hs hf
  obtain ⟨A,hA,hA'⟩ := properCartierExists hv B.normal hH.1
  have hAdj := numericalOfLinear π P.projective P.normal _ _ P.adjoint
  refine ⟨P.K+P.B-P.D+c • A,?_,fun i => ?_⟩
  · rw [NumEq,sub_zero]
    refine ⟨realAdd hAdj.1 (realSmul (realCartier hA) c),fun C hC => ?_⟩
    have hk : f ≫ B.V.toSpec = X.toSpec := by
      rw [← B.a.projective.2,← Category.assoc,hf,P.projective.2]
    have hz : degree C A = 0 :=
      (mapDegRestriction P.normal P.normal B.normal C C.overK hk
        (properToRestricts hv B.normal hA')).trans
        (mapDegVertical P.normal C (f := C.f ≫ f) (B.vertical hf hC) (realCartier hH.1))
    rw [linearDegree P.normal C _ _ c hAdj.1 (realCartier hA),hz,hAdj.2 C hC,mul_zero,add_zero]
  let T := S.T i
  obtain ⟨G,hG,ht,hpg,J,hJa,hJb⟩ := modelPolarization B P.projective P.normal hs T.φ hf hH hA'
  obtain ⟨_,K,D,hK,hk,hd,hD,hkd,_,hne⟩ := T.model
  have hp' : IsHProjective T.φ.Y.toSpec := by
    rw [← T.φ.projective.2]
    exact IsProjectiveMorphism.comp T.φ.projective.1 hU
  have he := (Session4.dimensionOfModification T.φ.b).symm.trans
    (Session4.dimensionOfModification T.φ.a)
  have hr' : InScope p T.φ.Y := ⟨hr.1,by rw [he]; exact hr.2⟩
  have hpair : KltPair K D := ⟨⟨T.φ.normal,hK,hne.1⟩,hD,hkd⟩
  have hnef := twistNef hp hr' T.φ.projective hp' (he.trans hn) hpair hne hG ht
  let R := T.D + S.t i • T.H
  have h₁ : TransformsTo T.φ (P.K + (P.B + S.t i • P.H)) (K+D) := by
    intro E F Q hF hQ
    rw [Finsupp.add_apply,Finsupp.add_apply,hk E F Q hF hQ,hd E F Q hF hQ]
  have h₂ : TransformsTo T.φ (P.D + S.t i • P.H) R := by
    intro E F Q hF hQ
    simp only [R,Finsupp.add_apply,Finsupp.smul_apply,T.td E F Q hF hQ,T.th E F Q hF hQ]
  have heq : RelLinEq π (P.K + (P.B + S.t i • P.H)) (P.D + S.t i • P.H) :=
    P.adjoint.congrDiff (by abel)
  obtain ⟨hj,J',ha,hb⟩ := Session5.transportRelation P.normal T.φ heq h₁ h₂
  rw [show P.K + (P.B + S.t i • P.H) - (P.D + S.t i • P.H) = P.K+P.B-P.D by abel] at ha
  have hR : RCartier R := T.neg.1.1
  have hs' : Function.Surjective T.φ.ρ := by
    intro u
    obtain ⟨w,hw⟩ := (show Function.Surjective (T.φ.a.f ≫ π) from
      hs.comp (Resolution.surjective T.φ.a)) u
    rw [T.φ.overBase] at hw
    exact ⟨T.φ.b.f w,hw⟩
  have hsb : Function.Surjective T.b := by
    intro u
    obtain ⟨y,hy⟩ := hs' u
    rw [← T.comp] at hy
    exact ⟨T.g y,hy⟩
  obtain ⟨v,hv,_⟩ := B.lift _ _ T.stein.2.1 hsb
  have hsv := B.onto T.projective hsb hv
  have hvk : v ≫ B.V.toSpec = T.C.toSpec := by
    rw [← B.a.projective.2,← Category.assoc,hv,T.projective.2]
  have hvp : ProjectiveOver v := by
    have := B.a.projective.1.isSeparated
    exact ⟨IsProjectiveMorphism.of_comp v B.a.f (by rw [hv];exact T.projective.1),hvk⟩
  have hcp : IsHProjective T.C.toSpec := by
    rw [← T.projective.2]
    exact IsProjectiveMorphism.comp T.projective.1 hU
  have hrj : RelLinEq (T.g ≫ T.b) (K + D - R) 0 := by
    rw [T.comp]
    exact hj.congrDiff (sub_zero _)
  have hG' : ProperRestriction (T.g ≫ v) H G :=
    hpg _ (by rw [Category.assoc,hv,T.comp])
  have hresult := MovingPlace.freeCorrectedModel
    (absoluteProjective hp') (absoluteProjective hcp) (absoluteProjective (B.projects hU))
    T.φ.normal B.normal T.projective hvp hsv hv hvk T.stein T.stein.1.2 T.ample T.pull
    hrj (ampleOfCartier hH) hH.1 hG' (2*(n:ℝ)) (by
      change Nef _ (_ + (R + (K+D-R)))
      rw [show R + (K+D-R) = K+D by abel]
      exact hnef)
  rw [show R + (K+D-R) = K+D by abel] at hresult
  have he' : R + (K+D-R + c • G) = c • G + (K+D) := by abel
  refine ⟨(K+D-R)+c • G,realAdd (realSub hne.1 hR) (realSmul hG c),?_,?_,J'+c • J,
    pullbackLinear T.φ.a _ _ _ _ ha hJa c,pullbackLinear T.φ.b _ _ _ _ hb hJb c⟩
  · change Nef (absoluteMap T.φ.Y) (R + (K+D-R + c • G))
    rw [he']
    exact hresult.1
  change Semiample (absoluteMap T.φ.Y) (R + (K+D-R + c • G))
  rw [he']
  exact hresult.2

theorem uniformTwist (hp : p.Prime) (hr : InScope p X) (hs : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P) :
    ∃ M : Divisor X, NumEq π M 0 ∧ ∀ i,
      ∃ L : Divisor (S.T i).φ.Y, RCartier L ∧
        Nef (absoluteMap (S.T i).φ.Y) ((S.T i).D + S.t i • (S.T i).H + L) ∧
        ∃ J, PullsTo (S.T i).φ.a M J ∧ PullsTo (S.T i).φ.b L J := by
  obtain ⟨M,hM,h⟩ := uniformTwistFree hp hr hs P S
  refine ⟨M,hM,fun i => ?_⟩
  obtain ⟨L,hL,hN,_,hJ⟩ := h i
  exact ⟨L,hL,hN,hJ⟩

end BCHM.NV
end
