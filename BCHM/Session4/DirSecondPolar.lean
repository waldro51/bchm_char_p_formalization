module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.DirSecondAmple
import BCHM.Session5.Vertices
import BCHM.Session5.MovNef
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Remove the lowered adjoint after constructing the ample model,
retaining both the ample transform and the crepant comparison. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Second
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k} {π : X.S ⟶ U.S}
    {K B S H D : Divisor X} {P : Divisor U} {p : ℕ} [InductionBound.{u} p] [CharP k p]

private theorem subtractVertical (hx : IsNormal X.S) (hπ : ProjectiveOver π)
    (hD : NumEq π D 0) {J : Divisor X} (ha : Ample π J) : Ample π (J-D) := by
  rw [NumEq,sub_zero] at hD
  have hj := ampleReal ha
  have hr := realSub hj hD.1
  refine (ampleConeCriterion _ hπ hx _ hr).mpr fun α hα hne => ?_
  have hval : α (J-D) = α J := cone_eq hr hj (fun C hv => by
    rw [degreeSub hx C hj hD.1,hD.2 C hv,sub_zero]) hα
  rw [hval]
  exact (ampleConeCriterion _ hπ hx _ hj).mp ha α hα hne

private theorem removeAdjoint (hx : IsNormal X.S)
    (φ : BirationalContraction π) {F J : Divisor φ.Y}
    {t : ℝ} (ht : 0 < t) (hH : QCartier H) (hF : NumEq φ.ρ F 0)
    {M : Divisor φ.W} (hM : PullsTo φ.a D M) (hM' : PullsTo φ.b F M)
    (hn : NonPositive φ (D+t • H) J) (ha : Ample φ.ρ J) :
    ∃ G, NonPositive φ H G ∧ TransformsTo φ H G ∧ QCartier G ∧ Ample φ.ρ G := by
  let G := t⁻¹ • (J-F)
  have hg : Ample φ.ρ G := ampleScale (subtractVertical φ.normal φ.projective hF ha)
    (inv_pos.mpr ht)
  have hJ : J = F + t • G := by
    rw [show t • G = J-F from smul_inv_smul₀ ht.ne' _]
    abel
  obtain ⟨L,hL,_,_⟩ := pullbackExists hx φ.normalW φ.a H (realOfQ hH)
  obtain ⟨N,hN,_,_⟩ := pullbackExists φ.normal φ.normalW φ.b G (ampleReal hg)
  have hN' : PullsTo φ.b J (M+t • N) := by
    rw [hJ]
    exact pullbackLinear φ.b _ _ _ _ hM' hN t
  have hL' := pullbackLinear φ.a _ _ _ _ hM hL t
  have hnp : NonPositive φ H G := by
    refine ⟨ampleReal hg,fun E => ?_⟩
    obtain ⟨d,e,hd,he,hle,heq⟩ := hn.2 E
    rw [← (hL' E).unique hd hx,← (hN' E).unique he φ.normal] at hle heq
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hle heq
    exact ⟨_,_,hL E,hN E,le_of_mul_le_mul_left (le_of_add_le_add_left hle) ht,
      fun h => mul_left_cancel₀ ht.ne' (add_left_cancel (heq h))⟩
  have htr := nonPositiveTransform hx (realOfQ hH) hnp
  exact ⟨G,hnp,htr,rationalCartierOfReal hnp.1 (rationalTransform (ratOfQC hH) htr),hg⟩

structure PolarModel (π : X.S ⟶ U.S) (K B H S₀ : Divisor X) (P : Divisor U) where
  φ : BirationalContraction π
  contraction : Contraction φ.ρ
  S : Divisor φ.Y
  fibre : QCartier S ∧ 0 ≤ S ∧ support S = φ.ρ ⁻¹' support P ∧ Restricts φ.ρ P S
  vertical : TransformsTo φ S₀ S
  K' : Divisor φ.Y
  B' : Divisor φ.Y
  canonical : TransformsTo φ K K'
  boundary : TransformsTo φ B B'
  pair : KltPair K' B' ∧ QLin (K'+B') (-(1/2 : ℝ) • S)
  comparison : ∃ M : Divisor φ.W, PullsTo φ.a (K+B) M ∧ PullsTo φ.b (K'+B') M
  H' : Divisor φ.Y
  index : QCartier H'
  ample : Ample φ.ρ H'
  marked : TransformsTo φ H H'
  error : NonPositive φ H H'

theorem polarModel (hp : p.Prime) (hd : InScope p X)
    (free : ∀ {T V : Variety k} {f : T.S ⟶ V.S} {K B : Divisor T},
      topologicalKrullDim T.S ≤ topologicalKrullDim X.S →
      InScope p T → Contraction f → 0 < topologicalKrullDim V.S → KltPair K B →
      QCartier (K+B) → Big f B → Nef f (K+B) → SemiampleQ f (K+B))
    (hf : QFactorial X) (hc : Contraction π) (hu : 0 < topologicalKrullDim U.S)
    (h : KltPair K B) (hr : RationalDiv (K+B)) (hl : QLin (K+B) (-(1/2 : ℝ) • S))
    (hP : QCartier P) (hP' : 0 ≤ P) (hs : Restricts π P S)
    (hactual : ProperRestriction π P S) (hH : QCartier H) (he : 0 ≤ H) (hb : Big π H) :
    Nonempty (PolarModel π K B H S P) := by
  have hx := h.1.1
  have hP0 := realOfQ hP
  have hS := realCartierOfFactorial hf S
  have hnum := verticalNumerical hx hc hP0 hs hS h.1.2.2 hl
  obtain ⟨t,ht,hk,hkq,hb',hbig⟩ := perturb hp hc h hr hnum hH he hb
  obtain ⟨φ,J,hc',hn,ha⟩ := ampleModel hp hd free hf hc hu hk hkq hb' hbig
  obtain ⟨T,hT,hTe,hTs,hTr,hTa⟩ := verticalPull φ.normal hc' hP hP'
  obtain ⟨htS,L,G,hL,hG,hpair,hlin,M,hM,hM'⟩ := crepant hc hactual hS h hl φ hc' hTa hT
  have hnum' := verticalNumerical φ.normal hc' hP0 hTr (realOfQ hT) hpair.1.2.2 hlin
  rw [← add_assoc] at hn
  obtain ⟨A,hA,htA,hqA,haA⟩ := removeAdjoint hx φ ht hH hnum' hM hM' hn ha
  exact ⟨⟨φ,hc',T,⟨hT,hTe,hTs,hTr⟩,htS,L,G,hL,hG,⟨hpair,hlin⟩,⟨M,hM,hM'⟩,
    A,hqA,haA,htA,hA⟩⟩

end BCHM.BPF.Second
end
