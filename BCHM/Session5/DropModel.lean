module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.DropNull
public import BCHM.Session5.OpenPair
public import BCHM.Session5.DropProjective
import BCHM.Session1.ProjectiveAmple
import BCHM.Session1.BBVeryAmple
import BCHM.Session2.Sections
import BCHM.Session2.DilutionRegular

/-! Run the effective case over the intermediate quotient. Its Stein
base has exactly the dimension of that quotient. Rechoose the boundary
with a reserve over the original base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.NV
open Session1
variable {k : Type u} [Field k] {X V U Z : Variety k}
variable {π : X.S ⟶ U.S} {g : X.S ⟶ V.S} {β : V.S ⟶ U.S}

theorem modifiedProjective (a : Modification X V) (hv : IsHProjective V.toSpec) :
    IsHProjective X.toSpec := by
  rw [← a.projective.2]
  exact IsProjectiveMorphism.comp a.projective.1 hv

variable [IsAlgClosed k] {p : ℕ} [CharP k p]

theorem problemOnSteinBase (hp : p.Prime) (hr : InRange p X)
    (hπ : ProjectiveOver π) (hx : QFactorial X) (hproj : IsHProjective X.toSpec)
    (hg : Contraction g) (hβ : ProjectiveOver β) (hc : g ≫ β = π)
    (K B : Divisor X) (hk : KltPair K B) (hb : Big π B) (hd : PseudoEffective π (K+B))
    (M : Divisor V) (hm : Restricts g M (K+B)) :
    ∃ P : LimitProblem π β, RelLinEq π (P.K+P.B) (K+B) := by
  have hm' := descendPseudo hp hr hk.1.1 g hg hβ M (K+B) hm (by rwa [hc])
  have hv := projectiveImage hg.1 hg.2.2.1 hproj
  let S := Dimension.CurveTheory.point k
  have ht : ProjectiveOver (U := S) V.toSpec := ⟨hv,Category.comp_id _⟩
  obtain ⟨D,hD,he⟩ := effectiveAmple hg.2.1 ht
  have hu : IsIso S.toSpec := inferInstanceAs (IsIso (𝟙 _))
  obtain ⟨n,_,ha⟩ := BB.veryAmplePower hg.2.1 hv (BB.affinePower hu hD)
  have he' := nsmul_nonneg he n
  obtain ⟨H,_,hH⟩ := properCartierExists hg.2.2.1 hg.2.1 ha.1
  have hres : Restricts g (n • D) H := ⟨1,fun _ => 1,fun _ => n • D,fun _ => H,
    fun _ => properRestricts hg.2.2.1 hg.2.1 hH ha.1,by simp,by simp⟩
  have hpos := properNonnegative hg.2.2.1 hg.2.1 hH he'
  obtain ⟨G,η,hG,hlin,hη,hle,hb'⟩ := reserveBoundary hp hπ hx K B H hk hb hpos
  obtain ⟨A,hA,hA'⟩ := hb'
  have hbig : Big π G := ⟨A,hA,hA'.trans
    (sub_le_self _ (smul_nonneg (by positivity) hpos))⟩
  exact ⟨⟨g,hg,hc,hβ,hk.1.1,hx,K,G,hG,hbig,M,hm',K+B,hm,hlin,
    n • D,ha,he',H,hres,hpos,η,hη,hle,A,hA,hA'⟩,hlin⟩

theorem modelOnIntermediate [Uncountable k] [InductionBound.{u} p] (hp : p.Prime) (hr : InScope p X)
    (hg : Contraction g) (hβ : ProjectiveOver β) (hf : QFactorial X)
    (hproj : IsHProjective X.toSpec) (hd : topologicalKrullDim V.S < topologicalKrullDim X.S)
    (K B : Divisor X) (hk : KltPair K B) (hb : Big (g ≫ β) B)
    (hpe : PseudoEffective (g ≫ β) (K+B)) (h : FibreBound g (K+B)) :
    ∃ (φ : BirationalContraction g) (Z : Variety k) (ζ : Z.S ⟶ U.S)
      (P : LimitProblem (φ.ρ ≫ β) ζ) (L : Divisor φ.Y),
      topologicalKrullDim Z.S = topologicalKrullDim V.S ∧
      NonPositive φ (K+B) L ∧ RelLinEq (φ.ρ ≫ β) (P.K+P.B) L := by
  have hbig := bigOverIntermediate hg.1 hβ hk.1.1 hb
  have hpe' := pseudoOverIntermediate hg.1 hβ hk.1.1 hpe
  obtain ⟨E,hE,he⟩ := effectiveOfFibreBound hp hr hg hf hproj hd K B hk hbig hpe' h
  obtain ⟨φ,⟨hf',J,G,hJ,hj,hG,hg',hk',hn,hnef⟩,M,hm,hsemi⟩ :=
    effectiveGoodOfClass hp hr hg.1 hf K B hk hbig
      ⟨E,hE,realCartierOfFactorial hf E,numericalOfLinear _ hg.1 hk.1.1 _ _ he⟩
  have ht : TransformsTo φ (K+B) (J+G) := by
    intro F P Q ha hb
    rw [Finsupp.add_apply,Finsupp.add_apply,hj F P Q ha hb,hG F P Q ha hb]
  have hM : M = J+G := (transformUnique hk.1.1 φ _).unique hm ht
  subst M
  obtain ⟨Z,f,q,hf'',hq,hc,⟨A,N,ha,hN,hlin⟩,_⟩ := jointContraction φ.projective φ.normal _ hsemi
  rw [← hc] at hlin
  obtain ⟨L,hL,hr'⟩ := Session5.adjustRestriction hf'' hq ha hN hlin
  have hz := h.baseDimension hk.1.1 hf φ hn.1 hnef f hf'' q hq hc hL hr'
  have hc' : f ≫ q ≫ β = φ.ρ ≫ β := by rw [← Category.assoc,hc]
  have hdim : InScope p φ.Y := by
    refine ⟨hr.1,?_⟩
    rw [← Session4.dimensionOfModification φ.b,Session4.dimensionOfModification φ.a]
    exact hr.2
  have hproj' := projectiveImage φ.b.projective (Resolution.surjective φ.b)
    (modifiedProjective φ.a hproj)
  have hp' := projectiveCompose hg.1 hβ
  have hb' := bigTransform hp' hk.1.1 (composeModel φ hβ) B G hb hG
  have hpe'' := pseudoTransform hp' hk.1.1 (composeModel φ hβ) hf' hpe ht
  obtain ⟨P,hP⟩ := problemOnSteinBase hp hdim.inRange (projectiveCompose φ.projective hβ) hf' hproj'
    hf'' (projectiveCompose hq hβ) hc' J G ⟨⟨φ.normal,hJ,hn.1.1⟩,hg',hk'⟩ hb' hpe'' L hr'
  exact ⟨φ,Z,q ≫ β,P,J+G,hz,hn.1,hP⟩

end BCHM.NV
end
