module

public import BCHM.Session4.InductionBound
public import BCHM.Effective
public import BCHM.Session4.PreservedRay
public import BCHM.Session4.Lower
public import BCHM.Session4.RealLength
public import BCHM.Session4.ExPullback
public import BCHM.Session4.ExDimension
public import BCHM.Session1.BaseEquations
public import BCHM.Session5.MovContractions
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] {X Y U W : Variety k} {π : X.S ⟶ U.S}

def cancelModification (b : Modification W X) (a : Modification W Y)
    (f : X.S ⟶ Y.S) (hf : ProjectiveOver f) (he : b.f ≫ f = a.f) :
    Modification X Y where
  f := f
  projective := hf
  pull := a.pull.trans b.pull.symm
  generic := by
    have hi : Spec.map (CommRingCat.ofHom b.pull.symm.toRingHom) ≫
        W.S.fromSpecStalk (genericPoint W.S) ≫ b.f = X.S.fromSpecStalk (genericPoint X.S) := by
      rw [b.generic,← Category.assoc,← Spec.map_comp]
      have h : CommRingCat.ofHom b.pull.toRingHom ≫ CommRingCat.ofHom b.pull.symm.toRingHom =
          𝟙 X.S.functionField := by
        apply CommRingCat.hom_ext
        exact RingHom.ext fun z => b.pull.symm_apply_apply z
      erw [h,Spec.map_id,Category.id_comp]
    rw [← hi,Category.assoc,Category.assoc,he,a.generic,← Category.assoc,← Spec.map_comp]
    rfl

private theorem smallModel (a : Modification X Y) (hy : IsNormal Y.S) (hs : Small a)
    (φ : BirationalContraction a.f) :
    ∃ b : Modification φ.Y Y, b.f = φ.ρ ∧ Small b ∧ SmallMap φ := by
  let b := cancelModification φ.b (composeModification φ.a a) φ.ρ φ.projective φ.overBase.symm
  have he (E : Prime φ.W) : a.f (φ.a.f E.val) = b.f (φ.b.f E.val) :=
    congrArg (fun f : φ.W.S ⟶ Y.S => f E.val) φ.overBase
  have htop (E : Prime φ.W) (hE : Order.coheight (φ.a.f E.val) = 1) :
      Order.coheight (b.f (φ.b.f E.val)) = 1 := by
    rw [← he]
    exact hs ⟨_,hE⟩
  refine ⟨b,rfl,fun Q => ?_,fun E hE => Resolution.coheight_one b hy _ (htop E hE)⟩
  obtain ⟨E,hE⟩ := (φ.b.primeOver φ.normal Q).exists
  rw [← hE]
  exact htop E (φ.noExtraction E (by rw [hE,Q.property]))

variable [IsAlgClosed k]

/-- The model is constructed with the auxiliary klt boundary G. The
transform of any other negative adjoint is ample on that model. -/
theorem flipFromKlt {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (a : Modification X Y) (ha : Contraction a.f) (hs : Small a) (hrank : RankOne a.f)
    (hf : QFactorial X) (K B G : Divisor X) (h : KltPair K G)
    (hneg : Ample a.f (-(K+G))) (hneg' : Ample a.f (-(K+B))) : FlipExists a K B := by
  have hx := h.1.1
  have hb := bigOverBirational _ a.projective hx a rfl G (realCartierOfFactorial hf G)
  have he : EffectiveClass a.f (K+G) := by
    obtain ⟨T,ht,hT⟩ := dominate_vertical hx a.f (K+G)
      (fun P _ => prime_non_dominant hx a P)
    refine ⟨_,hT,realAdd h.1.2.2 (realCartier ht.1),?_⟩
    rw [NumEq,sub_add_eq_sub_sub,sub_self,zero_sub]
    refine ⟨by simpa using realSmul (realCartier ht.1) (-1),fun C hc => ?_⟩
    rw [degreeNeg hx C (realCartier ht.1),ht.degree_eq_zero hx C hc,neg_zero]
  obtain ⟨φ,hfac,L,F,_,hL,hF,_,_,_,hn⟩ := effectiveModel a.projective hp hr hf K G h hb he
  obtain ⟨b,hb',hbs,hsm⟩ := smallModel a ha.2.1 hs φ
  obtain ⟨J,hJ,_⟩ := transformUnique hx φ (K+B)
  have ht : TransformsTo φ (K+G) (L+F) := fun E P Q hP hQ => by
    rw [Finsupp.add_apply,Finsupp.add_apply,hL E P Q hP hQ,hF E P Q hP hQ]
  exact ⟨φ,b,J,hb',hbs,NV.contractionOfModification b ha.2.1,hfac,hJ,by
    rw [hb']
    exact preservedRay a.projective hx hf hrank φ hsm hfac hneg hneg' ht hJ hn⟩

end BCHM.Session4

namespace BCHM
variable {k : Type u} [Field k] {X Y : Variety k}
variable [alg : IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime) (hr : InScope p X)
include alg ch hp hr

-- @proof step:general | 10312 | research
/-- A small rank-one projective birational contraction from a Q-factorial
klt pair with anti-ample adjoint has a flip. -/
theorem generalFlip (a : Modification X Y) (ha : Contraction a.f)
    (hs : Small a) (hrank : RankOne a.f) (hf : QFactorial X)
    (K B : Divisor X) (h : KltPair K B) (hneg : Ample a.f (-(K+B))) :
    FlipExists a K B := by
  exact Session4.flipFromKlt hp hr a ha hs hrank hf K B B h hneg hneg

-- @proof step:dltFlip | 10367 | hard
/-- The flip of a klt perturbation works for the original Q-factorial dlt
pair whenever the adjoint is negative on the small extremal contraction. -/
theorem dltFlip (a : Modification X Y) (ha : Contraction a.f)
    (hs : Small a) (hrank : RankOne a.f) (hf : QFactorial X)
    (K B : Divisor X) (h : Dlt K B) (hneg : Ample a.f (-(K+B))) :
    FlipExists a K B := by
  obtain ⟨G,hG,hA⟩ := Session4.shrinkNegative hp a.projective hf h hneg
  exact Session4.flipFromKlt hp hr a ha hs hrank hf K B G hG hA hneg

end BCHM
end
end
