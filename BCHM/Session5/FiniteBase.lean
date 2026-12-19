module

public import BCHM.Session4.InductionBound
public import BCHM.Session5.FiniteNull
public import BCHM.Session5.Traces
import Mathlib.Tactic.Abel

/-! Apply the effective case on a dense open and remove the auxiliary
exceptional divisor by returning to the original variety. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U Z : Variety k}
variable {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

set_option maxHeartbeats 1800000 in
-- @supports nv:drop
-- @proof drop:finiteBase | 11954 | research
/-- When the null quotient is generically finite over the original base,
the descended class contributes only vertical terms over that base. -/
theorem finiteQuotient [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P) (Q : MapGraph π)
    (hq : NullQuotient S.total Q) (hd : topologicalKrullDim Q.Y.S ≤ topologicalKrullDim U.S) :
    EffectiveOver π (P.K+P.B) := by
  obtain ⟨W,a,b,_,T,he,_,hw,hT,hbad,hstrict⟩ := resolveTwoGraphs hp P.normal P.B Q Q
  obtain ⟨K,B,D,F,hk,hbig,hpull,hrel,hF,hF',hsnc⟩ :=
    raiseOnModel P.projective P.qfact P.klt P.big a hw T hT hbad hstrict
  let g := b.f ≫ Q.b
  have hcomp : g ≫ Q.ρ = a.f ≫ π := by
    unfold g
    rw [Category.assoc,Q.compatible,← Category.assoc,he]
  obtain ⟨L,hl⟩ := limitingTraces hπ P S Q hq a g (fun x => (hstrict x).1)
    (resolvesOfLift Q a b.f he)
  have hsur : Function.Surjective (a.f ≫ π) := hπ.comp (Resolution.surjective a)
  have hs : Function.Surjective Q.ρ := by
    rw [← hcomp] at hsur
    intro y
    obtain ⟨x,hx⟩ := hsur y
    exact ⟨_,hx⟩
  have hproj := projectiveCompose a.projective P.projective
  have hnum := numericalOfLinear _ hproj hw _ _
    (upstairsRelation a P.normal hw hpull L.d P.adjoint)
  obtain ⟨O,hO,hz⟩ := (show TrivialOnOpen (a.f ≫ π) (L.D-L.limit) by
    rw [← hcomp]
    exact finiteNull Q.projective hs hd hl)
  have hr' : InScope p W := ⟨hr.1,by rw [Session4.dimensionOfModification a]; exact hr.2⟩
  have hreg : Regular W := fun x => (hstrict x).1
  have ht : TrivialOnOpen (a.f ≫ π) (K+B-(F+L.limit)) := by
    refine ⟨O,hO,fun C hv hm => zeroOnOfDegree hw C (Dilution.realCartierOnRegular hw hreg _) ?_⟩
    have h₀ := zeroOnDegree hw C (hz C hv hm)
    have h₁ := hnum.2 C hv
    have h₂ := linearDegree hw C (D-L.D) (L.D-L.limit) 1 hnum.1
      (Dilution.realCartierOnRegular hw hreg _)
    rw [h₀,h₁,one_smul,mul_zero,add_zero] at h₂
    rw [hrel,show D+F-(F+L.limit) = D-L.D+(L.D-L.limit) by abel]
    exact h₂
  have heff := openAdjoint hp hr' hproj hsur hk hbig hsnc (add_nonneg hF L.positive) ht
  refine returnEffective P.projective P.normal hw a (Modification.identity W) hw
    (Category.id_comp _).symm (P.K+P.B) (K+B) D (K+B) 0 F hpull
    (pullsIdentity hw hk.1.2.2) le_rfl hF hF' ?_ heff
  rw [add_zero,hrel]

end BCHM.NV
end
