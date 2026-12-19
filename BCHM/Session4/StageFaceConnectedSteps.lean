module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageSplitProgram
public import BCHM.Session4.FaceSplit
public import BCHM.Session4.StageFaceConnected
public import BCHM.Session4.StageSupportSaturate
public import BCHM.Session4.StageFaceFactorial
import BCHM.Session4.StageDescend
import BCHM.Session4.FaceStein
import BCHM.Session4.FaceAmple
import BCHM.Session4.ExPullback
import BCHM.Session4.ExDimension
import BCHM.Session4.MoriDegree
import BCHM.Session4.DirAvoid
import BCHM.Session5.MovContractions
import BCHM.Session5.Vertices

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {X Y U : Variety k}
    {π : X.S ⟶ U.S} {K B M C : Divisor X} {p d : ℕ} [InductionBound.{u} p] [CharP k p]

set_option maxHeartbeats 2400000 in
/-- After small factorialization the inverse images of the separated
pieces still meet over the same base point. The resulting program either
ends with an anti-nef remainder or with the two forbidden Mori primes. -/
theorem excludeAffineFaceSplit (hp : p.Prime) (I : Face.StepInputs p k d)
    (hd : InScope p X) (hlt : topologicalKrullDim X.S < d)
    (hc : Contraction π) (hu : IsAffine U.S) (h : Dlt K B) (hq : RationalDiv B)
    (hf : QCartier (Floor B)) (ha : HasAmplePart π B) (he : 0 ≤ C) (hr : QCartier C) (hs : support C = FloorLocus B)
    (hl : QRel π (K+B) (-C)) (A D : Set X.S) (hsplit : SplitSupport π A D)
    (hu' : A ∪ D = FloorLocus B) : False := by
  obtain ⟨W,a,L,G',E,hw,hfac,hπ',hg',hG',ha',F0,hFq,hFfl,hR,hsplit',hu''⟩ :=
    splitAmpleFactorialization hp hd hc hu h hq hf ha he hr hs hl hsplit hu'
  obtain ⟨Z,v,J,T,_,hv,hT,_,hend⟩ := splitEndpointFromSteps hp I hw
    (by rw [dimensionOfModification a]; exact hlt) hfac hπ' hu hg' hG' ha'
    E F0 hFq hFfl hR _ _ hsplit' hu''
  rcases hend with ⟨E,he,hq,hn,hbad⟩|⟨V,r,P,Q,hc,_,ha,hd,hp,hq,hpa,hdis,hfin⟩
  · apply hbad
    have hz := hT.1.2.1.1
    rw [← supportSaturated hz hv E hq he hn]
    exact ConnectedOver.preimageBase (contractionConnected hz hv)
  · exact moriNonDisjoint hc hd hT ha P Q hp hq hpa hfin hdis

/-- Over the Stein target the weight is a base twist, so the adjoint
class is the negative of the effective floor remainder. Étale base change
preserves the dimension bound on all single-step inputs. -/
theorem faceConnectedFromSteps (hp : p.Prime) (I : Face.StepInputs p k d)
    (hd : InScope p X) (hlt : topologicalKrullDim X.S < d)
    (h : FaceConditions π K B M C) (ha : HasAmplePart π B)
    (g : X.S ⟶ Y.S) (hst : Stein π M g) : ConnectedOver g (FloorLocus B) := by
  obtain ⟨hπ,hpair,hB,hF,_,_,hC,hC0,hS,hRel,_⟩ := h
  obtain ⟨hg,q,P,hq,hcomp,_,_,hM⟩ := hst
  have hR := steinAdjointRelation g q hg.2.1 (hcomp.symm ▸ hRel) hM
  obtain ⟨A,hA,hA',hA0,hAΔ⟩ := ha
  have ha' : HasAmplePart g B :=
    ⟨A,hA,Face.ampleFactor hpair.1.2.1.1 hπ hg.1 hcomp hA',hA0,hAΔ⟩
  by_contra hn
  obtain ⟨W,V,v,L,G,D,F,H,hw,hdim,hc,hu,hg',hr,hf,ha,he,hq,hs,hl,hsplit,hfloor⟩ :=
    EtaleChange.faceSplit hp hd hg hpair hB hF ha' hC0 hC hS hR hn
  exact excludeAffineFaceSplit hp I hw (hdim.trans_lt hlt) hc hu hg' hr hf ha he hq hs hl F H hsplit hfloor

end BCHM.BPF
end
