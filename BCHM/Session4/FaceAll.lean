module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.FaceContract
public import BCHM.Session4.FaceLocal
public import BCHM.Session4.FaceEndpoint
public import BCHM.Session4.FaceKeel

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {U X : Variety k}
  {p : ℕ} [InductionBound.{u} p] [CharP k p] {π : X.S ⟶ U.S} {K B M C : Divisor X}

theorem onFactorial (hp : p.Prime) {d : ℕ} (I : Inputs p k d) (hd : InScope p X)
    (hlt : topologicalKrullDim X.S < d)
    (hfac : QFactorial X) (h : FaceConditions π K B M C) (ha : HasAmplePart π B) :
    SemiampleQ π M := by
  obtain ⟨S,u,hr,hdim,hu,hamp,hres,hpair,hupper,hs⟩ := firstModel hp hd hfac h ha
  apply hs.mp
  refine finiteProgram hp (fun A => Restart A.S.s 0 ∧ topologicalKrullDim A.S.s.X.S < d) ⟨S,u,hu,hr,hupper⟩
    ⟨restartZero S hamp hres,hdim.trans_lt hlt⟩ hamp hres hpair ?_ ?_
  · intro A hI hn
    obtain ⟨c,Y,f,hstein,hm⟩ := steinWithLower hp A.dim
      (fun f hf D L h => I.free A.dim hI.2 f hf A.S.s.K D L h)
      A.S.valid (lowerRestart hp A.S.s hI.1) hn
    exact keelEndpoint hp A.S.valid c hstein hm
  · exact fun A hI t R ht _ => contractStep hp I A hI t R ht

theorem semiample (hp : p.Prime) {d : ℕ} (I : Inputs p k d) (hd : InScope p X)
    (hlt : topologicalKrullDim X.S < d)
    (h : FaceConditions π K B M C) (ha : HasAmplePart π B) : SemiampleQ π M := by
  refine localize hp hd h ha ?_
  intro Y V ρ L G N F hd' hle hv h' ha'
  obtain ⟨Z,q,J,D,P,E,hz,hdim,hfac,ht,hta,hb⟩ := factorialize hp hd' hv h' ha'
  exact hb (onFactorial hp I hz (hdim.trans_lt (hle.trans_lt hlt)) hfac ht hta)

end BCHM.BPF.Face
end
