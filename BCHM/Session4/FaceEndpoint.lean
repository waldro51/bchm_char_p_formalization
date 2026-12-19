module
public import BCHM.Session4.FaceStein
public import BCHM.Session4.DirRestart
import BCHM.Session5.Relative

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF.Face
open Session1 Session4 Session5
variable {k : Type u} [Field k] [IsAlgClosed k] {U : Variety k}
    {p : ℕ} [CharP k p]

theorem lowerRestart (hp : p.Prime) (s : Stage U) (h : Restart s 0) :
    ∃ G, KltPair s.K G ∧ Ample s.π (s.B-G) := by
  obtain ⟨X,T,q,a,b,L,G,A,A',hn,hq,hf,hd,he,hsmall,ht,_,⟨M,N,hm,hn',hle⟩,
    ha,_,hA,_,htA,hA'⟩ := h
  rw [zero_smul,add_zero] at hn'
  let φ : BirationalContraction q :=
    ⟨s.X,s.pair.1.2.1.1,s.π,s.proj,T,hn,a,b,he,fun E hE =>
      by_contra fun hh => hsmall E hh hE⟩
  have hpull : PullsTo b (s.K+s.B+(0 : Divisor s.X)) N := by simpa using hn'
  obtain ⟨D,hD,hr,_,hA⟩ := Directed.restore_fraction hp φ hq hf hd s.fac s.pair ht
    (le_refl (0 : Divisor s.X)) hm hpull hle ha hA htA hA'
  have hf' : QCartier (Floor D) := by
    apply s.fac
    intro P
    change ∃ z : ℤ, (if D P = 1 then (1 : ℝ) else 0) = (z : ℝ)
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  obtain ⟨J,hJ,hamp⟩ := lowerFraction hp s.proj hD hf' hA
  exact ⟨J,hJ,ampleOfRealEquivalent φ.normal s.proj (realCartierOfFactorial s.fac _) hamp
    (hr.symm.sub (RelLinEq.refl _ J))⟩

end BCHM.BPF.Face
end
