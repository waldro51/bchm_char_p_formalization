module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.StageSteinUnion
public import BCHM.Session4.StageComponentOverlap

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S} {K Δ L : Divisor X} {p d : ℕ} [InductionBound.{u} p] [CharP k p]

theorem unionStepFromInputs (hp : p.Prime) (I : Face.Inputs p k d)
    (hd : InScope p X) (hle : topologicalKrullDim X.S ≤ d)
    (hx : QFactorial X) (hπ : ProjectiveOver π)
    (h : Dlt K Δ) (hq : RationalDiv Δ) (hn : Nef π L)
    (hc : QCartier L) (ha : Ample π (L-(K+Δ))) (P : Prime X) (hp' : Δ P = 1)
    (E : Finset (Prime X)) (he : ∀ Q ∈ E, Δ Q = 1)
    (hs : SemiOn π L (⋃ Q ∈ E, Q.locus)) : SemiOn π L (P.locus ∪ ⋃ Q ∈ E, Q.locus) := by
  by_cases hP : P ∈ E
  · rwa [Set.union_eq_self_of_subset_left (show P.locus ⊆ ⋃ Q ∈ E, Q.locus from
      fun x h => Set.mem_iUnion₂.mpr ⟨P,hP,h⟩)]
  obtain ⟨N,m,M,Y,g,hν,him,hu,hm,hr,hst,hconn⟩ :=
    steinOverlap hp I hd hle hx hπ h hq hn hc ha P hp' E hP he
  exact semiOnSteinUnion hp h.1.2.1.1 hs N hν him hu hm hr hst hconn

end BCHM.BPF
end
