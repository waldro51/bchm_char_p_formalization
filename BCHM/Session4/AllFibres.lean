module
public import BCHM.Session4.FibreGeneration
public import BCHM.Session4.StageScalarDescent
public import BCHM.Session4.PullLine
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {S B : Scheme.{u}} {k : Type u} [Field k]

theorem allFibresProof [IsAlgClosed k] [Uncountable k]
    (b : B ⟶ Spec (CommRingCat.of k)) (hb : LocallyOfFiniteType b)
    (π : S ⟶ B) (hπ : IsHProjective π)
    (L : Line S) (h : ∀ y : B, IsClosed ({y} : Set B) → Fibrewise π L y) :
    ∀ y : B, Fibrewise π L y := by
  have := isProper_of_isProjectiveMorphism _ hπ
  intro y
  obtain ⟨F,_,e,n,hn,hg⟩ := Session4.Fibre.overExtension b π L h y
  letI : Algebra (B.residueField y) F := e.hom.toAlgebra
  let i := pullback.fst (π.fiberToSpecResidueField y) (Spec.map e)
  have hs := (generatesPull L (π.fiberι y) i n ⊤).mpr hg
  have hdown := ScalarChange.generates (k := ↥(B.residueField y)) (K := F)
    (IsPullback.of_hasPullback (π.fiberToSpecResidueField y) (Spec.map e))
    (L.pull (π.fiberι y)) n ⊤ hs
  exact ⟨n,hn,by simpa using (generatesPull L (π.fiberι y) (𝟙 _) n ⊤).mp hdown⟩

end BCHM.BPF
end
