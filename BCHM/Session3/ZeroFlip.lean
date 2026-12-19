module
public import BCHM.Session3.ZeroCut
import BCHM.Session2.ResolutionLocal
import BCHM.Session2.Sections
import BCHM.Session3.GStepsNormalizeFloor
import BCHM.Induction
import BCHM.GraphsSteps
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Contraction
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Local finite generation from the zero-slope comparison, with uniqueness
of the cut obtained from the full fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session3.Zero
open Comparison Graphs
variable {k : Type u} [Field k] [IsAlgClosed k] {X V : Variety k}

theorem zero_flip {p : ℕ} [CharP k p] (hp : p.Prime)
    (range : InRange p X) (hd : 3 ≤ topologicalKrullDim X.S) (D : TwoFloors X V)
    (rank : RankOne D.f.f) (hz : D.ρ = 0) (off : OffSecond D) : HasFlip D := by
  obtain ⟨n,e⟩ := dimensionNat X
  have h := range.2
  rw [e] at h
  have hnp : n < p := by exact_mod_cast h
  have h5 := range.1
  apply CrossingLocal.fromUniqueCut hp e (byDimension p (n-1) hp (by omega)) range hd D rank hz.ge (fun _ => off)
  intro y hy hs ha
  have := isProper_of_isProjectiveMorphism _ D.f.projective.1
  have hc := D.f.f.isConnected_preimage_singleton_of_isIso_app D.contr.2.2.2 y
  have he : support D.A.divisor = D.A.locus := by simp [support,Prime.divisor]
  have hfull : D.f.f ⁻¹' {y} ⊆ D.A.locus := by
    rw [← he] at ha ⊢
    exact saturatedSupport D.f D.contr D.dlt.1.2.1.1 _ (primeEffective D.A)
      (zero_nef D hz) y hy ha
  obtain ⟨N,hN,himage,hdim⟩ := normalizeFloor D.S
  exact zeroCut hp range D N hN himage hdim y hfull hc hs ha

end BCHM.Session3.Zero
end
