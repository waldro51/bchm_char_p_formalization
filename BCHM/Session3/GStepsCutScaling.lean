module

public import BCHM.Session3.GStepsCutLift
public import BCHM.Session3.GStepsFiniteMarkings
public import BCHM.Session3.GStepsLimitAdjoint
import BCHM.Session5.MovNef
import BCHM.Session4.DirShiftBase
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! Scaled nef classes on a normalized prime shared by
both stopping arguments. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs.Cuts
open Session1 Session3 Session4 Directed SmallModels
variable {k : Type u} [Field k] [IsAlgClosed k]
    {V W : Variety k} {s : Stage V} {P : Prime s.X} {N : PrimeNormalization P}
    {A : OpenReplacement s P}

theorem Scaled.cartier (X : Scaled A N) : RCartier X.C := by
  obtain ⟨r,c,_,B,hB,_,he⟩ := restrictProper A.pair.1.2.1.1 X.scale
  exact ⟨r,c,B,fun i => (hB i).2.1,he⟩

theorem Scaled.nef (X : Scaled A N) (j : V.S ⟶ W.S) [IsOpenImmersion j]
    (hπ : ProjectiveOver (N.ν ≫ s.π ≫ j)) {v : ℝ} (hn : Nef s.π (s.D+v • s.C)) :
    Nef (N.ν ≫ s.π ≫ j) (X.L+X.Θ+v • X.C) := by
  have hf := cut_projective N
  have hp : ProjectiveOver (N.ν ≫ s.π) :=
    ⟨IsProjectiveMorphism.comp hf.1 s.proj.1,by rw [Category.assoc,s.proj.2,hf.2]⟩
  have hx := s.pair.1.2.1.1
  have h := NV.nefOfRestriction hx N.normal hp s.proj N.ν rfl
    (nef_change (s := s) A.rel hn)
    (restrictLinear X.toCut.restrict (restrictProper hx X.scale) v)
  apply (nefCurveCriterion _ hπ N.normal _ h.1).mpr
  intro C hC
  exact (nefCurveCriterion _ hp N.normal _ h.1).mp h C
    (fun u v => j.isOpenEmbedding.injective (hC u v))

end BCHM.Graphs.Cuts
end
