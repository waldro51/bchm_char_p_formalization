module

public import BCHM.Session4.FibreBig
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.FibreProblem
variable {k : Type u} [Field k] {d : ℕ}

theorem generatedOfMaximalImage [IsAlgClosed k] {p : ℕ} [CharP k p] (hchar : p.Prime)
    (ih : ConnectedCase k d) (P : FibreProblem k (d+1))
    (ha : IsAffine P.Y) (hn : IsNormal P.X) (hi : IsIntegral P.X)
    (hy : IsIntegral P.Y) (he : topologicalKrullDim P.Y = ((d+1 : ℕ) : WithBot ℕ∞)) :
    P.Generated := by
  have := P.finite
  have := LocallyOfFiniteType.isLocallyNoetherian P.base
  have := isProper_of_isProjectiveMorphism _ P.projective
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  have hqp := Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform P.base
    (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom P.base P.finite)
  let Y : Variety k := ⟨P.Y,P.base,hqp⟩
  let X : Variety k := ⟨P.X,P.π ≫ P.base,
    Resolution.quasiProjective_comp (X := Y) P.π P.projective⟩
  have hd : topologicalKrullDim P.X = topologicalKrullDim P.Y :=
    le_antisymm (P.dim.trans he.ge)
      (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
        P.π P.π.continuous P.surjective (Or.inl P.π.isClosedMap.specializingMap))
  exact generatedOfEqualDimension (X := X) (Y := Y) (π := P.π) (L := P.L) hchar ih
    hn ⟨P.projective,rfl⟩ P.surjective P.dim hd P.fibres

/-- A smaller base is handled by the diagonal argument. For a
maximal-dimensional base one applies Frobenius extension instead. -/
theorem generatedOfGenericTriviality [IsAlgClosed k] {p : ℕ} [CharP k p] (hchar : p.Prime)
    (ih : ConnectedCase k d) (P : FibreProblem k (d+1)) (hx : IsNormal P.X) (hi : IsIntegral P.X)
    (hy : IsIntegral P.Y) (hg : TrivialPower P.L (P.π.fiberι (genericPoint P.Y))) :
    P.Generated :=
  trivialOfMaximalImage ih (fun Q ha hn hI hJ he _ =>
    generatedOfMaximalImage hchar ih Q ha hn hI hJ he) P hx hi hy hg

end BCHM.BPF.FibreProblem
end
