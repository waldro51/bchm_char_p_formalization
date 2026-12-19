module

public import BCHM.Session4.FiniteDescentProblem
public import BCHM.Session4.FibreAffine
public import BCHM.Session4.PatchFinite
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Noetherian
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.AlgebraicGeometry.Geometrically.Connected

/-! Normalization and Stein factorization reduce the fibre criterion
to finite descent over affine opens. The components of the normalization
need not have the same dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {d : ℕ} {X Y Z N : Scheme.{u}}

/-- Stein factorization allows a normal integral source to have
disconnected fibres and non-surjective structure morphism. -/
theorem NormalCase.overAffine (ha : NormalCase k d)
    (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType b] [IsAffine Y]
    (π : X ⟶ Y) (hp : IsHProjective π) (hd : topologicalKrullDim X ≤ d)
    [IsIntegral X] [IsNormal X] (L : Line X) (hf : ∀ y, Fibrewise π L y) :
    ∃ m : ℕ, 0 < m ∧ Generates L (𝟙 X) m ⊤ := by
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := isProper_of_isProjectiveMorphism _ hp
  obtain ⟨T,g,q,⟨H⟩⟩ := Stacks.SteinFactorization.exists_isSteinFactorization π
  have := H.isFinite
  have := H.geometricallyConnected
  have hc : ConnectedOver g Set.univ := by
    intro K _ _ u
    have := GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd g u)
    rw [Set.preimage_univ]
    exact isPreconnected_univ
  have hproj : IsHProjective g := IsProjectiveMorphism.of_comp g q (by rwa [H.comp])
  have : IsAffine T := isAffine_of_isAffineHom q
  let P : FibreProblem k d := ⟨X,T,q ≫ b,inferInstance,inferInstance,g,hproj,hd,g.surjective,
    hc,L,Fibrewise.factor hf g q H.comp⟩
  obtain ⟨m,hm,hg⟩ := ha P ‹IsNormal X› ‹IsIntegral X›
  exact ⟨m,hm,hg ⟨⊤,isAffineOpen_top T⟩⟩

theorem finiteDimensionBound (b : X ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (g : N ⟶ X) [IsFinite g] : topologicalKrullDim N ≤ topologicalKrullDim X := by
  have h : ∀ x, topologicalKrullDim (g.fiber x) ≤ (0 : ℕ) := fun x => by
    simpa using topologicalKrullDim_zero_of_discreteTopology (g.fiber x)
  have hd := topologicalKrullDim_le_add_of_topologicalKrullDimAt_fiber_le k
    (g ≫ b) b g rfl (topologicalKrullDimAt_fiber_le_of_topologicalKrullDim_fiber_le g h) le_rfl
  simpa using hd

theorem FibreProblem.finiteNormalGeneration (ha : NormalCase k d)
    (P : FibreProblem k d) [IsAffine P.Y] (g : N ⟶ P.X) [IsFinite g] (hn : IsNormal N) :
    SemiPull P.π P.L g := by
  have := P.finite
  have := P.compact
  have := LocallyOfFiniteType.isLocallyNoetherian P.base
  have := isProper_of_isProjectiveMorphism _ P.projective
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have := QuasiCompact.compactSpace_of_compactSpace g
  have hall : ∃ m : ℕ, 0 < m ∧ Generates (P.L.pull g) (𝟙 N) m ⊤ := by
    apply normalGeneratorsOfComponents hn
    intro Z hI hN j hj hc
    have : IsClosedImmersion j := IsClosedImmersion.of_isPreimmersion j hc
    have hp := Patch.projectiveOfFiniteOver P.π P.projective (j ≫ g)
    have hd := (finiteDimensionBound (P.π ≫ P.base) (j ≫ g)).trans P.dim
    obtain ⟨m,hm,hg⟩ := ha.overAffine P.base ((j ≫ g) ≫ P.π) hp hd
      (P.L.pull (j ≫ g)) (Fibrewise.precompose P.fibres (j ≫ g))
    refine ⟨m,hm,?_⟩
    rw [generatesPull,Category.id_comp,generatesPull]
    rwa [generatesPull,Category.id_comp] at hg
  obtain ⟨m,hm,hg⟩ := hall
  rw [generatesPull,Category.id_comp] at hg
  exact ⟨m,hm,fun _ => hg.smaller le_top⟩

theorem FibreProblem.affineOfFinite (ha : NormalCase k d) (h : AffineFiniteDescent k)
    (P : FibreProblem k d) [IsAffine P.Y] : P.Generated := by
  have := P.finite
  have := isProper_of_isProjectiveMorphism _ P.projective
  let p := P.π ≫ P.base
  have : LocallyOfFiniteType p := inferInstance
  let hX := finite_irreducibleComponents_of_locallyOfFiniteType k p
  let ν := P.X.normalization hX
  have : IsFinite ν := isFinite_normalizationOverField k p
  have : IsDominant ν := isDominant_normalizationOverField k p
  have hs : Function.Surjective ν := by
    apply Set.range_eq_univ.mp
    rw [← ν.denseRange.closure_range,ν.isClosedMap.isClosed_range.closure_eq]
  exact h P.base P.π P.L P.fibres ν hs
    (P.finiteNormalGeneration ha ν (P.X.isNormal_normalizationScheme hX))

/-- The same finite-descent theorem suffices for reduced sources with
trivial powers on fibres and for the general connected step. -/
theorem connectedCaseOfFinite (ha : NormalCase k d) (h : AffineFiniteDescent k) :
    ConnectedCase k d := by
  intro P
  refine P.ofAffinePowers (fun A _ => ?_)
  have : IsAffine (P.overAffine A).Y := A.2
  exact (P.overAffine A).affineOfFinite ha h

theorem reducedTrivialCaseOfFinite (ha : NormalCase k d) (h : AffineFiniteDescent k) :
    ReducedTrivialCase k d := fun P _ _ => connectedCaseOfFinite ha h P

end BCHM.BPF
end
