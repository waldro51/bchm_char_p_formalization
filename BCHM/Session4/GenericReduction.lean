module

public import BCHM.Session4.FibreAffine
public import BCHM.Session4.GenericContraction
public import BCHM.Session4.ConnectedFinite
public import StacksFrontier.Topology.Dimension.SpecializingSurjection
public import StacksFrontier.AlgebraicGeometry.HProjective.QuasiProjective

/-! Reducing the normal and generically trivial cases to affine integral bases. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF.FibreProblem
variable {k : Type u} [Field k] {d : ℕ}

/-- A reduced source factors through the reduction of its affine image.
This does not change the relative generation problem. -/
theorem normalOfAffineIntegral
    (h : ∀ P : FibreProblem k d, IsAffine P.Y → IsNormal P.X →
      IsIntegral P.X → IsIntegral P.Y → P.Generated) : NormalCase k d := by
  apply normalOfAffine
  intro P ha hn hi
  obtain ⟨T,hT,i,hc,hr⟩ := closureScheme (P.π (genericPoint P.X))
  have hsub : Set.range P.π ⊆ Set.range i := by
    rw [hr]
    rintro _ ⟨x,rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map P.π.continuous)
  obtain ⟨g,he⟩ := liftReduced i P.π hsub
  have hp : IsHProjective g := IsProjectiveMorphism.of_comp g i (by rw [he]; exact P.projective)
  have hs : Function.Surjective g := by
    intro t
    obtain ⟨x,hx⟩ := P.surjective (i t)
    exact ⟨x,i.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply,he,hx])⟩
  have hb : IsPullback (𝟙 P.X) g P.π i :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp,he]⟩
  have := P.finite
  have : IsAffine T := isAffine_of_isAffineHom i
  let Q : FibreProblem k d := ⟨P.X,T,i ≫ P.base,inferInstance,inferInstance,g,hp,P.dim,hs,
    P.connected.baseChange hb,P.L,Fibrewise.factor P.fibres g i he⟩
  obtain ⟨n,hn',hg⟩ := h Q ‹IsAffine T› hn hi hT
  refine ⟨n,hn',fun O => ?_⟩
  rw [← he,← Category.assoc]
  exact hg ⟨i ⁻¹ᵁ O.1,O.2.preimage i⟩

/-- Once the equal-dimensional case is available, the generically
trivial step follows by applying the smaller-dimensional contraction
argument to the original morphism. -/
theorem trivialOfMaximalImage [IsAlgClosed k] (ih : ConnectedCase k d)
    (h : ∀ P : FibreProblem k (d+1), IsAffine P.Y → IsNormal P.X → IsIntegral P.X →
      ∀ (_ : IsIntegral P.Y), topologicalKrullDim P.Y = ((d+1 : ℕ) : WithBot ℕ∞) →
        TrivialPower P.L (P.π.fiberι (genericPoint P.Y)) → P.Generated)
    (P : FibreProblem k (d+1)) (hn : IsNormal P.X) (hi : IsIntegral P.X)
    (hy : IsIntegral P.Y) (hg : TrivialPower P.L (P.π.fiberι (genericPoint P.Y))) :
    P.Generated := by
  refine trivialOfAffine ?_ P hn hi hy hg
  intro Q ha hx hi hy hg
  have := Q.finite
  have := LocallyOfFiniteType.isLocallyNoetherian Q.base
  have := isProper_of_isProjectiveMorphism _ Q.projective
  have := LocallyOfFiniteType.isLocallyNoetherian Q.π
  have hqp := Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine
    Stacks.VeryAmplePowersUniformDegree.immersionTwistGapUniform Q.base
    (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom Q.base Q.finite)
  let Z : Variety k := ⟨Q.Y,Q.base,hqp⟩
  let C : Variety k := ⟨Q.X,Q.π ≫ Q.base,
    Resolution.quasiProjective_comp (X := Z) Q.π Q.projective⟩
  by_cases hd : topologicalKrullDim Q.Y ≤ d
  · exact fromGenericContraction (C := C) (Z := Z) ih Q hx (𝟙 Q.X)
      (Resolution.finiteProjective (X := C) (𝟙 Q.X)) (fun x => ⟨x,rfl⟩)
      Q.π ⟨Q.projective,rfl⟩ Q.surjective (𝟙 Q.Y)
      (by change Q.π ≫ 𝟙 Q.Y = 𝟙 Q.X ≫ Q.π; simp) hd
      (by change TrivialPower Q.L (Q.π.fiberι (genericPoint Q.Y) ≫ 𝟙 Q.X); rwa [Category.comp_id])
  · apply h Q ha hx hi hy _ hg
    have hl := (Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      Q.π Q.π.continuous Q.surjective (Or.inl Q.π.isClosedMap.specializingMap)).trans Q.dim
    obtain ⟨n,he⟩ := Session4.dimensionNatural Z
    change topologicalKrullDim Q.Y = (n : WithBot ℕ∞) at he
    rw [he] at hd hl ⊢
    exact le_antisymm hl (Nat.cast_le.mpr (Nat.succ_le_of_lt (lt_of_not_ge
      (fun hn => hd (Nat.cast_le.mpr hn)))))

end BCHM.BPF.FibreProblem
end
