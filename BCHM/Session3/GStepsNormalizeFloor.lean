module

public import BCHM.Types.Graphs
public import BCHM.Session4.AdjointPush
public import BCHM.Session4.ExDimension
public import BCHM.Session4.FibreDimensions
public import BCHM.Session5.MovMulti
public import BCHM.Session5.Principal
public import BCHM.Session5.Relative

/-! The dimension of the normalization of an arbitrary prime divisor.
This part is independent of the length and termination theorems. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Graphs
open Session1 Session4
variable {k : Type u} [Field k] {X : Variety k}

lemma normalizeFloor (E : Prime X) :
    ∃ N : PrimeNormalization E, ProjectiveOver N.ν ∧ Set.range N.ν = E.locus ∧
      topologicalKrullDim X.S = topologicalKrullDim N.T.S + 1 := by
  obtain ⟨R,i,hi,hc,he⟩ := NV.pointClosure E.val
  obtain ⟨T,a,ha,hf⟩ := Resolution.normalization R
  let N : PrimeNormalization E := ⟨R,T,i,hc,hi.2,he,a,hf,ha⟩
  have hh : ProjectiveOver N.ν :=
    ⟨IsProjectiveMorphism.comp a.projective.1 hi.1,
      by rw [PrimeNormalization.ν,Category.assoc,hi.2,a.projective.2]⟩
  refine ⟨N,hh,?_,?_⟩
  · change Set.range (a.f ≫ i) = E.locus
    rw [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr
      (Resolution.surjective a),Set.image_univ]
    exact he
  · have hdim : topologicalKrullDim R.S = topologicalKrullDim (closure {E.val}) :=
      (i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr he)).isHomeomorph.topologicalKrullDim_eq
    change topologicalKrullDim X.S = topologicalKrullDim T.S + 1
    rw [dimensionOfModification a,hdim,dimensionAt X E.val,E.property,WithBot.coe_one]

end BCHM.Graphs
end
