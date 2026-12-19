module

public import BCHM.Applications
public import BCHM.Session4.FlatStrict
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FiniteTypeStrictTransformFlattening

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Applications
variable {k : Type u} [Field k] {X U : Variety k}

-- @proof stacks:0815 | 11251 | research
/-- A modification of a normal base, unchanged over the prescribed flat open,
makes the integral main transform flat and projective. Its normalization is
finite and equidimensional over the modified base. -/
theorem flatMainTransform [IsAlgClosed k] (π : X.S ⟶ U.S)
    (hp : ProjectiveOver π) (hu : IsNormal U.S) (hs : Function.Surjective π)
    (V : U.S.Opens) (hv : genericPoint U.S ∈ V) (hf : Flat (π ∣_ V)) :
    ∃ (B T W : Variety k) (b : Modification B U) (a : Modification T X)
      (g : T.S ⟶ B.S) (c : Modification W T) (n : ℕ),
      IsNormal B.S ∧ IsIso (b.f ∣_ V) ∧ IsIso (a.f ∣_ (π ⁻¹ᵁ V)) ∧
      (∃ h : a.f ≫ π = g ≫ b.f, IsClosedImmersion (pullback.lift a.f g h)) ∧
      ProjectiveOver g ∧ Flat g ∧
      IsNormal W.S ∧ AlgebraicGeometry.IsFinite c.f ∧
      topologicalKrullDim X.S = topologicalKrullDim U.S + n ∧ Equidimensional (c.f ≫ g) n := by
  have := isProper_of_isProjectiveMorphism _ hp.1
  have := Session4.finiteTypeStructure U
  have := U.compact
  have : AlgebraicGeometry.IsNoetherian U.S := {}
  have : LocallyOfFinitePresentation π := inferInstance
  obtain ⟨I,_,hI,_,hflat⟩ :=
    exists_isAdmissibleBlowup_flat_strictTransform_of_locallyOfFiniteType π V
      (NoetherianSpace.isCompact _)
  obtain ⟨B,T,b,a,g,hb,hi,ha,he,hg,hf'⟩ :=
    Session4.normalizedStrictTransform π hp hu hs V hv I hI hflat
  obtain ⟨W,c,n,hw,hc,hd,heq⟩ := finishFlatTransform hp hs b a g hf'
  exact ⟨B,T,W,b,a,g,c,n,hb,hi,ha,he,hg,hf',hw,hc,hd,heq⟩

end BCHM.Applications
end
end
