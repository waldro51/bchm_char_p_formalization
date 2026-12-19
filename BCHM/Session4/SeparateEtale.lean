module

public import BCHM.Session4.ClopenLift
import StacksFrontier.AlgebraicGeometry.Fibres.ClopenFibreEtaleExtension
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}

-- @proof conn:etale | 10386 | hard
/-- A geometrically disconnected fibre of a closed support on a normal
contraction gives two disjoint closed groups with intersecting images after
passing to a connected affine étale neighbourhood of the base. -/
theorem separateEtale [IsAlgClosed k] (hx : IsNormal X.S) (hc : Contraction π)
    (F : Set X.S) (hf : IsClosed F) (hn : ¬ ConnectedOver π F) :
    ∃ (V : Variety k) (f : V.S ⟶ U.S) (Y : Variety k) (g : Y.S ⟶ X.S)
      (v : Y.S ⟶ V.S) (A B : Set Y.S),
      IsAffine V.S ∧ Etale f ∧ f ≫ U.toSpec = V.toSpec ∧ IsNormal Y.S ∧
      IsPullback g v π f ∧ Contraction v ∧ g ⁻¹' F = A ∪ B ∧ SplitSupport v A B := by
  have := isProper_of_isProjectiveMorphism _ hc.1.1
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨F,hf⟩ : Closeds X.S)
  let d := I.subschemeι
  have heq : Set.range d = F :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  rw [← heq] at hn ⊢
  obtain ⟨y,C,_,hC,hne,hne'⟩ := Session4.Separate.disconnectedClosed d π hn
  obtain ⟨R,τ,_,z,hz,D,hD,hD'⟩ :=
    exists_etale_isClopen_extension_of_isProper (d ≫ π) y C hC
  exact Session4.Separate.refineExtension hx hc d y C hne hne' τ z hz D hD hD'

end BCHM.BPF
end
