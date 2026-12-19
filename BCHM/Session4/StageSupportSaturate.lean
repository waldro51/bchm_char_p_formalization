module

public import BCHM.BasePointFreeStages
import BCHM.Session4.FibreDimensions

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical
universe u
namespace BCHM.BPF
open Session4
variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    {π : X.S ⟶ U.S}

/-- Closed-fibre saturation propagates to all points because failure of
saturation would be a nonempty locally closed subset of the source. -/
theorem supportSaturated (hx : IsNormal X.S) (hc : Contraction π)
    (D : Divisor X) (hq : QCartier D) (he : 0 ≤ D) (hn : Nef π (-D)) :
    π ⁻¹' (π '' support D) = support D := by
  have : IsProper π := isProper_of_isProjectiveMorphism _ hc.1.1
  have := finiteTypeStructure X
  have : JacobsonSpace X.S := LocallyOfFiniteType.jacobsonSpace X.toSpec
  have hC : IsClosed (support D) := isClosedDivisorSupport D
  have hF : IsClosed (π ⁻¹' (π '' support D)) :=
    (π.isClosedMap _ hC).preimage π.continuous
  refine Set.Subset.antisymm ?_ (fun x hx' => ⟨x,hx',rfl⟩)
  intro x hx'
  by_contra hnot
  obtain ⟨w,⟨hw,hnw⟩,hwc⟩ := nonempty_inter_closedPoints
    (show ((π ⁻¹' (π '' support D)) ∩ (support D)ᶜ).Nonempty from ⟨x,hx',hnot⟩)
    (hF.isLocallyClosed.inter hC.isOpen_compl.isLocallyClosed)
  obtain ⟨a,ha,haw⟩ := hw
  have hy : IsClosed ({π w} : Set U.S) := by
    rw [← Set.image_singleton]
    exact π.isClosedMap _ hwc
  exact hnw (supportSaturatedOfConnectedClosedFibre hx hc D hq he hn (π w) hy
    (connectedSingleton hx hc (π w)) ⟨a,haw,ha⟩ rfl)

theorem ConnectedOver.preimageBase {F : Set U.S}
    (hc : ConnectedOver π Set.univ) : ConnectedOver π (π ⁻¹' F) := by
  intro K _ _ g
  let y := g (genericPoint (Spec (.of K)))
  have hy (x : (pullback π g : Scheme.{u})) : π (pullback.fst π g x) = y := by
    change (pullback.fst π g ≫ π) x = _
    rw [pullback.condition]
    exact congrArg g (Subsingleton.elim _ _)
  by_cases h : y ∈ F
  · have he : (pullback.fst π g) ⁻¹' π ⁻¹' F = Set.univ := by
      ext x
      change π (pullback.fst π g x) ∈ F ↔ _
      rw [hy]
      simp [h]
    rw [he]
    simpa using hc K g
  have he : (pullback.fst π g) ⁻¹' π ⁻¹' F = ∅ := by
    ext x
    change π (pullback.fst π g x) ∈ F ↔ _
    rw [hy]
    simp [h]
  rw [he]
  exact isPreconnected_empty

end BCHM.BPF
end
