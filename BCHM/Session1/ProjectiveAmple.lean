module

public import BCHM.Session1.ChartDivisor
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceCharts.AffineOverBase

/-! A relatively very ample line bundle gives a relatively ample effective
Cartier divisor in the rational function convention of Main. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjectiveSpaceCharts
open Stacks.ProjectiveSpaceModuli Stacks.TwistPullbackPinned
open scoped Classical
universe u
namespace BCHM.Session1
variable {k : Type u} [Field k] {X U : Variety k}

theorem affine_inter_chart {T S : Scheme.{u}} {f : T ⟶ S} {W : T.Opens}
    (hW : IsAffineHom (W.ι ≫ f)) (V : S.affineOpens) :
    IsAffineOpen (W ⊓ f ⁻¹ᵁ V.val) := by
  have H := (V.property.preimage (W.ι ≫ f)).image_of_isOpenImmersion W.ι
  rwa [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] at H

theorem effectiveAmple (hx : IsNormal X.S) {π : X.S ⟶ U.S} (hπ : ProjectiveOver π) :
    ∃ D : Divisor X, AmpleCartier π D ∧ 0 ≤ D := by
  obtain ⟨n, f, hf, h⟩ := hπ.1
  let g := f ≫ projectiveSpaceOver.toIntegralAtUniverse n U.S
  apply ChartDivisor.ample_exists (pullbackCoordSection g) hx π
  · intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_coordChart_eq_top n U.S).ge
      (show f x ∈ (⊤ : (projectiveSpaceOver n U.S).Opens) from trivial))
    refine ⟨i, ?_⟩
    unfold nvCover
    rw [nvOpen_pullbackCoordSection]
    exact hi
  · intro i V
    unfold nvCover
    rw [nvOpen_pullbackCoordSection, ← h]
    exact (affine_inter_chart (isAffineHom_coordChart_structureMorphism n U.S i) V).preimage f
end BCHM.Session1
end
