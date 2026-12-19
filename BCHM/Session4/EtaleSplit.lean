module

public import BCHM.Session4.InductionBound
public import BCHM.Session4.EtDlt
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Session4.EtaleChange
open BPF
variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [InductionBound.{u} p] [CharP k p]
    {X U : Variety k} {π : X.S ⟶ U.S} {K Δ : Divisor X}

/-- Transport an actual separation of the base-changed floor to an
affine dlt pair, with the same dimension and negative adjoint margin. -/
theorem affineSplit (hp : p.Prime)
    (hd : InScope p X) (hc : Contraction π) (h : Dlt K Δ) (hq : RationalDiv Δ)
    (hf : QCartier (Floor Δ)) (ha : Ample π (-(K+Δ)))
    {V Y : Variety k} {f : V.S ⟶ U.S} {g : Y.S ⟶ X.S} {v : Y.S ⟶ V.S}
    (hu : IsAffine V.S) (he : Etale f) (heq : f ≫ U.toSpec = V.toSpec)
    (hy : IsNormal Y.S) (hsq : IsPullback g v π f) (hv : Contraction v)
    (A B : Set Y.S) (hu' : g ⁻¹' FloorLocus Δ = A ∪ B) :
    InScope p Y ∧ ∃ L G : Divisor Y, Dlt L G ∧ RationalDiv G ∧ QCartier (Floor G) ∧
      Ample v (-(L+G)) ∧ A ∪ B = FloorLocus G := by
  have := U.quasiProjective.isSeparated
  have : IsAffineHom (f ≫ U.toSpec) := by rw [heq]; infer_instance
  have : IsAffineHom f := IsAffineHom.of_comp f U.toSpec
  have : IsAffineHom g := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : Etale g := MorphismProperty.of_isPullback hsq.flip he
  have hg : g ≫ X.toSpec = Y.toSpec := by
    rw [← hc.1.2,← Category.assoc,hsq.w,Category.assoc,heq,hv.1.2]
  obtain ⟨L,G,hl,hr,hf',he',ha'⟩ := pullPair hp g hg hy hsq.w h hq hf ha
  exact ⟨⟨hd.1,by rw [dimension g hg]; exact hd.2⟩,L,G,hl,hr,hf',ha',hu'.symm.trans he'.symm⟩

end BCHM.Session4.EtaleChange
end
