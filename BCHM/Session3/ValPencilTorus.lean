module

public import BCHM.Session3.ValPencil
import BCHM.Session2.ResolutionPencilPole
import BCHM.Session2.ResolutionComposite
import BCHM.Session2.FiniteCover
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # Restoration of the boundary over the pencil torus -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Comparison.Pencil
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k}
variable {D : TwoFloors X W} {C : Crossing D} {J : PencilWeights C}

/-- The normalized graph is polarized over the source by the pole divisor. -/
lemma polarized (B : Pencil J) : B.Polarized := by
  have := isProper_of_isProjectiveMorphism B.r.f B.r.projective.1
  have h := (weightedPrincipal J).1
  have hz := (map_ne_zero B.r.pull).mpr h
  obtain ⟨H,hH⟩ := PencilReturn.poleExists hz
  have hc := (hH.generated B.gx.1 hz B.gx.2.1 B.r.f).1
  exact ⟨H,hH,Resolution.ample_cartier H hc (PencilReturn.graphAmple B.r h B.gx hH)⟩

/-- Over the torus, the exceptional prime and the strict transforms of
any components of a crossing divisor form a crossing divisor. -/
theorem sncAt_torus (B : Pencil J) (hb : B.Properties)
    {L : Divisor X} (hs : L D.S ≠ 0) (ha : L D.A ≠ 0) {G : Divisor B.Y}
    (hg : ∀ P, G P ≠ 0 → P = B.E ∨ ∃ Q : Prime X, L Q ≠ 0 ∧ B.r.f P.val = Q.val)
    (y : B.Y.S) (ht : B.f.f y ∈ B.torus) (hx : SNCAt L (B.r.f y)) :
    SNCAt G y :=
  B.sncAt_torus_of_polarized hb B.polarized hs ha hg y ht hx


/-- The same open works for all choices of coefficients on the restored components. -/
theorem sncOpen_torus (B : Pencil J) (hb : B.Properties) {L : Divisor X}
    (hs : L D.S ≠ 0) (ha : L D.A ≠ 0) (U : X.S.Opens) (hU : ∀ x ∈ U, SNCAt L x) :
    ∃ V : B.Y.S.Opens,
      (V : Set B.Y.S) = B.f.f ⁻¹' B.torus ∩ B.r.f ⁻¹' (U : Set X.S) ∧
      ∀ G : Divisor B.Y, (∀ P, G P ≠ 0 → P = B.E ∨ ∃ Q : Prime X, L Q ≠ 0 ∧ B.r.f P.val = Q.val) →
      ∀ y ∈ V, SNCAt G y := by
  have ht : IsOpen B.torus := (FiniteCover.regOpen _).inter (FiniteCover.regOpen _)
  exact ⟨⟨_,(ht.preimage B.f.f.continuous).inter (U.isOpen.preimage B.r.f.continuous)⟩,rfl,
    fun G hg y hy => B.sncAt_torus hb hs ha hg y hy.1 (hU _ hy.2)⟩

end BCHM.Comparison.Pencil
end
