module

public import BCHM.Session4.FibreStein
public import BCHM.Session4.NormalSchemes
public import BCHM.Session4.RationalFrames
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! A lower-dimensional multisection is enough for the last step of
normal induction once the relative orders agree on an integral cover. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.BPF
variable {X Y T B : Scheme.{u}} {k : Type u} [Field k] {d : ℕ}

theorem Fibrewise.precompose {π : X ⟶ B} {L : Line X}
    (h : ∀ y : B, Fibrewise π L y) (i : T ⟶ X) (y : B) :
    Fibrewise (i ≫ π) (L.pull i) y := by
  obtain ⟨n,hn,hg⟩ := h y
  let j : (i ≫ π).fiber y ⟶ π.fiber y := pullback.lift
    ((i ≫ π).fiberι y ≫ i) ((i ≫ π).fiberToSpecResidueField y)
    (by rw [Category.assoc,Scheme.Hom.fiber_fac])
  have hj : j ≫ π.fiberι y = (i ≫ π).fiberι y ≫ i := pullback.lift_fst _ _ _
  exact ⟨n,hn,(generatesPull _ _ _ _ _).mpr (hj ▸ hg.pullTop j)⟩

/-- Pull fibrewise generation back to a multisection, use induction
there, compare powers on a common cover, then descend to the normal
source. The multisection need not be finite over the quotient. -/
theorem FibreProblem.postGraph (ih : ConnectedCase k d) (P : FibreProblem k (d+1))
    (hn : IsNormal P.X) [IsIntegral Y] (f : Y ⟶ P.X)
    (hf : IsProper f) (hs : Function.Surjective f)
    (i : T ⟶ P.X) (hp : IsHProjective (i ≫ P.π)) (ht : topologicalKrullDim T ≤ d)
    (q : Y ⟶ T) (he : q ≫ i ≫ P.π = f ≫ P.π)
    {m : ℕ} (hm : 0 < m)
    {r : RationalFrames P.L f m} {s : RationalFrames P.L (q ≫ i) m}
    (ho : r.SameOrders s) : P.Generated := by
  have hπ := isProper_of_isProjectiveMorphism _ P.projective
  obtain ⟨n,hpos,h⟩ := steinReductionAt ih P.base P.finite P.compact (i ≫ P.π) hp ht
    (P.L.pull i) (Fibrewise.precompose P.fibres i)
  refine normalDescentCompact P.base P.finite P.compact P.π hπ f hf hs hn P.L
    ⟨m*n,Nat.mul_pos hm hpos,fun A => ?_⟩
  have hA := h A
  rw [Category.id_comp,generatesPull,Category.id_comp] at hA
  rw [← he]
  exact RationalFrames.compare ho (hA.pullOpen q)

end BCHM.BPF
end
