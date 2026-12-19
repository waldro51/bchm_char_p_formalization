module

public import BCHM.Session2.FoundationsClosedFiber
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-!
# The component degree on a normalized curve

For the restriction of an invertible sheaf from the total space, passing
to the normalization leaves the degree unchanged.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.HProjective Stacks.AlgebraicGeometry.ComponentDegrees
open scoped Classical
universe u
namespace BCHM.Foundations.FlatFamily
variable {k : Type u} [Field k] {X : Variety k} {Y : Scheme.{u}}

abbrev RankOne {Z : Scheme.{u}} (L : Z.Modules) :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} L 1

def pulledDegree {Z S : Scheme.{u}} (g : Z ⟶ Spec (.of k)) [IsProper g]
    (hd : topologicalKrullDim Z ≤ 1) (j : Z ⟶ S) (L : S.Modules) [RankOne L] : ℤ :=
  @AlgebraicGeometry.curveDegree k _ Z g _ hd ((Scheme.Modules.pullback j).obj L) 1
    (isFiniteLocallyFreeOfRank_pullback j L 1)

theorem component (f : Y ⟶ Spec (.of k)) [IsProper f] (hp : IsHProjective f)
    (j : Y ⟶ X.S) [IsClosedImmersion j] (hj : j ≫ X.toSpec = f)
    (hd : topologicalKrullDim Y ≤ 1) (L : X.S.Modules) [RankOne L] (ξ : genericPointsOne Y) :
    ∃ A : Curve X, AlgebraicGeometry.IsFinite A.f ∧
      A.f (genericPoint A.T.S) = j ξ.val ∧
      (∀ z : A.T.F, ∃ t : X.F, RestrictsFunction A.f t z) ∧
      ∀ [IsProper A.T.toSpec], pulledDegree A.T.toSpec A.dim.le A.f L =
        @componentDegree k _ Y f _ hd ((Scheme.Modules.pullback j).obj L) 1
          (isFiniteLocallyFreeOfRank_pullback j L 1) ξ := by
  let b := reducedComponentι Y ξ
  have := isIntegral_reducedComponent Y ξ
  have := isProper_reducedComponentι_comp k f ξ
  have : IsLocallyNoetherian (reducedComponent Y ξ) :=
    LocallyOfFiniteType.isLocallyNoetherian (b ≫ f)
  have hb := IsHProjective.comp_isClosedImmersion b hp
  let V : Variety k := ⟨reducedComponent Y ξ,b ≫ f,hb.isHQuasiProjective⟩
  have hb' : b (genericPoint V.S) = ξ.val := reducedComponentι_genericPoint Y ξ
  obtain ⟨A,hA,hη,hbir,a,ha,hdeg⟩ := normalize (X := X) (V := V)
    (b ≫ j) (by rw [Category.assoc,hj]) (topologicalKrullDim_reducedComponent Y ξ) hb
  refine ⟨A,hA,hη.trans (congrArg j hb'),hbir,?_⟩
  intro hproper
  let M := (Scheme.Modules.pullback j).obj L
  have : RankOne M := isFiniteLocallyFreeOfRank_pullback j L 1
  let N := (Scheme.Modules.pullback b).obj M
  have : RankOne N := isFiniteLocallyFreeOfRank_pullback b M 1
  have : RankOne ((Scheme.Modules.pullback a).obj N) := isFiniteLocallyFreeOfRank_pullback a N 1
  have : RankOne ((Scheme.Modules.pullback A.f).obj L) :=
    isFiniteLocallyFreeOfRank_pullback A.f L 1
  let e : (Scheme.Modules.pullback a).obj N ≅ (Scheme.Modules.pullback A.f).obj L :=
    (Scheme.Modules.pullback a).mapIso ((Scheme.Modules.pullbackComp b j).app L) ≪≫
    (Scheme.Modules.pullbackComp a (b ≫ j)).app L ≪≫
    eqToIso (congrArg (fun g : A.T.S ⟶ X.S => (Scheme.Modules.pullback g).obj L) ha)
  exact (curveDegree_eq_of_iso k A.T.toSpec A.dim.le 1 e.symm).trans (hdeg N)

end BCHM.Foundations.FlatFamily
end
