module

public import BCHM.Session4.JetPower
public import BCHM.Session4.PullLine
public import BCHM.Session2.FoundationsSheaf
public import StacksFrontier.AlgebraicGeometry.NormInvertible.PullbackGenerator
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.SheafOfModules RingedSpaceModuleAdjunction
open scoped Classical
universe u
namespace BCHM.BPF.Jets
variable {S T : Scheme.{u}} (P : Line S)

set_option backward.isDefEq.respectTransparency false in
/-- Identify the sheaf from the change of frame on the full overlaps. -/
def lineIso {M : S.Modules}
    (g : ∀ i, GeneratorSections S.toRingedSpace M (P.V i))
    (ht : ∀ i j, generatorRatioUnit M (P.V j ⊓ P.V i)
      (generatorRestrict M inf_le_left (g j)) (generatorRestrict M inf_le_right (g i)) =
        P.u j i) :
    M ≅ P.tensorModule 1 := by
  refine isoOfTransitionEq (X := S.toRingedSpace) (U := P.V) M g (frame P 1)
    P.cover.symm.le ?_
  intro i j V hi hj
  let D := generatorCocycle (X := S.toRingedSpace) (U := P.V) M g
  have he : D.transition i j (P.V j ⊓ P.V i) inf_le_right inf_le_left = P.u j i := ht i j
  have hi' : V ≤ P.V j ⊓ P.V i := le_inf hj hi
  refine Eq.trans ?_ ((P.moduleCocycle 1).generatorRatioUnit_chartGenerator
    P.cover.symm.le i j hi hj).symm
  change D.transition i j V hi hj = P.powerTransition 1 i j V hi hj
  rw [← D.restrict inf_le_right inf_le_left hi',he]
  simp only [Line.powerTransition,pow_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image sheaf has the pulled-back unit transition data. -/
def pullIso (b : T ⟶ S) :
    (modulePullback b.toLRSHom.toShHom).obj (P.tensorModule 1) ≅
      (P.pull b).tensorModule 1 := by
  let L := P.tensorModule 1
  let h := P.tensorModuleInvertible 1
  refine lineIso (P.pull b) (fun i => pullbackGenerator b L h (P.V i) (frame P 1 i)) ?_
  intro i j
  let V := P.V j ⊓ P.V i
  have hj : V ≤ P.V j := inf_le_left
  have hi : V ≤ P.V i := inf_le_right
  refine (congrArg₂ (generatorRatioUnit _ (b ⁻¹ᵁ V))
    (pullbackGenerator_restrict b L h hj (frame P 1 j))
    (pullbackGenerator_restrict b L h hi (frame P 1 i))).trans ?_
  refine (generatorRatioUnit_pullbackGenerator b L h V _ _).trans ?_
  change Units.map (b.app V).hom.toMonoidHom _ = Units.map (b.app V).hom.toMonoidHom (P.u j i)
  apply congrArg
  refine ((P.moduleCocycle 1).generatorRatioUnit_chartGenerator P.cover.symm.le i j hi hj).trans ?_
  change P.powerTransition 1 i j V hi hj = P.u j i
  apply Units.ext
  change S.presheaf.map (homOfLE (show V ≤ P.V j ⊓ P.V i from le_rfl)).op
    ((P.u j i).val ^ 1) = (P.u j i).val
  rw [pow_one,show (homOfLE (show V ≤ P.V j ⊓ P.V i from le_rfl)).op = 𝟙 (op V) from rfl,
    S.presheaf.map_id]
  rfl

variable {k : Type u} [Field k] {W : Variety k}
open Foundations.Rational

set_option backward.isDefEq.respectTransparency false in
theorem presentationIso (hw : IsNormal W.S) {Q : Line W.S} {D : Divisor W}
    (hp : Presents Q D) :
    Nonempty ((show W.S.Modules from sheaf hw D) ≅ Q.tensorModule 1) := by
  obtain ⟨f,hf,ht⟩ := hp
  let g (i : Q.I) : GeneratorSections W.S.toRingedSpace (sheaf hw D) (Q.V i) :=
    ⟨Foundations.Rational.frame hw D (hf i).1 (hf i).2,
      Foundations.Rational.trivial hw D (hf i).1 (hf i).2⟩
  refine ⟨lineIso Q g ?_⟩
  intro i j
  apply generatorRatioUnit_eq
  let V := Q.V j ⊓ Q.V i
  refine Subtype.ext (funext fun hv => ?_)
  have : Nonempty V := hv.down
  change (f i)⁻¹ = W.S.germToFunctionField V (Q.u j i).val * (f j)⁻¹
  rw [ht]
  have h₁ := (hf i).1
  have h₂ := (hf j).1
  field_simp

end BCHM.BPF.Jets
end
