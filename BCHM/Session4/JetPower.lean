module

public import BCHM.Session4.StageLineModule
public import StacksFrontier.AlgebraicGeometry.NormInvertible.ChartGeneratorRatio
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Reconstruction
public import StacksFrontier.AlgebraicGeometry.NormInvertible.TensorPowerGenerator
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder.Stalk
import StacksFrontier.AlgebraicGeometry.NormAmple.Nonvanishing

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.ModuleStalk Stacks.SheafOfModules
open scoped Classical
universe u
namespace BCHM.BPF.Jets
variable {S : Scheme.{u}} (P : Line S)

abbrev frame (n : ℕ) (i : P.I) :
    GeneratorSections S.toRingedSpace (P.tensorModule n) (P.V i) :=
  (P.moduleCocycle n).chartGenerator P.cover.symm.le i

theorem invModule (n : ℕ) : IsInvertibleModule S (P.tensorModule n) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
    (P.tensorModuleInvertible n)

set_option backward.isDefEq.respectTransparency false in
/-- The actual tensor powers have the transition functions raised to the
corresponding powers. This also holds on a nonnormal integral scheme. -/
def powerIso (n : ℕ) :
    letI : IsInvertibleModule S (P.tensorModule 1) := invModule P 1
    tensorPowModule S (P.tensorModule 1) (n : ℤ) ≅ P.tensorModule n := by
  let L := P.tensorModule 1
  have : AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.property L :=
    P.tensorModuleInvertible 1
  let e := Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso S L (n : ℤ)
  refine e.symm ≪≫ isoOfTransitionEq (X := S.toRingedSpace) (U := P.V) _
    (fun i => tensorPowerGenerator L (frame P 1 i) n) (frame P n) P.cover.symm.le ?_
  intro i j V hi hj
  rw [tensorPowerGenerator_restrict,tensorPowerGenerator_restrict,
    generatorRatioUnit_tensorPowerGenerator]
  unfold frame
  have hpow : (P.powerTransition 1 i j V hi hj)^n = P.powerTransition n i j V hi hj := by
    simp only [Line.powerTransition,pow_one,map_pow]
  exact (congrArg (fun a : Γ(S,V)ˣ => a^n) ((P.moduleCocycle 1).generatorRatioUnit_chartGenerator
    P.cover.symm.le i j hi hj)).trans (hpow.trans
      ((P.moduleCocycle n).generatorRatioUnit_chartGenerator P.cover.symm.le i j hi hj).symm)


variable {M : S.Modules} {V W : S.Opens}

def coord (s : Γ(M,⊤)) (g : GeneratorSections S.toRingedSpace M V) : Γ(S,V) :=
  generatorCoord M g (M.presheaf.map (homOfLE le_top).op s)

theorem coord_eq (s : Γ(M,⊤)) (g : GeneratorSections S.toRingedSpace M V) :
    coord s g • g.val = M.presheaf.map (homOfLE le_top).op s :=
  generatorCoord_smul_self M g _

set_option backward.isDefEq.respectTransparency false in
theorem coord_res (s : Γ(M,⊤)) (g : GeneratorSections S.toRingedSpace M V) (h : W ≤ V) :
    S.presheaf.map (homOfLE h).op (coord s g) = coord s (generatorRestrict M h g) := by
  refine (generatorCoord_restrict M h g (M.presheaf.map (homOfLE le_top).op s)).symm.trans ?_
  apply congrArg (generatorCoord M _)
  change M.presheaf.map (homOfLE h).op (M.presheaf.map (homOfLE le_top).op s) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem changeCoord (s : Γ(M,⊤)) (g f : GeneratorSections S.toRingedSpace M V) :
    coord s g = coord s f * (show Γ(S,V) from (generatorRatioUnit M V g f).val) := by
  have hh : f.val = (show Γ(S,V) from (generatorRatioUnit M V g f).val) • g.val :=
    generatorRatio_spec M V g f
  apply generatorCoord_unique M g
  rw [mul_smul,← hh]
  exact coord_eq s f

set_option backward.isDefEq.respectTransparency false in
theorem nonvanishing [AlgebraicGeometry.SheafOfModules.IsInvertible S.presheaf
    S.ringCatSheaf.property M] (s : Γ(M,⊤)) (g : GeneratorSections S.toRingedSpace M V)
    (x : S) (h : x ∈ V) :
    x ∈ nonvanishingLocus M s ↔ IsUnit (S.presheaf.germ V x h (coord s g)) := by
  have hgen : M.presheaf.germ V x h g.val ∉ maximalSmul M x :=
    notMem_maximalIdeal_smul_top_of_generator (X := S.toRingedSpace) M g x h
  change M.presheaf.germ ⊤ x trivial s ∉ maximalSmul M x ↔ _
  rw [← M.presheaf.germ_res_apply (homOfLE (show V ≤ ⊤ from le_top)) x h s,
    ← coord_eq s g,Scheme.Modules.germ_smul,smul_mem_maximalSmul_iff,not_or,not_not]
  exact and_iff_left hgen

theorem chartCoord {n : ℕ} (s : Γ(P.tensorModule n,⊤)) (i j : P.I)
    (V : S.Opens) (hi : V ≤ P.V i) (hj : V ≤ P.V j) :
    S.presheaf.map (homOfLE hi).op (coord s (frame P n i)) =
      S.presheaf.map (homOfLE hj).op (coord s (frame P n j)) *
        (P.powerTransition n j i V hj hi).val := by
  rw [coord_res,coord_res,changeCoord s _ (generatorRestrict _ hj (frame P n j))]
  exact congrArg (fun a : Γ(S,V)ˣ =>
    coord s (generatorRestrict _ hj (frame P n j)) * a.val)
      ((P.moduleCocycle n).generatorRatioUnit_chartGenerator P.cover.symm.le j i hj hi)

end BCHM.BPF.Jets
end
