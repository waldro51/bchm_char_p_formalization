module

public import BCHM.Session1.ResiduePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.FiniteLimitsSets
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.GlobalStratification
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.IteratedRefinement

/-! A single global stratification suffices for the first three
higher direct images. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace BCHM.Session1.Lattice

variable (B : BigEtaleSite.{u})

local instance right_int {S T : B.Scheme} (f : T ⟶ S) :
    ((smallEtaleBaseChange B f).sheafPushforwardContinuous (ModuleCat.{u+1} ℤ)
      (Top B S) (Top B T)).IsRightAdjoint :=
  SmallEtale.isRightAdjointPushforward_moduleCat.{u,0,0} B ℤ f

local instance weak_int (S : B.Scheme) (V : SmallEtale B S.obj S.property) :
    HasWeakSheafify ((Top B S).over V) (ModuleCat.{u+1} ℤ) :=
  SmallEtale.hasWeakSheafifyOver_moduleCat.{u,0,0} B ℤ S V

abbrev constant_type (S : B.Scheme) (E : IntEt B S) :=
  Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant ℤ (Top B S) E

abbrev stratum_functor {S T : B.Scheme} (f : T ⟶ S) :=
  (smallEtaleBaseChange B f).sheafPullback (ModuleCat.{u+1} ℤ) (Top B S) (Top B T)

theorem common_strata (S : B.Scheme) [CompactSpace S.obj] [QuasiSeparatedSpace S.obj]
    (E : ℕ → IntEt B S) (h : ∀ q, q ≤ 2 → IsConstructibleModuleSheaf B S ℤ (E q)) :
    ∃ s : ConstructibleStratification B S ⊤, ∀ i q, q ≤ 2 →
      constant_type B (s.piece i) ((stratum_functor B (s.inclusion i)).obj (E q)) := by
  choose s hs using fun q : Fin 3 =>
    (isConstructibleModuleSheaf_iff_exists_stratification B S ℤ (E q.val)).mp
      (h q.val (Nat.le_of_lt_succ q.isLt))
  obtain ⟨r,hr⟩ := ConstructibleStratification.exists_refines_forall s
  refine ⟨r,fun i q hq => ?_⟩
  let j : Fin 3 := ⟨q,Nat.lt_succ_of_le hq⟩
  refine prop_strata_of_refines B (constant_type B) ?_ ?_ (F := E q) (hr j) (hs j) i
  · intro T F G e ht
    exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr (Top B T) ℤ e ht
  · intro T T' g _ F ht
    exact isFiniteTypeLocallyConstant_smallEtaleSheafPullback B ℤ g F ht

end BCHM.Session1.Lattice
end