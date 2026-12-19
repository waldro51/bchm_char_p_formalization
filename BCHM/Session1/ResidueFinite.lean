module

public import BCHM.Session1.ResidueConstant
public import BCHM.Session1.ResidueGeometry
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperDirectImageConstructible
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BoundedSmallEtaleSiteComparison
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Limits
public import StacksFrontier.AlgebraicGeometry.Topologies.SmallEtaleDenseSubsite
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Tactic.NormNum

/-! Finite rank of the relative Picard degree pairing. The proper
direct image theorem is used only for one coefficient exponent. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.HProjective
open Stacks.EtaleCohomology
attribute [local instance] Stacks.Sites.FibredCategory.hasSheafify_addCommGrpCat
attribute [local instance high] AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology
  ModuleCat.hasLimitsOfSize
universe u
namespace BCHM.Session1.Lattice

attribute [local instance] right_int weak_int

variable {k : Type u} [Field k] [IsAlgClosed k] {X U : Variety k}
    (π : X.S ⟶ U.S) (hπ : ProjectiveOver π) (hx : IsNormal X.S)

include hπ hx

theorem relative_rank_aux (B : BigEtaleSite.{u}) (hX : B.Contains X.S) (hU : B.Contains U.S)
    {ℓ : ℕ} (hℓ : 1 < ℓ) (hu : (ℓ : k) ≠ 0) :
    ∃ d, ∀ b : Fin d → {D : Divisor X // Cartier D}, ¬ LinearIndependent ℝ
      (fun i (C : {C : Curve X // C.Vertical π}) => degree C.val (b i).val) := by
  have hp : IsProper π := isProper_of_isProjectiveMorphism π hπ.1
  have := U.compact
  have hn : AlgebraicGeometry.IsNoetherian U.S := ⟨⟩
  let S := B.obj U.S hU
  have : AlgebraicGeometry.IsNoetherian S.obj := hn
  let J := Top B S
  let ρ := SmallEtale.toEtaleSite B U.S hU
  have : ρ.IsContinuous J U.S.smallEtaleTopology := SmallEtale.isContinuous_toEtaleSite B U.S hU
  have : (ρ ⋙ Stacks.EtaleCohomology.smallEtaleBaseChange π).IsContinuous J X.S.smallEtaleTopology :=
    Functor.isContinuous_comp ρ _ J U.S.smallEtaleTopology _
  have : HasSheafify J AddCommGrpCat.{u+1} := by unfold J Top; infer_instance
  have : HasSheafify J (ModuleCat.{u+1} ℤ) := SmallEtale.hasSheafify_moduleCat.{u,0,0} B S ℤ
  have := etaleModules_hasSheafify.{u,0} ℤ X.S
  have := etaleModules_hasSheafify.{u,0} ℤ U.S
  have : (restrictInt J ρ).IsEquivalence :=
    (SmallEtale.sheafEquiv B U.S hU (ModuleCat.{u+1} ℤ)).isEquivalence_inverse
  have : (intImage π).Additive := ⟨by intros; rfl⟩
  have : (imageFunctor π J ρ).Additive := image_additive π J ρ
  have : PreservesFiniteLimits (imageFunctor π J ρ) := image_limits π J ρ
  have hl := Nat.zero_lt_of_lt hℓ
  obtain ⟨M,hc,ht,⟨a⟩⟩ := module_roots B X hX hl hu
  let E (q : ℕ) := (restrictInt J ρ).obj (((intImage π).rightDerived q).obj M)
  let G (q : ℕ) := ((imageFunctor π J ρ).rightDerived q).obj (μ X.S ℓ 1)
  have hE (q : ℕ) (_ : q ≤ 2) : IsConstructibleModuleSheaf B S ℤ (E q) :=
    isConstructibleEtaleModule_rightDerived_etaleModuleDirectImage_of_isProper B π hX hU
      (lowerShriekConstructibilityInput B) M hc ht q
  have hk : ℓ • 𝟙 (G 2) = 0 := by
    let F := (imageFunctor π J ρ).rightDerived 2
    change ℓ • 𝟙 (F.obj (μ X.S ℓ 1)) = 0
    rw [← F.map_id,← F.map_nsmul,roots_killed,F.map_zero]
  obtain ⟨I,P,Z,hZ,hc',hf,hz⟩ := finite_samples B S E G
    (integral_image π J ρ M _ a) hl hk hE
  exact rank_of_samples hπ hx J ρ P (SmallEtale.finalIsTerminal B U.S hU) hℓ hu
    (fun y _ => hc' y) hZ hf hz

theorem relative_rank :
    ∃ d, ∀ b : Fin d → {D : Divisor X // Cartier D}, ¬ LinearIndependent ℝ
      (fun i (C : {C : Curve X // C.Vertical π}) => degree C.val (b i).val) := by
  let A : Set Scheme.{u} := {X.S,U.S}
  have : _root_.Small.{u} A := by unfold A; infer_instance
  let B := BigEtaleSite.ofSet A
  have hX : B.Contains X.S := BigEtaleSite.contains_ofSet A (by simp [A])
  have hU : B.Contains U.S := BigEtaleSite.contains_ofSet A (by simp [A])
  by_cases h : (2 : k) = 0
  · have h' : (3 : k) ≠ 0 := by
      rw [show (3 : k) = 2+1 by norm_num,h,zero_add]
      exact one_ne_zero
    exact relative_rank_aux π hπ hx B hX hU (ℓ := 3) (by decide) (by simpa using h')
  exact relative_rank_aux π hπ hx B hX hU (ℓ := 2) (by decide) (by simpa using h)

end BCHM.Session1.Lattice
end
