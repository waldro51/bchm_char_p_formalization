module

public import BCHM.Session4.InductionBound
public import BCHM.Types.BasePointFree
public import BCHM.Types.Steps

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace BCHM.BPF.Face

/-- The single-step inputs are indexed by the dimension range. This lets
the restriction argument use only the results below its current dimension. -/
structure StepInputs (p : ℕ) [InductionBound.{u} p] (k : Type u) [Field k] (d : ℕ) : Prop where
  contract : ∀ {X V : Variety k} {π : X.S ⟶ V.S}, InScope p X → topologicalKrullDim X.S < d → ProjectiveOver π →
    ∀ K B, Dlt K B → QFactorial X → ∀ α, Extremal π α → α (K+B) < 0 →
    ∃ (Y : Variety k) (f : X.S ⟶ Y.S), ContractsRay π f α ∧ Ample f (-(K+B)) ∧
      ∀ D, RCartier D → α D = 0 → BCHM.Descent f D
  flip : ∀ {X Y : Variety k}, InScope p X → topologicalKrullDim X.S < d → ∀ a : Modification X Y,
    Contraction a.f → Small a → RankOne a.f → QFactorial X →
    ∀ K B, Dlt K B → Ample a.f (-(K+B)) → FlipExists a K B
  factorial : ∀ {X Y : Variety k}, InScope p X → topologicalKrullDim X.S < d → ∀ K B, Dlt K B → QFactorial X →
    ∀ a : Modification X Y, Contraction a.f → RankOne a.f →
      Ample a.f (-(K+B)) → ¬ Small a → QFactorial Y

/-- The split-floor argument uses only the three step constructions.
The zero-face program also needs connectedness and generation. -/
structure Inputs (p : ℕ) [InductionBound.{u} p] (k : Type u) [Field k] (d : ℕ) : Prop extends StepInputs p k d where
  connected : ∀ {X Y : Variety k} {f : X.S ⟶ Y.S} {K B : Divisor X}, InScope p X → topologicalKrullDim X.S < d →
    Contraction f → Dlt K B → RationalDiv B → QCartier (Floor B) → Ample f (-(K+B)) →
      ConnectedOver f (FloorLocus B)
  free : ∀ {X Y : Variety k}, InScope p X → topologicalKrullDim X.S < d → ∀ f : X.S ⟶ Y.S, ProjectiveOver f →
    ∀ K B M, Margin f K B M → SemiampleQ f M

end BCHM.BPF.Face
end
