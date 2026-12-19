module

public import BCHM.Types.Effective
public import BCHM.Types.BasePointFree

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

open Filter

/-- The inputs of §1 at one dimension. -/
structure Inputs (k : Type u) [Field k] (n : ℕ) : Prop where
  factorialize : SmallFactorializations k n
  nonvanish : NonvanishingIn k n
  effective : EffectiveModelsIn k n
  length : LengthIn k n
  freedom : FreedomIn k n false

/-- Assertions carried to the next dimension, over the indicated field.
The termination assertion is restricted to the three scaling cases in §23. -/
structure Program (k : Type u) [Field k] (n : ℕ) : Prop extends Inputs k n where
  models : ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π →
    topologicalKrullDim X.S = n → ∀ K B, KltPair K B →
    (Big π B ∧ PseudoEffective π (K+B) ∨ Big π (K+B)) → BigConclusions π K B
  rays : ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π →
    topologicalKrullDim X.S = n → ∀ K B, LC K B → ∀ α, Extremal π α → α (K+B) < 0 →
      RationalGenerator π (K+B) n α ∧ ∃ L, SupportsRay π L α ∧ QCartier L ∧ Ample π (L-(K+B))
  contract : ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π →
    topologicalKrullDim X.S = n → ∀ K B, (KltPair K B ∨ QFactorial X ∧ Dlt K B) →
    ∀ α, Extremal π α → α (K+B) < 0 → ∃ (Y : Variety k) (f : X.S ⟶ Y.S),
      ContractsRay π f α ∧ Ample f (-(K+B)) ∧ ∀ D, RCartier D → α D = 0 → Descent f D
  extract : ∀ {X : Variety k}, topologicalKrullDim X.S = n → ∀ K B : Divisor X,
    KltPair K B → ∀ F : Finset (Place X), (∀ v ∈ F, LowPlace K B v) →
      ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
        QFactorial Y ∧ KltPair L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧ Extracts a F
  modify : ∀ {X : Variety k}, topologicalKrullDim X.S = n → ∀ K B : Divisor X,
    LC K B → RationalDiv B → QCartier (K+B) →
      ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
        QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
        ∀ E, Exceptional a E → G E = 1
  flips : ∀ {X Y : Variety k}, topologicalKrullDim X.S = n → QFactorial X →
    ∀ (a : Modification X Y), Contraction a.f → Small a → RankOne a.f →
      ∀ K B, KltPair K B → Ample a.f (-(K+B)) → FlipExists a K B
  bpf : ∀ {X U : Variety k} (π : X.S ⟶ U.S), ProjectiveOver π →
    topologicalKrullDim X.S = n → ∀ K B L, BPF.Margin π K B L →
      SemiampleQ π L ∧ BPF.Descent π L
  connected : ∀ {X U : Variety k} (π : X.S ⟶ U.S), Contraction π →
    topologicalKrullDim X.S = n → ∀ K B, Dlt K B → RationalDiv B →
      QCartier (BPF.Floor B) → Ample π (-(K+B)) → BPF.ConnectedOver π (FloorLocus B)
  birConnected : ∀ {X W : Variety k}, topologicalKrullDim X.S = n → QFactorial X →
    ∀ K B : Divisor X, KltPair K 0 → 0 ≤ B → ∀ a : Modification W X, BPF.Resolves a B →
      ∀ L G, IsCanonical L → PushesTo a L K → PullsTo a (K+B) (L+G) →
        BPF.ConnectedOver a.f (BPF.NonKltSet G)
  directed : ∀ {U : Variety k} (r : Run U), topologicalKrullDim (r.s 0).X.S = n →
    r.Controlled → ∀ v, r.u 0 ≤ v → Restart (r.s 0) v → ∀ᶠ i in atTop, (r.w i).Avoids
  scaling : ∀ {U : Variety k} (r : Run U), topologicalKrullDim (r.s 0).X.S = n →
    KltPair (r.s 0).K (r.s 0).B → Ample (r.s 0).π (r.s 0).C →
    ¬ (¬ PseudoEffective (r.s 0).π (r.s 0).D ∨ Big (r.s 0).π (r.s 0).B ∨
      Big (r.s 0).π (r.s 0).D)

/-- Induction is simultaneous in all algebraically closed fields of characteristic p. -/
def Through (p n : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], ∀ d ≤ n, Program k d

end BCHM
end
end
