module

public import BCHM.Session3.GenericAll
public import BCHM.Session3.GStepsSupportRay
public import BCHM.Session3.GMainFan
public import BCHM.Session3.GMainReturn
public import BCHM.Session3.GMainSystems
public import BCHM.Session3.GMainAssembly
public import BCHM.Session3.GStepsHorizontalThrough
public import BCHM.Session3.GStepsContract
public import BCHM.Session3.GStepsFullRun

/-!
The order of the two inductions. The comparison on the normalized prime
uses the program in smaller dimensions and generation on the ambient
variety. The construction of the current program may then use the floor
results in the current dimension. This order is important for the
applications to extraction, directed runs and the sector comparison.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
universe u
namespace BCHM.Graphs

/-- The floor assertions available before constructing the program in dimension n. -/
structure FloorsAt (k : Type u) [Field k] (p n : ℕ) : Prop where
  generation {X : Variety k} : InRange p X → topologicalKrullDim X.S = n → GenerationOn X
  length {X : Variety k} : InRange p X → topologicalKrullDim X.S = n → LengthOn X
  strata {W U : Variety k} {f : W.S ⟶ U.S} (D : OpenSteps f) :
    InRange p (D.S 0).stage.X → topologicalKrullDim (D.S 0).stage.X.S = n →
    ∀ t : ℝ, D.controlled t → ∀ s : ℕ, ∀ᶠ i in atTop, ¬D.touches i s
  directed {W : Variety k} (r : Run W) :
    InRange p (r.s 0).X → topologicalKrullDim (r.s 0).X.S = n →
    r.Controlled → ∀ v, r.u 0 ≤ v → Restart (r.s 0) v → ∀ᶠ i in atTop, (r.w i).Avoids
  prime {X W U : Variety k} : InRange p X → topologicalKrullDim X.S = n →
    ∀ (a : Modification X W) (S : Prime X) (K B : Divisor X), NegativeFloor a K S B →
    ∀ f : W.S ⟶ U.S, f ≫ U.toSpec = W.toSpec → Regular U → DenseRange f →
      (∃ V : U.S.Opens, (V : Set U.S).Nonempty ∧ FlipOn a K (S.divisor+B) (f ⁻¹ᵁ V)) ∧
      (IsIso U.toSpec → FlipExists a K (S.divisor+B))

/-- State the two finite generation results only where a negative
prime contraction can occur. The system bounds are used one dimension
lower. -/
def FloorComparisons (k : Type u) [Field k] (p n : ℕ) : Prop :=
  3 ≤ n → (∀ ρ : ℚ, 0 ≤ ρ → Session3.Zero.SingleFan k p n ρ) ∧
    Session3.PencilStep.FiniteChart k p n ∧ LowerSystems k p (n-1)

variable {p n : ℕ}

theorem floorsAt_of_lower {k : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    (hp : p.Prime) (ih : Through.{u} p (n-1)) (cmp : FloorComparisons k p n) :
    FloorsAt k p n := by
  refine ⟨fun hd hn => generationOn_of_through hp hd hn ih,
    fun hd hn => lengthOn_of_through hp hd hn ih,
    fun D hd hn => D.stratum_of_through hp ih hd hn,
    fun r => directed_of_through hp ih r,?_⟩
  intro X W U hd hn a S K B h f hf hs hdom
  have h3 : 3 ≤ n := by exact_mod_cast (h.dim_three.trans_eq hn)
  obtain ⟨fan,chart,systems⟩ := cmp h3
  exact Generic.generic_floors hp hd hn (comparisons_of_chart hp (fun _ => ih) fan chart)
    systems a S K B h f hf hs hdom

/-- A simultaneous induction with both the floor results and the program
in its conclusion. The comparison step receives only the lower program
and generation on the current ambient varieties. In particular it cannot
apply this step's prime-floor conclusion to obtain a comparison. -/
theorem simultaneous_floors (hp : p.Prime) (base : Through.{u} p 1)
    (compare : ∀ d : ℕ, max 5 d < p → Through.{u} p (d-1) →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p],
      (∀ {X : Variety k}, InRange p X → topologicalKrullDim X.S = d → GenerationOn X) →
      FloorComparisons k p d)
    (advance : ∀ d : ℕ, 2 ≤ d → max 5 d < p → Through.{u} p (d-1) →
      (∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], FloorsAt k p d) →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], Program k d)
    (n : ℕ) (hr : max 5 n < p) :
    Through.{u} p n ∧ ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p], FloorsAt k p n := by
  induction n using Nat.strong_induction_on with
  | ind d ih =>
    have prior : Through.{u} p (d-1) := by
      by_cases hd : d ≤ 1
      · intro k _ _ _ m hm
        exact base k m (by omega)
      exact (ih (d-1) (by omega) (by omega)).1
    have floors (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] : FloorsAt k p d := by
      apply floorsAt_of_lower hp prior
      exact compare d hr prior k (fun h e => generationOn_of_through hp h e prior)
    refine ⟨?_,floors⟩
    intro k _ _ _ m hm
    by_cases h : d ≤ 1
    · exact base k m (by omega)
    rcases hm.eq_or_lt with rfl | hlt
    · exact advance _ (by omega) hr prior floors k
    exact prior k m (by omega)

end BCHM.Graphs
end
