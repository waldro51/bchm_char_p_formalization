module

public import BCHM.Session4.ExFloorModification
public import BCHM.Session3.DimensionStep
import BCHM.Session5.DimCurve

/-! Connecting the current dimension of the simultaneous induction to the
exceptional program. Taking the base to be a point removes the shrinking
in the generic flip assertion. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4

variable {k : Type u} [Field k] {p n : ℕ}

theorem primeFloorAtOfFloors (F : Graphs.FloorsAt k p n) : PrimeFloorAt k p n := by
  intro T Z hr hd a S K B h
  let O := Dimension.CurveTheory.point k
  let v : Z.S ⟶ O.S := Z.toSpec
  have hv : v ≫ O.toSpec = Z.toSpec := Category.comp_id _
  have : Subsingleton O.S := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hreg : Graphs.Regular O := by
    intro x
    rw [Subsingleton.elim x (genericPoint O.S)]
    change IsRegularLocalRing O.S.functionField
    infer_instance
  have hdom : DenseRange v := (Function.surjective_to_subsingleton v).denseRange
  exact (F.prime hr hd a S K B h v hv hreg hdom).2
    (show IsIso O.toSpec from inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of k)))))

/-- The full statement of the modification step inside the induction.
No current-dimensional model, length or freeness input is needed here. -/
theorem dltModificationAt [IsAlgClosed k] [CharP k p] {X : Variety k}
    (hp : p.Prime) (hr : InRange p X) (hd : topologicalKrullDim X.S = n)
    (ih : Through.{u} p (n-1)) (F : Graphs.FloorsAt k p n)
    (K B : Divisor X) (h : SubPair K B) (hb : IsBoundary B)
    (hrat : RationalDiv B) (_hq : QCartier (K+B)) (hf : QFactorial X ∨ LC K B) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G E : Divisor Y),
      QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      (∀ P, Exceptional a P → G P = 1) ∧ PullsTo a (K+B) (L+G+E) ∧
      0 ≤ E ∧ a.f '' support E ⊆ NonLocus K B ∧ (LC K B → E = 0) :=
  dltModificationOfThrough hp hr hd ih (primeFloorAtOfFloors F) h hb hrat hf

end BCHM.Session4
end
