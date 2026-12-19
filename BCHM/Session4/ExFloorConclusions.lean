module

public import BCHM.Session4.ExFloorAt
import BCHM.Induction

/-!
The absolute forms of the full-floor statements. During the induction
use infiniteRunOfThrough and dltModificationOfThrough instead. The only
program needed here is the program through the preceding dimension.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM
variable {k : Type u} [Field k] {X : Variety k}

private theorem Session4.floorInputs [IsAlgClosed k] {p n : ℕ} [CharP k p]
    (hp : p.Prime) (hr : InRange p X) (hd : topologicalKrullDim X.S = n) :
    Through.{u} p (n-1) ∧ Session4.PrimeFloorAt k p n := by
  have hn : n < p := by
    have he := hr.2
    rw [hd] at he
    exact_mod_cast he
  have h5 := hr.1
  have ih : Through.{u} p (n-1) := byDimension p (n-1) hp (by omega)
  let bound := fullInductionBound.{u} hp h5
  exact ⟨ih, bound.prime k n ((fullScope hp hr).dim_le hd)⟩

namespace ExceptionalSteps
variable {K B : Divisor X}

-- @supports step:mod
-- @proof mod:run | 8639 | research
/-- The manuscript's stopping condition in the full-floor construction.
If no full floor has nonpositive error, the surviving positive
coefficient provides a uniform reserve for the scaling parameters. -/
theorem infiniteRun [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime) (hr : InRange p X)
    (h : SubPair K B) (hb : IsBoundary B) (hq : QCartier (K+B))
    (hrat : RationalDiv B) (hf : QFactorial X ∨ LC K B)
    (hn : ∀ (T : Variety k) (b : Modification T X) (R : FullFloor b K B), ¬ R.error ≤ 0) :
    ∃ (r : Run X) (u : ℝ), InRange p (r.s 0).X ∧ r.Controlled ∧
      Filter.Tendsto r.u Filter.atTop (nhds u) ∧ Dlt (r.s 0).K ((r.s 0).B+u • (r.s 0).C) ∧
      AmpleFraction (r.s 0).π ((r.s 0).B+u • (r.s 0).C) ∧ ∀ i, (r.w i).FloorNegative := by
  obtain ⟨n,hd,_⟩ := h.2.1
  obtain ⟨ih,flip⟩ := Session4.floorInputs hp hr hd
  obtain ⟨r,u,hr',_,hc,hu,hd',ha,hn'⟩ :=
    Session4.infiniteRunOfThrough hp hr hd ih flip h hb hrat hf hn
  exact ⟨r,u,hr',hc,hu,hd',ha,hn'⟩

end ExceptionalSteps

variable [alg : IsAlgClosed k] {p : ℕ} [ch : CharP k p] (hp : p.Prime) (hr : InRange p X)
include alg ch hp hr

-- @proof step:mod | 8598 | frontier
/-- A rational pair that is lc or has factorial source up to rational multiples
admits a Q-factorial dlt modification. Add all reduced exceptional primes and
an effective error supported over the non-lc locus to recover the pullback. -/
theorem dltModification (K B : Divisor X) (h : SubPair K B) (hb : IsBoundary B)
    (hrat : RationalDiv B) (hq : QCartier (K+B)) (hf : QFactorial X ∨ LC K B) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G F : Divisor Y),
      QFactorial Y ∧ Dlt L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      (∀ E, Exceptional a E → G E = 1) ∧ PullsTo a (K+B) (L+G+F) ∧
      0 ≤ F ∧ a.f '' support F ⊆ NonLocus K B ∧ (LC K B → F = 0) := by
  obtain ⟨n,hd,_⟩ := h.2.1
  obtain ⟨ih,flip⟩ := Session4.floorInputs hp hr hd
  exact Session4.dltModificationOfThrough hp hr hd ih flip h hb hrat hf

end BCHM
end
