module

public import BCHM.Session4.InductionBound
public import BCHM.Steps

public import BCHM.Session4.ExFloorFlip
public import BCHM.Session4.ExFloorExtraction
public import BCHM.Session4.ExtractionThrough
public import BCHM.Session4.Display
public import BCHM.Session4.Negativity
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.Session4
open Session1
variable {k : Type u} [Field k] [IsAlgClosed k] {X W : Variety k} {K B : Divisor X}
  {a : Modification W X} {L G H : Divisor W}

theorem extractModel {p : ℕ} [InductionBound.{u} p] [CharP k p] (hp : p.Prime) (hr : InScope p X)
    (h : KltPair K B) (F : Finset (Place X)) (hlow : ∀ v ∈ F, LowPlace K B v) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
      QFactorial Y ∧ KltPair L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      PullsTo a (K+B) (L+G) ∧ Extracts a F := by
  exact extractModelByFloor hp hr h F hlow (primeFloorFlipInput hp X)

end BCHM.Session4

namespace BCHM
variable {k : Type u} [Field k] {X Y W U : Variety k}

variable [alg : IsAlgClosed k] {p n : ℕ} [InductionBound.{u} p] [ch : CharP k p] (hp : p.Prime) (hr : InScope p X)
include alg ch hp hr

-- @proof step:exact | 8660 | research
/-- A klt pair has a Q-factorial crepant model extracting exactly any given
finite set of exceptional places of log discrepancy at most one, including
the empty set. -/
theorem extractPlaces (K B : Divisor X) (h : KltPair K B) (F : Finset (Place X))
    (hl : ∀ v ∈ F, LowPlace K B v) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
      QFactorial Y ∧ KltPair L G ∧ PushesTo a L K ∧ PushesTo a G B ∧
      PullsTo a (K+B) (L+G) ∧ Extracts a F := by
  exact Session4.extractModel hp hr h F hl

-- @proof step:terminal | 8688 | hard
/-- A klt pair has a crepant Q-factorial model with effective boundary on
which every exceptional log discrepancy is greater than one. -/
theorem terminalization (K B : Divisor X) (h : KltPair K B) :
    ∃ (Y : Variety k) (a : Modification Y X) (L G : Divisor Y),
      QFactorial Y ∧ KltPair L G ∧ PushesTo a L K ∧ PullsTo a (K+B) (L+G) ∧
      ∀ v : Place Y, ¬ LowPlace L G v := by
  obtain ⟨F, hf, hall⟩ := Session4.finiteRepresentatives (finiteLowPlaces hp hr.inRange K B h)
  obtain ⟨Y, a, L, G, hfac, hklt, hpush, _, hpull, hex⟩ := extractPlaces hp hr K B h F hf
  refine ⟨Y, a, L, G, hfac, hklt, hpush, hpull, fun w hw => ?_⟩
  obtain ⟨v, hv, he⟩ := hall _ (Session4.lowOverBase a h.1 hklt.1 hpush hpull w hw)
  obtain ⟨P, hP⟩ := hex.1 v hv
  apply Session4.exceptionalOrder hklt.1.1 w hw.1 P
  intro t
  obtain ⟨s, rfl⟩ := a.pull.surjective t
  exact (congrFun he s).symm.trans (hP s).symm

end BCHM
end
end
