module

public import BCHM.Session4.InductionBound
public import BCHM.FibreSeparation
public import BCHM.Session5.WitnessBoundary
import BCHM.Session5.WitnessSystems
import BCHM.Session5.WitnessSelection
import BCHM.Session5.WitnessFinish
import BCHM.Session5.WitnessTransport
import BCHM.Session4.FibreDimensions
import Mathlib.Tactic.Positivity

/-! Two simultaneous fibre witnesses for every sufficiently late model.
The finite weighted sum, hence the tail, is chosen before the points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Classical
universe u
namespace BCHM.NV
variable {k : Type u} [Field k] {X U Z : Variety k}
  {π : X.S ⟶ U.S} {ζ : Z.S ⟶ U.S}

set_option maxHeartbeats 1500000 in
-- @supports nv:twoFibres
-- @proof separate:boundary | 12014 | research
/-- The same tail index works for all pairs of individually very general
points. On that tail one can resolve the two selected places together. -/
theorem fibreWitnesses [IsAlgClosed k] [Uncountable k] {p : ℕ} [CharP k p] [InductionBound.{u} p]
    (hp : p.Prime) (hr : InScope p X) (hπ : Function.Surjective π)
    (P : LimitProblem π ζ) (S : MovingSequence P)
    (Q : MapGraph π) (hq : NullQuotient S.total Q)
    (hd : topologicalKrullDim U.S < topologicalKrullDim Q.Y.S) :
    ∀ᶠ i in atTop, ∀ R : MapGraph (S.T i).φ.ρ, Transports Q (S.T i).φ R →
      Contraction R.b → ∃ A : ℕ → Set R.Y.S, (∀ j, IsClosed (A j) ∧ A j ≠ Set.univ) ∧
        ∀ v w : R.Y.S, v ≠ w → IsClosed ({v} : Set R.Y.S) → IsClosed ({w} : Set R.Y.S) →
          (∀ j, v ∉ A j ∧ w ∉ A j) → Nonempty (FibreWitness R v w) := by
  obtain ⟨D⟩ := descendFreeLimit hp hr hπ P S Q hq
  obtain ⟨J⟩ := D.existsSeries
  obtain ⟨R⟩ := J.allowance hp
  let M (j : ℕ) := Classical.choice (J.model j)
  obtain ⟨n,hn⟩ := Session4.dimensionNatural X
  let c := (n : ℝ) + 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨s,i,m,hm,hcost,hv⟩ := J.select M hq c R.ε hc R.pos
  have htail : ∀ᶠ a in atTop, ∀ j, J.index (i j) ≤ a :=
    eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [htail] with a ha
  obtain ⟨O,K,ho,hk,h⟩ := R.boundary M hp i m hm hcost c hc a ha
  intro G ht hg
  apply D.generateWitnesses hq hd a G ht hg hn O ho hv
  intro U' hO hIso hreg hn' hdim l _ hres z z' hz hz' hZ hZ' v w hv hw hne hne' hsv hsw tv tw
  obtain ⟨B⟩ := h v w hv hw hne hne' hsv hsw
  have hf := tv B.atV
  have hg' := tw B.atW
  rw [Category.assoc] at hf hg'
  exact WitnessFinish.finish hp G U' hreg hn' hdim hz hz' hZ hZ'
    (chainMod B.u (S.T a).φ.b) B.normal _ (hres B.b B.u B.compat) hf hg'
    hk B.eff B.cartier B.can B.push B.adj B.sub B.klt B.upper B.pull
    (fun E hE => B.lower E (hO hE))

end BCHM.NV
end
