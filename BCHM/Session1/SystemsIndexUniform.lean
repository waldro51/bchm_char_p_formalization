module

public import BCHM.Session1.SystemsIndexPresentation
public import BCHM.Session1.SystemsIndexNumerical
import BCHM.Session1.SystemsIndexReduction
import BCHM.Session1.SystemsVolume
import BCHM.Bounded
import Mathlib.Tactic.Positivity
/-! The primitive degree bound in dimension at least two. Only the
discrepancy and anticanonical lc margins are needed here. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.HProjective
open scoped Classical
universe u
namespace BCHM.Bounded.Index
attribute [local instance] Variety.scalars

set_option maxHeartbeats 1600000 in
theorem large_bound (p n : ℕ) (hp : p.Prime)
    (α ε : ℝ) (ha : 0 < α) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k p] (X Z : Variety k)
      (π : X.S ⟶ Z.S) (K B : Divisor X) (w : Divisor X →ₗ[ℝ] ℝ) (I : Set ℚ),
      topologicalKrullDim X.S = ↑(n+2 : ℕ) → RankOneCompletion π K B I →
      (∀ (T : Variety k), IsNormal T.S → ∀ (a : Modification T X) (E : Prime T)
        (d : ℝ), LogDiscrepancy a K 0 E d → ε ≤ d) →
      (∀ D, 0 ≤ D → RationalDiv D → QRel π D (-K) → LC K (α • D)) →
      PrimitiveDegree π w → w (-K) ≤ M := by
  let d := n+2
  have hd : 0 < d := by unfold d;omega
  obtain ⟨R,hR⟩ := firstBirationalDegree.{u} p d hp hd ε hε
  let D := complexity d R α
  obtain ⟨N,hN⟩ := Resolve.uniform.{u} p 0 D hp
  let C := max N (N*R)
  let V := ((d:ℝ)/α)^d
  let A := costBound n C ((C:ℝ)^d*V) ε
  refine ⟨bound A (indexMatrixBound n A α),?_⟩
  intro k hk hcl hch X Z π K B w I hdim h he hα hw
  by_cases hpos : 0 < w (-K)
  · have hF := rank_fano hdim h he
    obtain ⟨r,hr,hr'⟩ := hR k X K hF
    obtain ⟨v,hv,hv'⟩ := anticanonicalVolume π I K B h hdim hd α ha hα
    have hg (m : ℕ) (hm : m ≤ D) := hN k (perfect_bound k hp) m 0 hm (Nat.zero_le _)
    obtain ⟨R'⟩ := Model.from_degree hF.1 hg hdim hd hr hr'
      (jetBound hF.1 K hF.2.2.2.1 hdim hd ha hα) hv hv' ha
    obtain ⟨data⟩ := Model.numerical hp h.1 h.2.1.1 h.2.2.2.1 hF hε hv hv' (by positivity) R'
    exact of_numerical_data hp hF.1 hF.2.1 h.1 h.2.2.2.1 hF.2.2.2.1 hw hpos hα ha data
  exact (le_of_not_gt hpos).trans (Nat.cast_nonneg _)
end BCHM.Bounded.Index
end
