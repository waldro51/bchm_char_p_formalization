module

public import BCHM.Types.Induction
public import BCHM.Session4.ExThresholdCore
import BCHM.Session4.ConeSlice
import BCHM.Session1.ProjectiveAmple
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import BCHM.Session4.ExRationalLC
import Mathlib.Analysis.Convex.Caratheodory

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
universe u
namespace BCHM.MarkedScaling
open Session4

variable {k : Type u} [Field k] {X U : Variety k} {π : X.S ⟶ U.S}
  {K B C : Divisor X} {v : ℝ}

variable [IsAlgClosed k] {p n : ℕ} [CharP k p]

private theorem shortOnRay (pr : Program k n) (hπ : ProjectiveOver π)
    (hd : topologicalKrullDim X.S = n) (h : LC K B)
    (F : ScalingVertices K B C v) (α : CurveClass X) (he : Extremal π α)
    (hneg : α (K+B) < 0) :
    ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
      -(2 * (n : ℝ)) ≤ degree Z (K+B) ∧ ∀ i, -(2 * (n : ℝ)) ≤ degree Z (K+F.Δ i) := by
  have hgen {D : Divisor X} (hD : LC K D) (hneg : α (K+D) < 0) :
      ∃ (Z : Curve X) (s : ℝ), Z.Vertical π ∧ 0 < s ∧ Z.cls = s • α ∧
        -(2 * (n : ℝ)) ≤ degree Z (K+D) := by
    obtain ⟨Z, hZ, _, ⟨s, hs, hEq⟩, hpos, hlen⟩ :=
      (pr.rays _ hπ hd K D hD α he hneg).1
    have hs' : 0 < s := by
      have hp := scalingDegreeOnRay α Z hEq (K+D) hD.2.1.2.2
      by_contra! hnp
      rw [le_antisymm hnp hs, zero_mul] at hp
      linarith
    exact ⟨Z, s, hZ, hs', hEq, by linarith⟩
  exact shortOnRayFromBounds h F α hneg (hgen h hneg)
    (fun i hi => hgen (F.lc i) hi)

/-- The least nef parameter of a line of adjoints with lc endpoints is
attained on a ray negative for the initial adjoint. -/
theorem lcScalingThreshold
    (hp : p.Prime) (pr : Program k n) (hdim : topologicalKrullDim X.S = n)
    (hπ : ProjectiveOver π) (K B C : Divisor X)
    (v : ℝ) (hv : 0 < v) (h : LC K B) (hu : LC K (B+v • C))
    (hn : Nef π (K+B+v • C)) (hneg : ¬ Nef π (K+B)) :
    ∃ (u : ℝ) (α : CurveClass X), 0 < u ∧ u ≤ v ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ Nef π (K+B+t • C)} u ∧
      Extremal π α ∧ α (K+B) < 0 ∧ α (K+B+u • C) = 0 := by
  have hx := h.2.1.1
  have hd := h.2.1.2.2
  have hsC := Session1.realSub hn.1 hd
  rw [add_sub_cancel_left] at hsC
  have hc := Session1.realSmul hsC v⁻¹
  rw [inv_smul_smul₀ hv.ne'] at hc
  let T := {D : Divisor X | ∃ E : Divisor X, D = K+E ∧ LC K E ∧ QCartier D}
  have hsub :
      {D : Divisor X | ∃ B' : Divisor X, D = K+B' ∧ LC K B' ∧ RationalDiv B' ∧ QCartier D} ⊆ T :=
    fun _ ⟨E, he, hl, _, hq⟩ => ⟨E, he, hl, hq⟩
  have hlHull : K+B ∈ convexHull ℝ T :=
    convexHull_mono hsub (Session4.rationalLcHull hp K B h)
  have huHull : K+B+v • C ∈ convexHull ℝ T := by
    rw [add_assoc]
    exact convexHull_mono hsub (Session4.rationalLcHull hp K (B+v • C) hu)
  obtain ⟨F⟩ := Session4.scalingVerticesOfHull hlHull huHull
  exact scalingThresholdOfFiniteRatios hπ h hv hc hn hneg
    (finiteHighRatiosFromBounds h F hv hc n (shortOnRay pr hπ hdim h F))

end BCHM.MarkedScaling
end
end
