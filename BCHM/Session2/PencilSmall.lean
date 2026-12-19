module
public import BCHM.Session2.PencilSmallResidue
import BCHM.Session2.ResolutionFanDimension
import Mathlib.SetTheory.Cardinal.ENat

/-! Smallness of the comparison morphism. Over the codimension two
centre the transcendental graph coordinate accounts for one dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped Classical
universe u
namespace BCHM.Comparison.PencilNumerical
open FanBlowup
variable {k : Type u} [Field k] {X Y W : Variety k} {D : TwoFloors X W}
    {C : Crossing D} {J : PencilWeights C}

theorem coheightBound (a : Modification Y X) {y : Y.S} {x : X.S} (e : a.f y = x)
    (hx : Order.coheight x = 2)
    (ht : letI := (ResidueField.map (centreMap a e)).toAlgebra
          Algebra.trdeg (ResidueField (X.S.presheaf.stalk x))
            (ResidueField (Y.S.presheaf.stalk y)) ≠ 0) :
    Order.coheight y ≤ 1 := by
  subst x
  letI := (ResidueField.map (a.f.stalkMap y).hom).toAlgebra
  have h := codimension a y
  rw [hx] at h
  have ht' : 1 ≤ Cardinal.toENat (Algebra.trdeg (ResidueField (X.S.presheaf.stalk (a.f y)))
      (ResidueField (Y.S.presheaf.stalk y))) :=
    ENat.one_le_iff_ne_zero.mpr (fun he => ht (Cardinal.toENat_eq_zero.mp he))
  apply (ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp
  rw [one_add_one_eq_two]
  exact (add_le_add ht' le_rfl).trans_eq h.symm

theorem small (hc : Retained C) (B : Pencil J)
    (he : ∀ Q : Prime B.Y, Order.coheight (B.r.f Q.val) ≠ 1 → Q = B.E)
    (ht : Marked B) : Small B.f := by
  intro Q
  refine le_antisymm ?_ ?_
  · by_cases h : Order.coheight (B.r.f Q.val) = 1
    · have h₁ := codimension B.s (B.f.f Q.val)
      have h₂ : Order.coheight (B.s.f (B.f.f Q.val)) = 1 := by
        change Order.coheight ((B.f.f ≫ B.s.f) Q.val) = 1
        rw [B.comm]
        exact D.small ⟨_,h⟩
      exact le_add_self.trans (h₁.symm.trans h₂).le
    · rw [he Q h]
      exact coheightBound B.s (basePoint B) hc (baseDegree B ht)
  · have h := codimension B.f Q.val
    rw [Q.property] at h
    exact le_add_self.trans_eq h.symm

end BCHM.Comparison.PencilNumerical
end
